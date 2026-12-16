package de.learnlib.ralib.minimization;

import java.math.BigDecimal;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Optional;

import de.learnlib.ralib.automata.RALocation;
import de.learnlib.ralib.automata.Transition;
import de.learnlib.ralib.data.SymbolicDataValue;
import de.learnlib.ralib.data.VarMapping;
import de.learnlib.ralib.smt.ConstraintSolver;
import de.learnlib.ralib.smt.SMTUtil;
import gov.nasa.jpf.constraints.api.Expression;
import gov.nasa.jpf.constraints.api.Valuation;
import gov.nasa.jpf.constraints.api.Variable;
import gov.nasa.jpf.constraints.expressions.Constant;
import gov.nasa.jpf.constraints.expressions.Negation;
import gov.nasa.jpf.constraints.expressions.NumericBooleanExpression;
import gov.nasa.jpf.constraints.expressions.NumericComparator;
import gov.nasa.jpf.constraints.expressions.PropositionalCompound;
import gov.nasa.jpf.constraints.types.BuiltinTypes;
import gov.nasa.jpf.constraints.util.DuplicatingVisitor;
import gov.nasa.jpf.constraints.util.ExpressionUtil;

/**
 * Block splitting (Lee & Yannakakis / Shu & Lee, Algorithm 2) for register automata,
 * in two phases. Blocks are locations whose invariants range over REGISTERS only.
 *
 * For a block c, a label a and a destination block b, let G(r,p) be the disjunction of the
 * guards of c's a-transitions into b.
 *
 *  Phase 1 - registers only (the paper's reverse image t^-1(b)).
 *     pre(r) = exists p. G(r,p), computed WITHOUT a quantifier (see projectParams).
 *     c is unstable iff both  inv /\ pre  and  inv /\ !pre  are satisfiable; the cut is pre.
 *
 *  Phase 2 - parameters, only if phase 1 finds nothing and the caller allows it.
 *     c is unstable iff for some concrete p two register valuations in c disagree on G:
 *         inv(r) /\ G(r,p) /\ inv(r') /\ !G(r',p)      (r' = renamed copy of the registers)
 *     The solver's witness p* is substituted for p, giving the cut G(r,p*).
 *     NOTE: with equality guards this isolates one value per step and never stabilizes, so
 *     callers should bound the number of parameter splits.
 *
 *  Guard refinement. When a block b is split, each transition into b is split by destination
 *  copy: guard' = guard /\ post_copy(r,p). Transitions into different copies stay exclusive.
 *
 *  No Z3 quantifiers are used: NativeZ3 maps bound DECIMAL variables to a float sort while
 *  free ones become Real, so any quantifier over decimals fails.
 */
public class RefineAutomatedRA {

    public static final class RefinementResult {
        private final AnnotatedRegisterAutomaton automaton;
        private final boolean refined;
        private final boolean parameterSplit;

        private RefinementResult(AnnotatedRegisterAutomaton automaton, boolean refined, boolean parameterSplit) {
            this.automaton = automaton;
            this.refined = refined;
            this.parameterSplit = parameterSplit;
        }

        /** true iff this step was a phase-2 (parameter) split */
        public boolean isParameterSplit() {
            return parameterSplit;
        }

        public AnnotatedRegisterAutomaton getAutomaton() {
            return automaton;
        }

        public boolean isRefined() {
            return refined;
        }
    }

    private static final class Split {
        final AnnotatedRALocation loc;
        final Expression<Boolean> cut;
        final boolean byParameter;

        Split(AnnotatedRALocation loc, Expression<Boolean> cut, boolean byParameter) {
            this.loc = loc;
            this.cut = cut;
            this.byParameter = byParameter;
        }
    }

    // ------------------------------------------------------------------
    // Helpers built on RALib's SMTUtil / SymbolicDataValue
    // ------------------------------------------------------------------

    private static boolean isParameter(Variable<?> v) {
        return v instanceof SymbolicDataValue symbolicDataValue && symbolicDataValue.isParameter();
    }

    private static boolean isRegister(Variable<?> v) {
        return v instanceof SymbolicDataValue symbolicDataValue && symbolicDataValue.isRegister();
    }

    private static List<Variable<?>> freeVars(Expression<Boolean> e, boolean parameters) {
        List<Variable<?>> out = new ArrayList<>();
        for (Variable<?> v : ExpressionUtil.freeVariables(e)) {
            if (parameters ? isParameter(v) : isRegister(v)) {
                out.add(v);
            }
        }
        return out;
    }

    /**
     * Same pattern as RALib's ReplacingVarsVisitor, except that a variable may be
     * replaced by an arbitrary expression (here: a constant), not only by another variable.
     */
    private static final class ReplacingByExpressionVisitor
            extends DuplicatingVisitor<Map<SymbolicDataValue, Expression<?>>> {

        @Override
        public <E> Expression<?> visit(Variable<E> v, Map<SymbolicDataValue, Expression<?>> data) {
            Expression<?> replacement = data.get(v);
            return (replacement != null) ? replacement : v;
        }

        Expression<Boolean> apply(Expression<Boolean> expr, Map<SymbolicDataValue, Expression<?>> map) {
            return visit(expr, map).requireAs(expr.getType());
        }
    }

    private static final int PRIME_OFFSET = 1000;

    /** Copy of e with every register r renamed to a fresh register; parameters stay shared. */
    private static Expression<Boolean> prime(Expression<Boolean> e) {
        VarMapping<SymbolicDataValue.Register, SymbolicDataValue.Register> m = new VarMapping<>();
        for (Variable<?> v : freeVars(e, false)) {
            SymbolicDataValue.Register r = (SymbolicDataValue.Register) v;
            m.put(r, new SymbolicDataValue.Register(r.getDataType(), r.getId() + PRIME_OFFSET));
        }
        return SMTUtil.renameVars(e, m);
    }

    /** r = initial value for every register, built with SMTUtil like the constants. */
    private static Expression<Boolean> initialValuation(AnnotatedRegisterAutomaton ra) {
        return SMTUtil.toExpression(ExpressionUtil.TRUE, ra.getInitialRegisters());
    }

    private static Optional<Valuation> solve(AnnotatedRegisterAutomaton ra, ConstraintSolver solver,
            Expression<Boolean> e) {
        return solver.solve(SMTUtil.toExpression(e, ra.getConstants()));
    }

    // ------------------------------------------------------------------
    // Stability check
    // ------------------------------------------------------------------

    /** G(r,p): any a-transition of c that goes to the same destination block as t. */
    private static Expression<Boolean> groupGuard(AnnotatedRALocation c, Transition t) {
        Expression<Boolean> g = null;
        for (Transition o : c.getOut()) {
            if (o.getLabel().equals(t.getLabel()) && o.getDestination().equals(t.getDestination())) {
                g = (g == null) ? o.getGuard() : ExpressionUtil.or(g, o.getGuard());
            }
        }
        return g;
    }

    // ------------------------------------------------------------------
    // Phase 1: register-only splitting with the reverse image  exists p. G(r,p)
    // ------------------------------------------------------------------

    private static Split findRegisterSplit(AnnotatedRegisterAutomaton ra, ConstraintSolver solver) {
        for (RALocation l : ra.getStates()) {
            AnnotatedRALocation c = (AnnotatedRALocation) l;
            Expression<Boolean> inv = c.getInvariant();

            for (Transition t : c.getOut()) {
                Expression<Boolean> pre;
                try {
                    pre = projectParams(groupGuard(c, t));
                } catch (UnsupportedOperationException ex) {
                    continue; // guard outside the supported fragment: leave it to phase 2
                }
                boolean someIn = solve(ra, solver, ExpressionUtil.and(inv, pre)).isPresent();
                boolean someOut = someIn
                        && solve(ra, solver, ExpressionUtil.and(inv, Negation.create(pre))).isPresent();
                if (someIn && someOut) {
                    return new Split(c, pre, false);
                }
            }
        }
        return null;
    }

    /**
     * exists params. g, quantifier-free. Supported fragment: ==, != between variables and
     * constants over an infinite domain (anything else throws UnsupportedOperationException).
     * For one parameter p:  exists p. g  =  OR_{t in terms} g[p:=t]  OR  g[p:=fresh],
     * where g[p:=fresh] evaluates every atom on p as (p==t -> false, p!=t -> true).
     */
    private static Expression<Boolean> projectParams(Expression<Boolean> g) {
        Expression<Boolean> result = g;
        for (Variable<?> p : freeVars(g, true)) {
            result = eliminate(result, p);
        }
        return result;
    }

    private static Expression<Boolean> eliminate(Expression<Boolean> e, Variable<?> p) {
        List<Expression<?>> terms = new ArrayList<>();
        collectTerms(e, p, terms);

        Expression<Boolean> result = freshCase(e, p);
        for (Expression<?> t : terms) {
            Map<SymbolicDataValue, Expression<?>> m = new HashMap<>();
            m.put((SymbolicDataValue) p, t);
            result = ExpressionUtil.or(result, new ReplacingByExpressionVisitor().apply(e, m));
        }
        return result;
    }

    private static void collectTerms(Expression<?> e, Variable<?> p, List<Expression<?>> out) {
        if (e instanceof PropositionalCompound pc) {
            collectTerms(pc.getLeft(), p, out);
            collectTerms(pc.getRight(), p, out);
        } else if (e instanceof Negation n) {
            collectTerms(n.getNegated(), p, out);
        } else if (e instanceof NumericBooleanExpression n) {
            for (Expression<?> o : Arrays.<Expression<?>>asList(n.getLeft(), n.getRight())) {
                if (!(o instanceof Variable) && !(o instanceof Constant)) {
                    throw new UnsupportedOperationException("non-atomic operand: " + e);
                }
                if (!o.equals(p) && !out.contains(o)) {
                    out.add(o);
                }
            }
        }
    }

    private static Expression<Boolean> freshCase(Expression<Boolean> e, Variable<?> p) {
        if (e instanceof PropositionalCompound pc) {
            return PropositionalCompound.create(freshCase(pc.getLeft(), p), pc.getOperator(),
                    freshCase(pc.getRight(), p));
        }
        if (e instanceof Negation n) {
            return Negation.create(freshCase(n.getNegated(), p));
        }
        if (e instanceof NumericBooleanExpression n) {
            boolean left = n.getLeft().equals(p);
            boolean right = n.getRight().equals(p);
            if (!left && !right) {
                return e;
            }
            NumericComparator c = n.getComparator();
            if (c != NumericComparator.EQ && c != NumericComparator.NE) {
                throw new UnsupportedOperationException("order atom: " + e);
            }
            boolean eq = (c == NumericComparator.EQ);
            boolean samePar = left && right;          // p == p  /  p != p
            return (eq == samePar) ? ExpressionUtil.TRUE : ExpressionUtil.FALSE;
        }
        return e;
    }

    // ------------------------------------------------------------------
    // Phase 2: parameter-aware splitting (concrete witness)
    // ------------------------------------------------------------------

    private static Split findParameterSplit(AnnotatedRegisterAutomaton ra, ConstraintSolver solver) {
        for (RALocation l : ra.getStates()) {
            AnnotatedRALocation c = (AnnotatedRALocation) l;
            Expression<Boolean> inv = c.getInvariant();

            for (Transition t : c.getOut()) {
                Expression<Boolean> g = groupGuard(c, t);

                Expression<Boolean> in = ExpressionUtil.and(inv, g);
                Expression<Boolean> out = ExpressionUtil.and(inv, Negation.create(g));

                // Two register valuations (r and a renamed copy r_prime) sharing the same
                // parameters. Quantifier-free on purpose: NativeZ3 mis-sorts bound decimals.
                Expression<Boolean> query = ExpressionUtil.and(in, prime(out));

                Optional<Valuation> witness = solve(ra, solver, query);
                if (witness.isPresent()) {
                    return new Split(c, cutAt(g, witness.get()), true);
                }
            }
        }
        return null;
    }

    /** G(r, p*): register-only, true for the valuations that enable G at the witness p*. */
    private static Expression<Boolean> cutAt(Expression<Boolean> g, Valuation witness) {
        Map<SymbolicDataValue, Expression<?>> m = new HashMap<>();
        for (Variable<?> p : freeVars(g, true)) {
            BigDecimal value = (BigDecimal) witness.getValue(p);
            m.put((SymbolicDataValue) p, new Constant<BigDecimal>(BuiltinTypes.DECIMAL, value));
        }
        return new ReplacingByExpressionVisitor().apply(g, m);
    }

    // ------------------------------------------------------------------
    // Refinement
    // ------------------------------------------------------------------

    /** Initial valuation lies in exactly one copy because the cuts partition the old block. */
    private static AnnotatedRALocation initialCopy(List<AnnotatedRALocation> copies,
            AnnotatedRegisterAutomaton ra, ConstraintSolver solver) {
        if (copies.size() == 1) {
            return copies.get(0);
        }
        Expression<Boolean> init = initialValuation(ra);
        AnnotatedRALocation found = null;
        for (AnnotatedRALocation c : copies) {
            if (solve(ra, solver, ExpressionUtil.and(c.getInvariant(), init)).isPresent()) {
                if (found != null) {
                    throw new IllegalStateException("Initial valuation lies in several blocks");
                }
                found = c;
            }
        }
        if (found == null) {
            throw new IllegalStateException("Initial valuation lies in no block");
        }
        return found;
    }

    private static Expression<Boolean> post(Transition t, AnnotatedRALocation dst) {
        VarMapping<SymbolicDataValue.Register, ? extends SymbolicDataValue> assign =
                t.getAssignment().getAssignment();
        return SMTUtil.renameVars(dst.getInvariant(), assign);
    }

    private static RefinementResult refine(AnnotatedRegisterAutomaton ra, Split split, ConstraintSolver solver) {
        AnnotatedRegisterAutomaton newRA =
                new AnnotatedRegisterAutomaton(ra.getConstants(), ra.getInitialRegisters());
        Map<RALocation, List<AnnotatedRALocation>> copies = new HashMap<>();

        for (RALocation l : ra.getStates()) {
            AnnotatedRALocation al = (AnnotatedRALocation) l;
            Expression<Boolean> inv = al.getInvariant();
            if (l.equals(split.loc)) {
                AnnotatedRALocation in = newRA.addState(al.isAccepting(), ExpressionUtil.and(inv, split.cut));
                AnnotatedRALocation out = newRA.addState(al.isAccepting(),
                        ExpressionUtil.and(inv, Negation.create(split.cut)));
                copies.put(l, Arrays.asList(in, out));
            } else {
                copies.put(l, Arrays.asList(newRA.addState(al.isAccepting(), inv)));
            }
        }

        for (RALocation l : ra.getStates()) {
            AnnotatedRALocation al = (AnnotatedRALocation) l;
            List<AnnotatedRALocation> newSrcs = copies.get(l);

            if (l.equals(ra.getInitialState())) {
                newRA.setInitialState(initialCopy(newSrcs, newRA, solver));
            }

            for (Transition trans : al.getOut()) {
                boolean intoSplit = trans.getDestination().equals(split.loc);
                for (AnnotatedRALocation newDst : copies.get(trans.getDestination())) {
                    // refine the guard by the destination copy's invariant (parameters included)
                    Expression<Boolean> guard = intoSplit
                            ? ExpressionUtil.and(trans.getGuard(), post(trans, newDst))
                            : trans.getGuard();

                    for (AnnotatedRALocation newSrc : newSrcs) {
                        // feasible iff some register valuation of newSrc and some parameter enable it
                        if (solve(newRA, solver, ExpressionUtil.and(newSrc.getInvariant(), guard)).isPresent()) {
                            Transition nt = new Transition(trans.getLabel(), guard, newSrc, newDst,
                                    trans.getAssignment());
                            newRA.addTransition(newSrc, nt.getLabel(), nt);
                        }
                    }
                }
            }
        }
        return new RefinementResult(newRA, true, split.byParameter);
    }

    public static RefinementResult refine(AnnotatedRegisterAutomaton ra, ConstraintSolver solver) {
        return refine(ra, solver, true);
    }

    /** Phase 1 (registers); if it finds nothing and allowed, phase 2 (parameters). */
    public static RefinementResult refine(AnnotatedRegisterAutomaton ra, ConstraintSolver solver,
            boolean allowParameterSplits) {
        Split split = findRegisterSplit(ra, solver);
        if (split == null && allowParameterSplits) {
            split = findParameterSplit(ra, solver);
        }
        if (split == null) {
            return new RefinementResult(ra, false, false);
        }
        return refine(ra, split, solver);
    }
}
