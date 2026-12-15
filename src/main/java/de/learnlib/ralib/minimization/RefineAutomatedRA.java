package de.learnlib.ralib.minimization;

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
import gov.nasa.jpf.constraints.expressions.Negation;
import gov.nasa.jpf.constraints.util.ExpressionUtil;

public class RefineAutomatedRA {

    public static final class RefinementResult {
        private final AnnotatedRegisterAutomaton automaton;
        private final boolean refined;

        private RefinementResult(AnnotatedRegisterAutomaton automaton, boolean refined) {
            this.automaton = automaton;
            this.refined = refined;
        }

        public AnnotatedRegisterAutomaton getAutomaton() {
            return automaton;
        }

        public boolean isRefined() {
            return refined;
        }
    }

    private static boolean checkStable(AnnotatedRegisterAutomaton ra, ConstraintSolver solver, Transition t) {
        AnnotatedRALocation src = (AnnotatedRALocation) t.getSource();
        AnnotatedRALocation dst = (AnnotatedRALocation) t.getDestination();

        Expression<Boolean> guard = t.getGuard();
        VarMapping<SymbolicDataValue.Register, ? extends SymbolicDataValue> assign = t.getAssignment().getAssignment();

        Expression<Boolean> post = SMTUtil.renameVars(dst.getInvariant(), assign);

        Expression<Boolean> bad = ExpressionUtil.and(
                src.getInvariant(),
                guard,
                Negation.create(post));

        Expression<Boolean> query = SMTUtil.toExpression(bad, ra.getConstants());

        Optional<Valuation> result = solver.solve(query);

        if (!result.isPresent()) {
            bad = ExpressionUtil.and(
                    src.getInvariant(),
                    Negation.create(guard));
            query = SMTUtil.toExpression(bad, ra.getConstants());
            result = solver.solve(query);
        }

        return !result.isPresent();
    }

    private static boolean checkFeasible(AnnotatedRegisterAutomaton ra, ConstraintSolver solver, Transition t) {
        AnnotatedRALocation src = (AnnotatedRALocation) t.getSource();
        AnnotatedRALocation dst = (AnnotatedRALocation) t.getDestination();

        Expression<Boolean> guard = t.getGuard();
        VarMapping<SymbolicDataValue.Register, ? extends SymbolicDataValue> assign = t.getAssignment().getAssignment();

        Expression<Boolean> post = SMTUtil.renameVars(dst.getInvariant(), assign);

        Expression<Boolean> feasible = ExpressionUtil.and(
                src.getInvariant(),
                guard,
                post);

        Expression<Boolean> query = SMTUtil.toExpression(feasible, ra.getConstants());

        Optional<Valuation> result = solver.solve(query);

        return result.isPresent();
    }

    public static Transition findUnstableTransition(AnnotatedRegisterAutomaton ra, ConstraintSolver solver) {
        for (RALocation l : ra.getStates()) {
            AnnotatedRALocation al = (AnnotatedRALocation) l;
            for (Transition t : al.getOut()) {
                System.out.println("Checking transition: " + t);
                if (!checkStable(ra, solver, t) && checkFeasible(ra, solver, t)) {
                    return t;
                }
            }
        }
        return null;
    }

    private static RefinementResult refine(AnnotatedRegisterAutomaton ra, Transition t,
            ConstraintSolver solver) {
        if (t == null) {
            return new RefinementResult(ra, false);
        }
        AnnotatedRALocation src = (AnnotatedRALocation) t.getSource();
        Expression<Boolean> guard = t.getGuard();

        AnnotatedRegisterAutomaton newRA = new AnnotatedRegisterAutomaton(ra.getConstants(), ra.getInitialRegisters());
        Map<RALocation, List<AnnotatedRALocation>> locationMap = new HashMap<>();
        for (RALocation l : ra.getStates()) {
            AnnotatedRALocation al = (AnnotatedRALocation) l;
            Expression<Boolean> inv = al.getInvariant();
            if (l == src) {
                Expression<Boolean> inv1 = ExpressionUtil.and(inv, guard);
                Expression<Boolean> inv2 = ExpressionUtil.and(inv, Negation.create(guard));

                AnnotatedRALocation new1 = newRA.addState(al.isAccepting(), inv1);
                AnnotatedRALocation new2 = newRA.addState(al.isAccepting(), inv2);
                locationMap.put(l, Arrays.asList(new1, new2));
                continue;
            }
            AnnotatedRALocation newLoc = newRA.addState(al.isAccepting(), inv);
            locationMap.put(l, Arrays.asList(newLoc));
        }

        for (RALocation l : ra.getStates()) {
            AnnotatedRALocation al = (AnnotatedRALocation) l;
            List<AnnotatedRALocation> newSrcLocations = locationMap.get(l);
            if (l.equals(ra.getInitialState())) {
                newRA.setInitialState(newSrcLocations.get(0));
            }
            for (Transition trans : al.getOut()) {
                AnnotatedRALocation dstLoc = (AnnotatedRALocation) trans.getDestination();
                List<AnnotatedRALocation> newDstLocations = locationMap.get(dstLoc);
                if (newSrcLocations != null) {
                    for (AnnotatedRALocation newSrc : newSrcLocations) {
                        if (newDstLocations != null) {
                            for (AnnotatedRALocation newDst : newDstLocations) {
                                Transition newTrans = new Transition(trans.getLabel(), trans.getGuard(), newSrc, newDst,
                                        trans.getAssignment());
                                if (checkFeasible(newRA, solver, newTrans)) {
                                    newRA.addTransition(newSrc, newTrans.getLabel(), newTrans);
                                }
                            }
                        }
                    }
                }
            }
        }
        return new RefinementResult(newRA, true);
    }

    public static RefinementResult refine(AnnotatedRegisterAutomaton ra, ConstraintSolver solver) {
        Transition unstableTransition = findUnstableTransition(ra, solver);
        System.out.println("Unstable transition: " + unstableTransition);
        if (unstableTransition == null) {
            return new RefinementResult(ra, false);
        }
        return refine(ra, unstableTransition, solver);
    }

}
