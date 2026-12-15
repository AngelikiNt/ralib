package de.learnlib.ralib.minimization;

import de.learnlib.ralib.automata.RALocation;
import gov.nasa.jpf.constraints.api.Expression;
import gov.nasa.jpf.constraints.util.ExpressionUtil;

public class AnnotatedRALocation extends RALocation {

    private Expression<Boolean> invariant = ExpressionUtil.TRUE; // adapt to your TRUE constant

    public AnnotatedRALocation(int id, Boolean accepting) {
        super(id, accepting);
    }

    public AnnotatedRALocation(int id, Boolean accepting, Expression<Boolean> invariant) {
        super(id, accepting);
        this.invariant = invariant;
    }

    public Expression<Boolean> getInvariant() { return invariant; }
    public void setInvariant(Expression<Boolean> invariant) { this.invariant = invariant; }
}
