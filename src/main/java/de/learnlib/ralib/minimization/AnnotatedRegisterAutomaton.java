package de.learnlib.ralib.minimization;

import de.learnlib.ralib.automata.MutableRegisterAutomaton;
import de.learnlib.ralib.automata.RALocation;
import de.learnlib.ralib.data.Constants;
import de.learnlib.ralib.data.RegisterValuation;
import gov.nasa.jpf.constraints.api.Expression;

public class AnnotatedRegisterAutomaton extends MutableRegisterAutomaton {

    public AnnotatedRegisterAutomaton(Constants consts, RegisterValuation initialRegisters) {
        super(consts, initialRegisters);
    }
    public AnnotatedRegisterAutomaton(Constants consts) { super(consts); }
    public AnnotatedRegisterAutomaton() { super(); }

    @Override
    protected RALocation createLocation(int id, Boolean accepting) {
        return new AnnotatedRALocation(id, accepting);
    }

    public AnnotatedRALocation addState(Boolean accepting, Expression<Boolean> invariant) {
        AnnotatedRALocation l = (AnnotatedRALocation) addState(accepting);
        l.setInvariant(invariant);
        return l;
    }

    public AnnotatedRALocation addInitialState(Boolean accepting, Expression<Boolean> invariant) {
        AnnotatedRALocation l = (AnnotatedRALocation) addInitialState(accepting);
        l.setInvariant(invariant);
        return l;
    }

    public static Expression<Boolean> invariantOf(RALocation l) {
        return ((AnnotatedRALocation) l).getInvariant();
    }
}
