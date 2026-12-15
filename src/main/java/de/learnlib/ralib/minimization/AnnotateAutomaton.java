package de.learnlib.ralib.minimization;

import java.util.HashMap;
import java.util.Map;

import de.learnlib.ralib.automata.MutableRegisterAutomaton;
import de.learnlib.ralib.automata.RALocation;
import de.learnlib.ralib.automata.Transition;
import gov.nasa.jpf.constraints.api.Expression;
import gov.nasa.jpf.constraints.util.ExpressionUtil;

public class AnnotateAutomaton {
    public static AnnotatedRegisterAutomaton annotate(MutableRegisterAutomaton ra) {
        AnnotatedRegisterAutomaton annotatedRA = new AnnotatedRegisterAutomaton(ra.getConstants(), ra.getInitialRegisters());
        Map<RALocation, AnnotatedRALocation> locationMap = new HashMap<>();

        for (RALocation l : ra.getStates()) {
            Expression<Boolean> invariant = ExpressionUtil.TRUE; // adapt to your TRUE constant
            AnnotatedRALocation annotatedLocation = annotatedRA.addState(l.isAccepting(), invariant);
            locationMap.put(l, annotatedLocation);
            if (l.equals(ra.getInitialState())) {
                annotatedRA.setInitialState(annotatedLocation);
            }
        }

        for (Transition t : ra.getTransitions()) {
            AnnotatedRALocation src = locationMap.get(t.getSource());
            AnnotatedRALocation dst = locationMap.get(t.getDestination());
            Transition annotatedTransition =
                    new Transition(t.getLabel(), t.getGuard(), src, dst, t.getAssignment());
            annotatedRA.addTransition(src, t.getLabel(), annotatedTransition);
        }

        return annotatedRA;
    }
}
