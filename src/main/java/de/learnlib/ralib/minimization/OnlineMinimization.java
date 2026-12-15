package de.learnlib.ralib.minimization;

import de.learnlib.ralib.automata.MutableRegisterAutomaton;
import de.learnlib.ralib.minimization.RefineAutomatedRA.RefinementResult;
import de.learnlib.ralib.smt.ConstraintSolver;



public class OnlineMinimization {
    public static MutableRegisterAutomaton minimize(MutableRegisterAutomaton ra, int maxSteps, ConstraintSolver solver) {
        AnnotatedRegisterAutomaton annotatedRA = AnnotateAutomaton.annotate(ra);

        RefinementResult refinementResult = null;

        for (int i = 0; i < maxSteps; i++) {
            refinementResult = RefineAutomatedRA.refine(annotatedRA, solver);
            if (!refinementResult.isRefined()) {
                break;
            }
            annotatedRA = refinementResult.getAutomaton();
        }

        return annotatedRA;
    }

    public static MutableRegisterAutomaton minimize(MutableRegisterAutomaton ra, ConstraintSolver solver) {
        return minimize(ra, Integer.MAX_VALUE, solver);
    }
}
