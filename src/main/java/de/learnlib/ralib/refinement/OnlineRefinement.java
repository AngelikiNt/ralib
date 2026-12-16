package de.learnlib.ralib.refinement;

import de.learnlib.ralib.automata.MutableRegisterAutomaton;
import de.learnlib.ralib.refinement.RefineAutomatedRA.RefinementResult;
import de.learnlib.ralib.smt.ConstraintSolver;

public class OnlineRefinement {

    /**
     * @param maxSteps           overall cap on refinement steps
     * @param maxParameterSplits cap on phase-2 (parameter) steps; 0 = registers only
     */
    public static MutableRegisterAutomaton refineFull(MutableRegisterAutomaton ra, int maxSteps,
            int maxParameterSplits, ConstraintSolver solver) {
        AnnotatedRegisterAutomaton annotatedRA = AnnotateAutomaton.annotate(ra);
        int parameterSplits = 0;

        for (int i = 0; i < maxSteps; i++) {
            boolean allowParameters = parameterSplits < maxParameterSplits;
            RefinementResult result = RefineAutomatedRA.refine(annotatedRA, solver, allowParameters);
            if (!result.isRefined()) {
                break;
            }
            if (result.isParameterSplit()) {
                parameterSplits++;
            }
            annotatedRA = result.getAutomaton();
        }
        return annotatedRA;
    }

    public static MutableRegisterAutomaton refineFull(MutableRegisterAutomaton ra, int maxSteps, ConstraintSolver solver) {
        return refineFull(ra, maxSteps, Integer.MAX_VALUE, solver);
    }

    public static MutableRegisterAutomaton refineFull(MutableRegisterAutomaton ra, ConstraintSolver solver) {
        return refineFull(ra, Integer.MAX_VALUE, solver);
    }
}
