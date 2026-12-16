package de.learnlib.ralib.minimization;

import org.testng.Assert;
import org.testng.annotations.Test;

import de.learnlib.ralib.RaLibTestSuite;
import de.learnlib.ralib.TestUtil;
import de.learnlib.ralib.automata.MutableRegisterAutomaton;
import de.learnlib.ralib.automata.xml.RegisterAutomatonExporter;
import de.learnlib.ralib.automata.xml.RegisterAutomatonImporter;
import de.learnlib.ralib.refinement.OnlineRefinement;
import de.learnlib.ralib.smt.ConstraintSolver;

public class RefinementTestSuite extends RaLibTestSuite {

    @Test
    public void testRefinement() {
        RegisterAutomatonImporter loader = TestUtil.getLoader(
                "/de/learnlib/ralib/automata/xml/login.xml");
        MutableRegisterAutomaton model =
                (MutableRegisterAutomaton) loader.getRegisterAutomaton();

        Integer numberOfStates = model.getStates().size();

        MutableRegisterAutomaton refined = refineFull(model);
        Integer numberOfStatesAfterRefinement = refined.getStates().size();

        Assert.assertNotNull(refined);
        Assert.assertFalse(refined.getStates().isEmpty());
        Assert.assertTrue(numberOfStatesAfterRefinement >= numberOfStates);
        RegisterAutomatonExporter.write(refined, loader.getConstants(), System.out);
    }

    private MutableRegisterAutomaton refineFull(MutableRegisterAutomaton automaton) {
        return OnlineRefinement.refineFull(automaton, 2, new ConstraintSolver());
    }
}
