package de.learnlib.ralib.minimization;

import org.testng.Assert;
import org.testng.annotations.Test;

import de.learnlib.ralib.RaLibTestSuite;
import de.learnlib.ralib.TestUtil;
import de.learnlib.ralib.automata.MutableRegisterAutomaton;
import de.learnlib.ralib.automata.xml.RegisterAutomatonExporter;
import de.learnlib.ralib.automata.xml.RegisterAutomatonImporter;
import de.learnlib.ralib.smt.ConstraintSolver;

public class MinimizationTestSuite extends RaLibTestSuite {

    @Test
    public void testMinimization() {
        RegisterAutomatonImporter loader = TestUtil.getLoader(
                "/de/learnlib/ralib/automata/xml/login.xml");
        MutableRegisterAutomaton model =
                (MutableRegisterAutomaton) loader.getRegisterAutomaton();

        MutableRegisterAutomaton minimized = minimize(model);

        Assert.assertNotNull(minimized);
        Assert.assertFalse(minimized.getStates().isEmpty());
        RegisterAutomatonExporter.write(minimized, loader.getConstants(), System.out);
    }

    private MutableRegisterAutomaton minimize(MutableRegisterAutomaton automaton) {
        return OnlineMinimization.minimize(automaton, 2, new ConstraintSolver());
    }
}
