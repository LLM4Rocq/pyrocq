"""
Integration tests for Pyrocq - testing complete workflows and feedback integration.

These tests focus on testing complete workflows and cross-method integration.
"""

import pytest

from pyrocq import Pyrocq, RocqError


class TestFeedbackIntegration:
    """Test feedback field integration across methods."""

    def test_feedback_command_outputs(self, example_files, pyrocq_server):
        """Test that feedback captures command outputs correctly."""
        with Pyrocq() as client:
            state = client.start("./examples/foo.v", "addnC")

            # Execute various commands and check feedback
            commands = ["Search nat.", "Print nat.", "Check nat.", "induction n."]

            for cmd in commands:
                state = client.run(state, cmd)
                print(f"Command '{cmd}' feedback:")
                for level, msg in state.feedback:
                    print(f"  Level {level}: {msg[:100]}...")  # Truncate long messages
                    assert isinstance(level, int)
                    assert isinstance(msg, str)
                    assert len(msg) > 0  # Should have non-empty messages


class TestIntegratedWorkflow:
    """Test complete workflow examples."""

    def test_complete_workflow(self, pyrocq_server):
        """Test a complete proof workflow."""
        try:
            with Pyrocq() as client:
                # Set workspace
                client.set_workspace(debug=False, dir="./examples/")

                # Get file contents
                toc = client.toc("./examples/foo.v")
                print(f"File contains: {[name for name, _ in toc]}")

                # Start proof
                state = client.start("./examples/foo.v", "addnC")
                print(f"Started proof, state: {state.st}")

                # Get initial goals
                goals = client.goals(state)
                print(f"Initial goals: {len(goals)}")

                # Execute tactics step by step
                state = client.run(state, "induction n.")
                state = client.run(state, "simpl.")

                # Check if proof is complete
                if state.proof_finished:
                    print("Proof completed!")
                else:
                    remaining_goals = client.goals(state)
                    print(f"Proof in progress, {len(remaining_goals)} goals remaining")

                # Distinct states with the same goals have the same hash
                state2 = client.run(state, "simpl.")
                state3 = client.run(state2, "idtac.")
                p_equal = state2.st == state3.st
                g_equal = client.state_hash(state2) == client.state_hash(state3)
                print(f"States equal: Physical: {p_equal}, Goals: {g_equal}")

                # Get state hash
                hash_val = client.state_hash(state)
                print(f"State hash: {hash_val}")

                # All assertions
                assert isinstance(toc, list)
                assert state.st is not None
                assert isinstance(goals, list)
                assert isinstance(state.proof_finished, bool)
                assert p_equal == False
                assert g_equal == True
                assert isinstance(hash_val, int)

        except RocqError as e:
            print(f"Rocq error: {e.message} (code: {e.code})")
            # Re-raise to fail the test if this is unexpected
            raise
        except Exception as e:
            print(f"Unexpected error: {e}")
            raise

    def test_complete_workflow_with_feedback(self, example_files, pyrocq_server):
        """Test complete workflow using root state, positions and feedback."""
        with Pyrocq() as client:
            # Get root state with feedback
            root_state = client.get_root_state("./examples/foo.v")
            print(f"Root state: {root_state.st}")
            print(f"Root feedback messages: {len(root_state.feedback)}")

            # Get state at specific position
            pos_state = client.get_state_at_pos("./examples/foo.v", line=1, character=0)
            print(f"Position state: {pos_state.st}")

            # Start proof and use run method with feedback
            state = client.start("./examples/foo.v", "addnC")
            print(f"Initial proof state feedback: {len(state.feedback)}")

            # Execute command with run method
            state = client.run(state, "induction n.")
            print(f"After induction feedback: {len(state.feedback)}")

            # Execute search with run method and inspect feedback
            search_state = client.run(state, "Search (_ + _).")
            search_feedback = [
                msg
                for level, msg in search_state.feedback
                if "Search" in msg or "+" in msg
            ]
            print(f"Search feedback entries: {len(search_feedback)}")

            # Verify all operations returned valid results
            assert root_state.st is not None
            assert pos_state.st is not None
            assert state.st is not None
            assert isinstance(search_state.feedback, list)


if __name__ == "__main__":
    # Allow running the test file directly
    pytest.main([__file__, "-v", "--tb=short"])
