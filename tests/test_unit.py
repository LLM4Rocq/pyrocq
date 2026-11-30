"""
Unit tests for Pyrocq - testing individual methods with server connection.

These tests focus on testing individual API methods and components.
"""

import pytest
from pathlib import Path

from pyrocq import Goals, Method, Pyrocq, RocqError, State, pp_goal
from pyrocq.protocol import StartParams


class TestPyrocqConstructor:
    """Test constructor examples from docstrings."""

    def test_constructor_example(self, pyrocq_server):
        """Test basic constructor example."""
        client = Pyrocq(server=pyrocq_server)
        assert client.server == pyrocq_server
        assert client.workspace is None
        assert client.process is None  # Not connected yet

    def test_constructor_workspace_example(self, pyrocq_server):
        """Test constructor with a workspace (resolved to an absolute path)."""
        client = Pyrocq(server=pyrocq_server, workspace="./examples/")
        assert client.workspace == str(Path("./examples/").resolve())
        assert client.process is None


class TestConnectionMethods:
    """Test connection method examples."""

    def test_connect_close_example(self, pyrocq_server):
        """Test connect and close example."""
        client = Pyrocq()
        client.connect()
        # Connection should be established
        assert client.process is not None
        assert client.process.poll() is None
        process = client.process
        client.close()
        assert client.process is None
        assert process.poll() is not None

    def test_context_manager_example(self, example_files, pyrocq_server):
        """Test context manager example from class docstring."""
        with Pyrocq() as client:
            # Connection should be automatic
            assert client.process is not None
            # Try basic operation
            state = client.start(example_files["foo_v"], "addnC")
            assert state.st is not None
            assert isinstance(state.proof_finished, bool)
        assert client.process is None


class TestQueryMethod:
    """Test query method examples."""

    def test_query_example(self, pyrocq_server):
        """Test low-level query example."""
        client = Pyrocq()
        client.connect()
        try:
            # Use StartParams as in the example
            file = str(Path("./examples/foo.v").resolve())
            params = StartParams(file=file, thm="addnC")
            response = client.query(Method.START.value, params.to_json())
            assert isinstance(response, dict)
            assert isinstance(State.from_json(response), State)
        finally:
            client.close()

    def test_call_example(self, pyrocq_server):
        """Test typed call example."""
        with Pyrocq() as client:
            file = str(Path("./examples/foo.v").resolve())
            response = client.call(Method.START, StartParams(file=file, thm="addnC"))
            assert isinstance(response, State)


class TestStartMethod:
    """Test start method examples."""

    def test_start_basic_example(self, example_files, pyrocq_server):
        """Test basic start example."""
        with Pyrocq() as client:
            state = client.start("./examples/foo.v", "addnC")
            print(f"Initial state: {state.st}, finished: {state.proof_finished}")
            assert state.st is not None
            assert isinstance(state.proof_finished, bool)

    def test_start_with_workspace_setup(self, example_files, pyrocq_server):
        """Test start with workspace setup."""
        with Pyrocq() as client:
            # Setup workspace first
            client.set_workspace(debug=False, dir="./examples/")
            state = client.start("./examples/foo.v", "addnC")
            assert state.st is not None


class TestRunMethod:
    """Test run method examples."""

    def test_run_tactic_examples(self, example_files, pyrocq_server):
        """Test run method with tactics."""
        with Pyrocq() as client:
            state = client.start("./examples/foo.v", "addnC")

            # Execute tactic
            state = client.run(state, "induction n.")
            assert state.st is not None

            # Execute with timeout
            state = client.run(state, "auto.", timeout=5)
            assert state.st is not None

    def test_run_search_commands(self, example_files, pyrocq_server):
        """Test run method with search commands."""
        with Pyrocq() as client:
            state = client.start("./examples/foo.v", "addnC")

            # Execute search command and check feedback
            state = client.run(state, "Search nat.")
            assert state.st is not None
            assert hasattr(state, "feedback")
            assert isinstance(state.feedback, list)

            # Check feedback contains search results
            for level, msg in state.feedback:
                print(f"Level {level}: {msg}")
                assert isinstance(level, int)
                assert isinstance(msg, str)

    def test_run_print_commands(self, example_files, pyrocq_server):
        """Test run method with print commands."""
        with Pyrocq() as client:
            state = client.start("./examples/foo.v", "addnC")

            # Execute print command
            state = client.run(state, "Print list.")
            assert state.st is not None
            print("Print output in feedback:", state.feedback)
            assert isinstance(state.feedback, list)

    def test_run_check_commands(self, example_files, pyrocq_server):
        """Test run method with check commands."""
        with Pyrocq() as client:
            state = client.start("./examples/foo.v", "addnC")

            # Execute check command
            state = client.run(state, "Check (1 + 1).")
            assert state.st is not None
            print("Print output in feedback:", state.feedback)
            assert isinstance(state.feedback, list)


class TestGoalsMethod:
    """Test goals method examples."""

    def test_goals_example(self, example_files, pyrocq_server):
        """Test goals method example."""
        with Pyrocq() as client:
            state = client.start("./examples/foo.v", "addnC")
            goals = client.goals(state)
            assert isinstance(goals, list)
            assert hasattr(goals[0], "ty")
            assert hasattr(goals[0], "hyps")
            assert isinstance(pp_goal(goals[0]), str)

            print(f"Number of goals: {len(goals)}")
            for i, goal in enumerate(goals):
                print(f"Goal {i}: {pp_goal(goal)}")


class TestStateHashMethod:
    """Test state_hash method examples."""

    def test_state_hash_example(self, example_files, pyrocq_server):
        """Test state_hash method example."""
        with Pyrocq() as client:
            state = client.start("./examples/foo.v", "addnC")
            hash_value = client.state_hash(state)
            print(f"State hash: {hash_value}")

            assert isinstance(hash_value, int)


class TestTocMethod:
    """Test toc method examples."""

    def test_toc_example(self, pyrocq_server):
        """Test toc method example."""
        with Pyrocq() as client:
            toc = client.toc("./examples/foo.v")
            assert isinstance(toc, list)
            assert all(isinstance(item, tuple) and len(item) == 2 for item in toc)

            print("Available definitions:")
            for name, definitions in toc:
                for definition in definitions:
                    print(f"  {name}: {definition.detail}")


class TestRocqErrorHandling:
    """Test RocqError examples."""

    def test_rocq_error_example(self, pyrocq_server):
        """Test RocqError handling example."""
        try:
            with Pyrocq() as client:
                # Try to start with non-existent file - should raise RocqError
                state = client.start("./nonexistent.v", "theorem")
        except RocqError as e:
            print(f"Rocq error {e.code}: {e.message}")
            assert hasattr(e, "code")
            assert hasattr(e, "message")
            assert isinstance(e.code, int)
            assert isinstance(e.message, str)
        except FileNotFoundError:
            # This is also acceptable - the file doesn't exist
            pass


class TestPositionBasedMethods:
    """Test position-based state retrieval methods."""

    def test_get_state_at_pos_examples(self, example_files, pyrocq_server):
        """Test get_state_at_pos method."""
        with Pyrocq() as client:
            # Get state at beginning of proof
            state = client.get_state_at_pos("./examples/foo.v", line=4, character=0)
            print(f"State at start: {state.st}, finished: {state.proof_finished}")
            assert state.st is not None
            assert not state.proof_finished
            assert hasattr(state, "feedback")

            # Get state in middle of proof and check goals
            state = client.get_state_at_pos("./examples/foo.v", line=5, character=2)
            goals = client.goals(state)
            print(f"Goals at position: {goals}")
            assert goals

            # Get state at end of proof
            state = client.get_state_at_pos("./examples/foo.v", line=7, character=0)
            print(f"Proof finished: {state.proof_finished}")
            assert state.proof_finished

    def test_get_root_state_examples(self, example_files, pyrocq_server):
        """Test get_root_state method."""
        with Pyrocq() as client:
            # Get the root state of a file
            root_state = client.get_root_state("./examples/foo.v")
            print(f"Root state: {root_state.st}")
            assert root_state.st is not None


class TestCompleteGoals:
    """Test complete_goals functionality."""

    def test_complete_goals_start(self, example_files, pyrocq_server):
        """Test complete goals at the beginning of a proof."""
        with Pyrocq() as client:
            state = client.start("./examples/foo.v", "addnAC")
            complete_goals = client.complete_goals(state)
            assert isinstance(complete_goals, Goals)
            assert Goals.from_json(complete_goals.to_json()) == complete_goals

    def test_complete_goals_end(self, example_files, pyrocq_server):
        """Test complete goals at the end of a proof."""
        with Pyrocq() as client:
            state = client.start("./examples/foo.v", "addnC")
            state = client.run(state, "by elim: n => //= ? ->.")
            assert state.proof_finished
            complete_goals = client.complete_goals(state)
            assert Goals.from_json(complete_goals.to_json()) == complete_goals
            assert complete_goals.goals == []

    def test_complete_goals_outside_proof(self, example_files, pyrocq_server):
        """complete_goals returns None when no proof is open."""
        with Pyrocq() as client:
            root_state = client.get_root_state("./examples/foo.v")
            assert client.complete_goals(root_state) is None
            assert client.goals(root_state) == []


if __name__ == "__main__":
    # Allow running the test file directly
    pytest.main([__file__, "-v", "--tb=short"])
