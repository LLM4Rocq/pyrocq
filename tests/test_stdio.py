"""
Test for stdio communication with the pyrocq-server subprocess.

These tests verify that the Pyrocq client can communicate with
pyrocq-server via stdin/stdout subprocess communication (newline-delimited
JSON-RPC), which is the only transport pyrocq supports.

Note: These tests require pyrocq-server (see conftest.py).
Tests will be skipped if it is not found.
"""

import pytest

from pyrocq import Pyrocq, RocqError


class TestStdioMode:
    """Test stdio subprocess communication mode."""

    def test_stdio_smoke_test(self, pyrocq_server, example_files):
        """Quick smoke test to verify basic stdio functionality."""
        print("Creating stdio client...")
        client = Pyrocq()
        print("Connecting to subprocess...")
        client.connect()

        print("Checking process status...")
        assert client.process is not None
        assert client.process.poll() is None  # Process should be running
        print(f"pyrocq-server process PID: {client.process.pid}")

        print("Testing set_workspace...")
        try:
            client.set_workspace(debug=False, dir="./examples/")
            print("set_workspace succeeded!")
        except Exception as e:
            print(f"set_workspace failed: {e}")
            # Check if process is still alive
            if client.process is not None and client.process.poll() is not None:
                print(f"Process died with code {client.process.returncode}")
            raise
        finally:
            print("Closing client...")
            client.close()
            print("Smoke test completed")

    def test_stdio_basic_workflow(self, pyrocq_server, example_files):
        """Test basic proof workflow in stdio mode."""
        with Pyrocq() as client:
            # Set workspace
            client.set_workspace(debug=False, dir="./examples/")

            # Get table of contents
            toc = client.toc("./examples/foo.v")
            assert isinstance(toc, list)
            assert len(toc) > 0
            print(f"TOC: {len(toc)} items")

            # Start proof
            state = client.start("./examples/foo.v", "addnC")
            assert state.st is not None
            print(f"Started proof, state: {state.st}")

            # Get initial goals
            goals = client.goals(state)
            assert isinstance(goals, list)
            print(f"Initial goals: {len(goals)}")

            # Execute a tactic
            state = client.run(state, "induction n.")
            assert state.st is not None
            print(f"After induction, state: {state.st}")

    def test_stdio_state_at_pos_operations(self, pyrocq_server, example_files):
        """Test state-related operations in stdio mode."""
        with Pyrocq() as client:
            client.set_workspace(debug=False, dir="./examples/")

            # Test get_root_state
            root_state = client.get_root_state("./examples/foo.v")
            assert root_state.st is not None
            print(f"Root state: {root_state.st}")

            # Test get_state_at_pos
            pos_state = client.get_state_at_pos("./examples/foo.v", line=1, character=0)
            assert pos_state.st is not None
            print(f"Position state: {pos_state.st}")

            # Test start
            start_state = client.start("./examples/foo.v", "addnC")
            assert start_state.st is not None

            # Test state_hash
            hash_val = client.state_hash(start_state)
            assert isinstance(hash_val, int)
            print(f"State hash: {hash_val}")

    def test_stdio_search_commands(self, pyrocq_server, example_files):
        """Test search commands in stdio mode."""
        with Pyrocq() as client:
            client.set_workspace(debug=False, dir="./examples/")
            state = client.start("./examples/foo.v", "addnC")

            # Execute search command
            search_state = client.run(state, "Search nat.")
            assert isinstance(search_state.feedback, list)

            # Check that feedback contains search results
            search_feedback = [
                msg
                for level, msg in search_state.feedback
                if "nat" in msg.lower() or "search" in msg.lower()
            ]
            print(f"Search feedback entries: {len(search_feedback)}")

    def test_stdio_error_handling(self, pyrocq_server, example_files):
        """Test error handling in stdio mode."""
        with Pyrocq() as client:
            client.set_workspace(debug=False, dir="./examples/")

            # Test with invalid theorem name
            with pytest.raises(RocqError):
                client.start("./examples/foo.v", "nonexistent_theorem")


class TestStdioConstructor:
    """Test constructor behavior for stdio mode."""

    def test_stdio_constructor_valid(self):
        """Test valid stdio constructor."""
        client = Pyrocq()
        assert client.process is None  # Not connected yet
        assert client.workspace is None

    def test_constructor_invalid_args(self, tmp_path):
        """Test invalid constructor arguments: a missing server binary."""
        client = Pyrocq(server=str(tmp_path / "no-such-pyrocq-server"))
        with pytest.raises(FileNotFoundError):
            client.connect()
        assert client.process is None


if __name__ == "__main__":
    # Allow running the test file directly
    pytest.main([__file__, "-v", "--tb=short"])
