from pyrocq import Pyrocq, pp_goal

with Pyrocq(workspace="./examples/") as rocq:
    print([name for name, _ in rocq.toc("./examples/foo.v")])
    s0 = rocq.start("./examples/foo.v", "addnC")
    s = rocq.run(s0, "timeout 1 induction n.", timeout=5)
    for g in rocq.goals(s):
        print(pp_goal(g), end="\n\n")
    s = rocq.run(s, "simpl.")
    s = rocq.run(s0, "by elim: n => //= ? ->.")
    print("State:", s)
