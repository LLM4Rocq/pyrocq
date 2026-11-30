Require Import Arith.

Definition f (n : nat) := n + 1.

Section S.
Variable a : nat.
Lemma l1 : a + 0 = a.
Proof.
  rewrite Nat.add_0_r. reflexivity.
Qed.
End S.

Theorem t2 (n : nat) : n + 0 = n /\ 0 + n = n.
Proof.
  split.
  - bad_tac.
  - reflexivity.
Qed.

Notation "x +++ y" := (x + y) (at level 50).
Inductive c := A | B.
