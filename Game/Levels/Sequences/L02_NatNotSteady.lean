import Game.Levels.Sequences.L01_ConstZeroSteady

World "Sequences"
Level 2
Title "x_n = n is Not ε-Steady"

namespace Chapter5

Introduction
"
The sequence `x_n = n` marches off to infinity: `0, 1, 2, 3, …`.

No matter how large a tolerance ε you pick, you can always find two
terms of this sequence that are farther apart than ε. So for *every*
positive ε, `x_n = n` fails to be ε-steady.
"

/--
For every `ε > 0`, the sequence `x_n = n` is not ε-steady.

Reference proof: pick `N > ε`. Then `|x_0 − x_{N+1}| = N+1 > ε`.
-/
Statement nat_not_steady (ε : ℚ) (hε : ε > 0) :
    ¬ ε.Steady ((fun n : ℕ ↦ (n : ℚ)) : Sequence) := by
  rw [Rat.Steady.coe]
  intro h
  obtain ⟨N, hN⟩ := exists_nat_gt ε
  specialize h 0 (N + 1)
  unfold Rat.Close at h
  push_cast at h
  have hNnn : (0 : ℚ) ≤ (N : ℚ) := by exact_mod_cast (Nat.zero_le N)
  have hpos : (0 : ℚ) ≤ (N : ℚ) + 1 := by linarith
  rw [show ((0 : ℚ) - ((N : ℚ) + 1)) = -((N : ℚ) + 1) by ring,
      abs_neg, abs_of_nonneg hpos] at h
  linarith

TheoremDoc Chapter5.nat_not_steady as "nat_not_steady" in "Seq"

TheoremTab "Seq"

Conclusion
"
Because `x_n = n` is unbounded, no single ε can contain the spread
between its terms.
"

end Chapter5
