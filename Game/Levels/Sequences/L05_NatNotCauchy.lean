import Game.Levels.Sequences.L04_ConstCauchy

World "Sequences"
Level 5
Title "x_n = n is Not Cauchy"

namespace Chapter5

Introduction
"
The sequence `x_n = n` is not Cauchy: consecutive terms always differ
by exactly 1, no matter how far out in the sequence you go. So no tail
of the sequence can be squeezed inside a tolerance smaller than 1.
"

/--
The sequence `x_n = n` is not Cauchy.

Reference proof: pick `ε = 1/2`. For any candidate `N`, the terms
`x_N = N` and `x_{N+1} = N+1` differ by 1 > 1/2.
-/
Statement nat_not_cauchy :
    ¬ ((fun n : ℕ ↦ (n : ℚ)) : Sequence).IsCauchy := by
  rw [Sequence.IsCauchy.coe]
  intro h
  obtain ⟨N, hN⟩ := h (1 / 2) (by norm_num)
  specialize hN N (le_refl N) (N + 1) (by omega)
  unfold dist at hN
  push_cast at hN
  have heq : |((N : ℚ) - ((N : ℚ) + 1))| = 1 := by
    rw [show ((N : ℚ) - ((N : ℚ) + 1)) = -1 by ring, abs_neg, abs_one]
  linarith

TheoremDoc Chapter5.nat_not_cauchy as "nat_not_cauchy" in "Seq"

TheoremTab "Seq"

Conclusion
"
Because consecutive terms of `x_n = n` are always distance 1 apart,
no tail is ever `½`-steady.
"

end Chapter5
