import Game.Levels.Sequences.L05_NatNotCauchy

World "Sequences"
Level 6
Title "x_n = 1/(1+n) is Cauchy"

namespace Chapter5

Introduction
"
The harmonic-style sequence `x_n = 1/(1+n)` squeezes toward 0.
Given any tolerance `ε > 0`, we can go far enough out in the sequence
that every remaining term lies inside `[0, ε]`, and so pairs of tail
terms differ by at most ε.

This is the boss level for Sequences World.
"

/--
The sequence `x_n = 1/(1+n)` is Cauchy.

Reference proof adapted from Tao, *Analysis I*, Proposition 5.1.11
(`Sequence.IsCauchy.harmonic`).

Given `ε > 0`, pick `N > 1/ε`. For `j, k ≥ N`, both `1/(1+j)` and
`1/(1+k)` lie in `[0, 1/(1+N)]`, so their distance is at most
`1/(1+N) < 1/N < ε`.
-/
Statement harmonic_cauchy :
    ((fun n : ℕ ↦ (1 : ℚ) / (1 + (n : ℚ))) : Sequence).IsCauchy := by
  rw [Sequence.IsCauchy.coe]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  have hNpos : (0 : ℚ) < N := by
    have h1 : (0 : ℚ) < 1 / ε := by positivity
    linarith
  refine ⟨N, ?_⟩
  intro j hj k hk
  unfold dist
  have hjQ : (N : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj
  have hkQ : (N : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hj1 : (1 : ℚ) + (N : ℚ) ≤ 1 + (j : ℚ) := by linarith
  have hk1 : (1 : ℚ) + (N : ℚ) ≤ 1 + (k : ℚ) := by linarith
  have hjpos : (0 : ℚ) < 1 + (j : ℚ) := by linarith
  have hkpos : (0 : ℚ) < 1 + (k : ℚ) := by linarith
  have hNp1 : (0 : ℚ) < 1 + (N : ℚ) := by linarith
  have bound_j : (1 : ℚ) / (1 + (j : ℚ)) ≤ 1 / (1 + (N : ℚ)) :=
    one_div_le_one_div_of_le hNp1 hj1
  have bound_k : (1 : ℚ) / (1 + (k : ℚ)) ≤ 1 / (1 + (N : ℚ)) :=
    one_div_le_one_div_of_le hNp1 hk1
  have nonneg_j : (0 : ℚ) ≤ (1 : ℚ) / (1 + (j : ℚ)) := by positivity
  have nonneg_k : (0 : ℚ) ≤ (1 : ℚ) / (1 + (k : ℚ)) := by positivity
  have nonneg_N : (0 : ℚ) ≤ (1 : ℚ) / (1 + (N : ℚ)) := by positivity
  have key : |(1 : ℚ) / (1 + (j : ℚ)) - (1 : ℚ) / (1 + (k : ℚ))| ≤
      (1 : ℚ) / (1 + (N : ℚ)) := by
    rw [abs_sub_le_iff]; constructor <;> linarith
  have hN_lt : (1 : ℚ) / (1 + (N : ℚ)) < ε := by
    have h1εN : (1 : ℚ) / ε < (N : ℚ) := hN
    have hεN : (1 : ℚ) < ε * (N : ℚ) := by
      rw [div_lt_iff₀ hε] at h1εN
      simpa [mul_comm] using h1εN
    have hεNp1 : (1 : ℚ) < ε * (1 + (N : ℚ)) := by
      nlinarith
    exact (div_lt_iff₀ hNp1).2 hεNp1
  linarith

TheoremDoc Chapter5.harmonic_cauchy as "harmonic_cauchy" in "Seq"

TheoremTab "Seq"

Conclusion
"
Well done! You've finished Sequences World.

The sequence `1/(1+n)` is Cauchy — its terms bunch together as they
head toward 0. In the next chapter, we'll use Cauchy sequences of
rationals to *build* the real numbers.
"

end Chapter5
