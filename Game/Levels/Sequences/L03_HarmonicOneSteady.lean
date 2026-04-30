import Game.Levels.Sequences.L02_NatNotSteady

World "Sequences"
Level 3
Title "x_n = 1/(1+n) is 1-Steady"

namespace Chapter5

Introduction
"
Consider the sequence `x_n = 1/(1+n)`: `1, 1/2, 1/3, 1/4, …`.

All of its values sit inside the interval `[0, 1]`, so any two terms
differ by at most 1. This sequence is 1-steady.
"

/--
The sequence `x_n = 1/(1+n)` is 1-steady.

Reference proof: every term lies in `[0, 1]`, so `|x_n − x_m| ≤ 1`.
-/
Statement harmonic_one_steady :
    (1 : ℚ).Steady ((fun n : ℕ ↦ (1 : ℚ) / (1 + (n : ℚ))) : Sequence) := by
  rw [Rat.Steady.coe]
  intro n m
  unfold Rat.Close
  have hn : (0 : ℚ) < 1 + (n : ℚ) := by positivity
  have hm : (0 : ℚ) < 1 + (m : ℚ) := by positivity
  have hn' : (0 : ℚ) ≤ (n : ℚ) := by positivity
  have hm' : (0 : ℚ) ≤ (m : ℚ) := by positivity
  have hnb : (1 : ℚ) / (1 + (n : ℚ)) ≤ 1 := by
    rw [div_le_one hn]
    linarith
  have hmb : (1 : ℚ) / (1 + (m : ℚ)) ≤ 1 := by
    rw [div_le_one hm]
    linarith
  have hn0 : (0 : ℚ) ≤ (1 : ℚ) / (1 + (n : ℚ)) := by positivity
  have hm0 : (0 : ℚ) ≤ (1 : ℚ) / (1 + (m : ℚ)) := by positivity
  rw [abs_sub_le_iff]
  constructor <;> linarith

TheoremDoc Chapter5.harmonic_one_steady as "harmonic_one_steady" in "Seq"

TheoremTab "Seq"

Conclusion
"
Every term of `1/(1+n)` lies in `[0, 1]`, so differences are bounded by 1.
"

end Chapter5
