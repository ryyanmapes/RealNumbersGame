import Game.Metadata
import Game.Sequences.Basic

World "Sequences"
Level 1
Title "A Constant Sequence is 0-Steady"

namespace Chapter5

Introduction
"
Welcome to Sequences World!

A sequence of rationals is a function `ℕ → ℚ`. We say a sequence is
**ε-steady** when any two terms are within ε of each other:
for all `n, m`, `|x_n − x_m| ≤ ε`.

The simplest sequence is a constant one: `x_n = c` for every `n`.
Such a sequence never moves, so every pair of terms has distance 0.

Show that for any `c`, the constant sequence is 0-steady.
"

/--
The constant sequence `x_n = c` is 0-steady.

Reference proof adapted from Tao, *Analysis I*, Example 5.1.5.
-/
Statement const_zero_steady (c : ℚ) :
    (0 : ℚ).Steady ((fun _ : ℕ ↦ c) : Sequence) := by
  rw [Rat.Steady.coe]
  intro n m
  simp [Rat.Close]

TheoremDoc Chapter5.const_zero_steady as "const_zero_steady" in "Seq"
NewTheorem Chapter5.Rat.Steady.coe Chapter5.Rat.Close_def Chapter5.Rat.Close

TheoremTab "Seq"

Conclusion
"
All terms of a constant sequence agree, so their distance is 0 — which is
certainly `≤ 0`.
"

end Chapter5
