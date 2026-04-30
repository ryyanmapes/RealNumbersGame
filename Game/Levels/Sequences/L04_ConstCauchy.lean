import Game.Levels.Sequences.L03_HarmonicOneSteady
import Game.Sequences.Definition

World "Sequences"
Level 4
Title "Every Constant Sequence is Cauchy"

namespace Chapter5

Introduction
"
A sequence is **Cauchy** when, for every `ε > 0`, it is eventually
ε-steady — meaning some tail of the sequence is ε-steady.

Constant sequences are the simplest Cauchy sequences: *any* tolerance
works from the very beginning, because every term is the same.
"

/--
For every `c`, the constant sequence `x_n = c` is Cauchy.

Reference proof: take `N = 0`. Any two terms equal `c`, so `|c − c| = 0 ≤ ε`.
-/
Statement const_cauchy (c : ℚ) :
    ((fun _ : ℕ ↦ c) : Sequence).IsCauchy := by
  rw [Sequence.IsCauchy.coe]
  intro ε hε
  refine ⟨0, ?_⟩
  intro j _ k _
  simp [dist]
  linarith

TheoremDoc Chapter5.const_cauchy as "const_cauchy" in "Seq"
NewTheorem Chapter5.Sequence.IsCauchy.coe Chapter5.dist

TheoremTab "Seq"

Conclusion
"
A constant sequence is the prototypical Cauchy sequence — it never
moves at all.
"

end Chapter5
