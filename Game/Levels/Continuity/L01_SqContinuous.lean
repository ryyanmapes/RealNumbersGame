import Game.Metadata
import Game.Continuity.Definition

World "Continuity"
Level 1
Title "`x^2` is continuous everywhere"

Introduction
"
Show that `f(x) = x^2` is continuous on all of `ℝ`,
in the ε–δ form of Tao's Proposition 9.4.7 (b).

**Strategy.** Given `x₀ : ℝ` and `ε > 0`, propose

  `δ = min 1 (ε / (2 * |x₀| + 1))`

Then for any `x` with `|x - x₀| ≤ δ`:

1. `|x - x₀| ≤ 1` forces `|x + x₀| ≤ 2 * |x₀| + 1`.
2. The identity `x^2 - x₀^2 = (x - x₀)(x + x₀)` rewrites the goal.
3. Multiply the two bounds and cancel the denominator.
"

/--
For every `x₀ : ℝ` and `ε > 0`, there is a `δ > 0` such that
`|x^2 - x₀^2| ≤ ε` whenever `|x - x₀| ≤ δ`.
-/
Statement sq_continuous :
    ∀ x₀ : ℝ, ∀ ε : ℝ, ε > 0 → ∃ δ > 0, ∀ x : ℝ,
      |x - x₀| ≤ δ → |x ^ 2 - x₀ ^ 2| ≤ ε := by
  intro x₀ ε hε
  have habs_nonneg : (0 : ℝ) ≤ |x₀| := abs_nonneg x₀
  have hden_pos : (0 : ℝ) < 2 * |x₀| + 1 := by
    linarith
  have hδpos : (0 : ℝ) < min 1 (ε / (2 * |x₀| + 1)) := by
    exact lt_min zero_lt_one (div_pos hε hden_pos)
  refine ⟨min 1 (ε / (2 * |x₀| + 1)), hδpos, ?_⟩
  intro x hxδ
  have hδboth : |x - x₀| ≤ 1 ∧ |x - x₀| ≤ ε / (2 * |x₀| + 1) :=
    le_and_le_of_le_min _ _ _ hxδ
  have hδ1 : |x - x₀| ≤ 1 := hδboth.left
  have hδ2 : |x - x₀| ≤ ε / (2 * |x₀| + 1) := hδboth.right
  have hsum : |x + x₀| ≤ 2 * |x₀| + 1 := abs_add_le_two_mul_abs_add_one x x₀ hδ1
  have hmul1 : |x - x₀| * |x + x₀| ≤ |x - x₀| * (2 * |x₀| + 1) := by
    exact mul_le_mul_of_nonneg_left hsum (abs_nonneg (x - x₀))
  have hmul2 : |x - x₀| * (2 * |x₀| + 1) ≤ (ε / (2 * |x₀| + 1)) * (2 * |x₀| + 1) := by
    exact mul_le_mul_of_nonneg_right hδ2 hden_pos.le
  have hcancel : (ε / (2 * |x₀| + 1)) * (2 * |x₀| + 1) = ε := by
    field_simp [ne_of_gt hden_pos]
  rw [sq_sub_sq_factor, abs_mul]
  exact le_trans (le_trans hmul1 hmul2) (by simpa [hcancel])

TheoremDoc sq_continuous as "sq_continuous" in "Cont"

NewTheorem
  sq_sub_sq_factor abs_add_le_two_mul_abs_add_one
  abs_nonneg_real zero_lt_one_real div_pos_real lt_min_real
  le_and_le_of_le_min le_trans_real ne_of_gt_real
  abs_mul_real mul_le_mul_of_nonneg_left_real mul_le_mul_of_nonneg_right_real

TheoremTab "Cont"

Conclusion
"
Quadratic growth is still tame on a small neighborhood of `x₀`:
once `|x - x₀|` is small, the factor `|x + x₀|` stays bounded, so the
difference of squares can be made arbitrarily small.
"
