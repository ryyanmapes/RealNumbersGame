import Game.Metadata
import Game.Continuity.Definition

World "Continuity"
Level 2
Title "1/x is continuous on (0, ∞)"

Introduction
"
Show that `f(x) = 1/x` is continuous on the positive reals,
in the ε–δ form of Tao's Proposition 9.4.7 (d).

**Strategy.** Given `x₀ > 0` and `ε > 0`, propose

  `δ = min (x₀/2) (ε * x₀ * x₀ / 2)`

Then for any `x > 0` with `|x - x₀| ≤ δ`:

1. `|x - x₀| ≤ x₀/2` forces `x₀/2 ≤ x`, hence `x * x₀ ≥ x₀ * x₀ / 2`.
2. The identity `1/x - 1/x₀ = (x₀ - x)/(x * x₀)` rewrites the goal.
3. Dividing and multiplying by `ε` closes the estimate.
"

/--
For every `x₀ > 0` and `ε > 0`, there is a `δ > 0` such that
`|1/x - 1/x₀| ≤ ε` whenever `x > 0` and `|x - x₀| ≤ δ`.
-/
Statement inv_continuous :
    ∀ x₀ : ℝ, x₀ > 0 → ∀ ε : ℝ, ε > 0 → ∃ δ > 0, ∀ x : ℝ, x > 0 →
      |x - x₀| ≤ δ → |1 / x - 1 / x₀| ≤ ε := by
  intro x₀ hx₀ ε hε
  have hδpos : (0 : ℝ) < min (x₀ / 2) (ε * x₀ * x₀ / 2) := by
    positivity
  refine ⟨min (x₀ / 2) (ε * x₀ * x₀ / 2), hδpos, ?_⟩
  intro x hxpos hxδ
  have hδboth : |x - x₀| ≤ x₀ / 2 ∧ |x - x₀| ≤ ε * x₀ * x₀ / 2 := by
    exact le_and_le_of_le_min _ _ _ hxδ
  have hδ1 : |x - x₀| ≤ x₀ / 2           := hδboth.left
  have hδ2 : |x - x₀| ≤ ε * x₀ * x₀ / 2 := hδboth.right
  have hx_bounds : -(x₀ / 2) ≤ x - x₀ ∧ x - x₀ ≤ x₀ / 2 := by
    exact abs_le.mp hδ1
  have hx_lower : x₀ / 2 ≤ x := by
    linarith [hx_bounds.left]
  have hxx₀pos : (0 : ℝ) < x * x₀ := by
    positivity
  have hhalf_mul : (x₀ / 2) * x₀ ≤ x * x₀ := by
    exact mul_le_mul_right_of_pos _ _ _ hx₀ hx_lower
  have hxx₀lower : x₀ * x₀ / 2 ≤ x * x₀ := by
    linarith
  have hrew : ε * x₀ * x₀ / 2 = ε * (x₀ * x₀ / 2) := by ring
  rw [hrew] at hδ2
  have heq : (1 : ℝ) / x - 1 / x₀ = (x₀ - x) / (x * x₀) :=
    lemma_1 x x₀ hxpos hx₀
  rw [heq, abs_div, abs_of_pos hxx₀pos, abs_sub_comm, div_le_iff₀ hxx₀pos]
  have hδ2' : |x - x₀| ≤ (x₀ * x₀ / 2) * ε := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hδ2
  have hmulε : (x₀ * x₀ / 2) * ε ≤ (x * x₀) * ε := by
    exact mul_le_mul_right_of_pos _ _ _ hε hxx₀lower
  exact le_trans hδ2' (by simpa [mul_comm, mul_left_comm, mul_assoc] using hmulε)

theorem inv_cont_gameplay : ∀ x₀ : ℝ, x₀ > 0 → ∀ ε : ℝ, ε > 0 → ∃ δ > 0, ∀ x : ℝ, x > 0 →
      |x - x₀| ≤ δ → |1 / x - 1 / x₀| ≤ ε := by {
click_goal
click_goal
refine Exists.intro (min (x₀ * (1 / 2)) (x₀ * x₀ * ε * (1 / 2))) ?_
click_goal
positivity
click_goal
click_goal
drag_to le_and_le_of_le_min h
click_prop thm_le_and_le_of_le_min
drag_to abs_le_real thm_left
click_prop thm_left
delete_theorem thm_right1
drag_to add_le_add_right_real thm_left1
specialize_forall_as thm_add_le_add_right_real thm_add_le_add_right_real c (x₀)
drag_rw_hyp_rhs_at thm_add_le_add_right_real [sub_eq_add_neg_real] [1]
drag_rw_hyp_rhs thm_add_le_add_right_real [add_assoc_real]
drag_rw_hyp_rhs_at thm_add_le_add_right_real [add_comm_real] [2]
drag_rw_hyp_rhs_at thm_add_le_add_right_real [← sub_eq_add_neg_real] [2]
drag_rw_hyp_rhs_at thm_add_le_add_right_real [sub_self_real] [2]
drag_rw_hyp_lhs_at thm_add_le_add_right_real [neg_eq_mul_neg_one_real] [1]
drag_rw_hyp_lhs_at thm_add_le_add_right_real [mul_assoc_real] [1]
drag_rw_hyp_lhs_at thm_add_le_add_right_real [eq_mul_one_real] [2]
drag_rw_hyp_lhs thm_add_le_add_right_real [← mul_add_real]
drag_rw_hyp_lhs_at thm_add_le_add_right_real [← neg_eq_mul_neg_one_real] [2,1]
drag_rw_hyp_lhs_at thm_add_le_add_right_real [← add_comm_real] [2]
drag_rw_hyp_lhs_at thm_add_le_add_right_real [← sub_eq_add_neg_real] [2]
drag_rw_hyp_rhs thm_add_le_add_right_real [add_zero_real]
drag_apply mul_le_mul_right_of_pos hx₀
drag_to thm_add_le_add_right_real thm_mul_le_mul_right_of_pos
delete_theorem thm_mul_le_mul_right_of_pos
drag_rw_hyp_lhs_at thm_mul_le_mul_right_of_pos1 [lemma_2] [1,2]
drag_apply mul_le_mul_right_of_pos hε
drag_to thm_mul_le_mul_right_of_pos thm_mul_le_mul_right_of_pos1
delete_theorem thm_mul_le_mul_right_of_pos
drag_apply lemma_1 hx
drag_to hx₀ thm_lemma_1
delete_theorem thm_left1
delete_theorem thm_add_le_add_right_real
delete_theorem thm_mul_le_mul_right_of_pos1
drag_rw_lhs_at [thm_lemma_1] [1]
drag_rw_lhs [abs_div_real]
drag_apply mul_pos_real hx
drag_to hx₀ thm_mul_pos_real
drag_apply abs_of_pos_real thm_mul_pos_real
drag_rw_lhs_at [thm_abs_of_pos_real] [2]
drag_rw_lhs_at [abs_sub_comm_real] [1]
drag_apply lemma_3 thm_mul_pos_real
drag_goal thm_lemma_3
drag_rw_hyp_rhs thm_mul_le_mul_right_of_pos2 [mul_comm_real]
drag_rw_hyp_lhs_at thm_mul_le_mul_right_of_pos2 [mul_assoc_real] [1]
drag_rw_hyp_lhs_at thm_mul_le_mul_right_of_pos2 [mul_comm_real] [1,2]
drag_rw_hyp_lhs_at thm_mul_le_mul_right_of_pos2 [← mul_assoc_real] [1]
drag_rw_hyp_lhs thm_mul_le_mul_right_of_pos2 [mul_assoc_real]
drag_rw_hyp_lhs_at thm_mul_le_mul_right_of_pos2 [mul_comm_real] [2]
drag_rw_hyp_lhs thm_mul_le_mul_right_of_pos2 [← mul_assoc_real]
drag_apply le_trans_real thm_right
drag_to thm_mul_le_mul_right_of_pos2 thm_le_trans_real
drag_goal thm_le_trans_real1
}

TheoremDoc inv_continuous as "inv_continuous" in "Cont"

NewTactic positivity

NewTheorem
  -- order helpers
  le_and_le_of_le_min le_trans_real add_le_add_right_real
  -- unpack absolute values and multiply inequalities by positives
  abs_le_real mul_le_mul_right_of_pos mul_pos_real
  -- rewriting helpers for the reciprocal estimate
  lemma_1
  -- absolute-value / division lemmas
  abs_div_real abs_of_pos_real abs_sub_comm_real lemma_3
  -- algebra rewrites
  sub_eq_add_neg_real add_assoc_real add_comm_real add_zero_real sub_self_real
  eq_mul_one_real neg_eq_mul_neg_one_real mul_add_real
  mul_comm_real mul_assoc_real
  -- specific constants
  lemma_2

DisabledTheorem
  sq_continuous
  sq_sub_sq_factor abs_add_le_two_mul_abs_add_one
  abs_nonneg_real abs_mul_real zero_lt_one_real div_pos_real
  lt_min_real ne_of_gt_real mul_le_mul_of_nonneg_left_real mul_le_mul_of_nonneg_right_real

TheoremTab "Cont"

Conclusion ""

