import GameServer
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- ============================================================================
-- Custom helper lemmas for the Continuity world
-- ============================================================================

/-- If `|x - x₀| ≤ x₀/2` then `x₀/2 ≤ x`.

Intuition: the absolute-value bound says `x` can't be more than `x₀/2`
*below* `x₀`, so `x ≥ x₀ - x₀/2 = x₀/2`. -/
lemma half_le_of_abs_sub_le_half (x x₀ : ℝ) (h : |x - x₀| ≤ x₀ / 2) :
    x₀ / 2 ≤ x := by
  have hneg := neg_le_of_abs_le h   -- -(x₀/2) ≤ x - x₀
  linarith

/-- If `0 ≤ x₀` and `x₀/2 ≤ x`, then `x₀ * x₀ / 2 ≤ x * x₀`.

Multiply both sides of `x₀/2 ≤ x` by the nonneg value `x₀`. -/
lemma sq_half_le_mul_of_half_le (x x₀ : ℝ) (hx₀ : 0 ≤ x₀) (h : x₀ / 2 ≤ x) :
    x₀ * x₀ / 2 ≤ x * x₀ := by
  have := mul_le_mul_of_nonneg_right h hx₀
  linarith

/-- Reciprocal difference identity: `1/x - 1/y = (y - x) / (x * y)`. -/
lemma one_div_sub_one_div_eq_core (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    1 / x - 1 / y = (y - x) / (x * y) := by
  field_simp

/-- Reciprocal difference identity, packaged for combining mode with positivity hypotheses. -/
lemma lemma_1 (a b : ℝ) :
    a > 0 → b > 0 → 1 / a - 1 / b = (b - a) / (a * b) := by
  intro ha hb
  exact one_div_sub_one_div_eq_core a b (ne_of_gt ha) (ne_of_gt hb)

/-- Factorization of a difference of squares. -/
lemma sq_sub_sq_factor (x y : ℝ) : x ^ 2 - y ^ 2 = (x - y) * (x + y) := by
  ring

/-- Rewrite subtraction as addition of the unary negative. -/
lemma sub_eq_add_neg_real (a b : ℝ) : a - b = a + (-b) := by
  exact sub_eq_add_neg a b

/-- Real-number specialization of `add_assoc`. -/
lemma add_assoc_real (a b c : ℝ) : (a + b) + c = a + (b + c) := by
  exact add_assoc a b c

/-- Real-number specialization of `add_comm`. -/
lemma add_comm_real (a b : ℝ) : a + b = b + a := by
  exact add_comm a b

/-- Real-number specialization of `add_zero`. -/
lemma add_zero_real (a : ℝ) : a + 0 = a := by
  exact add_zero a

/-- Rewrite `a` as `a * 1`. -/
lemma eq_mul_one_real (a : ℝ) : a = a * 1 := by
  simpa using (mul_one a).symm

/-- Rewrite `-a` as `a * (-1)`. -/
lemma neg_eq_mul_neg_one_real (a : ℝ) : -a = a * (-1) := by ring

/-- Left distributivity: `a * (b + c) = a * b + a * c`. -/
lemma mul_add_real (a b c : ℝ) : a * (b + c) = a * b + a * c := by
  exact mul_add a b c

/-- Specific constant: `1 - 1/2 = 1/2`. -/
lemma lemma_2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num

/-- Real-number specialization of `sub_self`. -/
lemma sub_self_real (a : ℝ) : a - a = 0 := by
  exact sub_self a

/-- Real-number specialization of `mul_comm`. -/
lemma mul_comm_real (a b : ℝ) : a * b = b * a := by
  exact mul_comm a b

/-- Real-number specialization of `mul_assoc`. -/
lemma mul_assoc_real (a b c : ℝ) : (a * b) * c = a * (b * c) := by
  exact mul_assoc a b c

/-- If `|x - x₀| ≤ 1`, then `|x + x₀| ≤ 2 * |x₀| + 1`. -/
lemma abs_add_le_two_mul_abs_add_one (x x₀ : ℝ) (h : |x - x₀| ≤ 1) :
    |x + x₀| ≤ 2 * |x₀| + 1 := by
  calc
    |x + x₀| = |(x - x₀) + (2 * x₀)| := by ring_nf
    _ ≤ |x - x₀| + |2 * x₀| := abs_add_le _ _
    _ ≤ 1 + |2 * x₀| := add_le_add h le_rfl
    _ = 2 * |x₀| + 1 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      ring

/-- If `a ≤ min b c`, then both `a ≤ b` and `a ≤ c`. -/
lemma le_and_le_of_le_min (a b c : ℝ) (h : a ≤ min b c) : a ≤ b ∧ a ≤ c := by
  exact le_min_iff.mp h

/-- Multiply an inequality on the right by a positive real. -/
lemma mul_le_mul_right_of_pos (a b c : ℝ) (hc : 0 < c) (h : a ≤ b) :
    a * c ≤ b * c := by
  exact mul_le_mul_of_nonneg_right h hc.le


-- ============================================================================
-- Real-specific wrappers for user-facing Continuity theorems
-- ============================================================================

/-- Real-number specialization of `half_pos`. -/
lemma half_pos_real (a : ℝ) (h : 0 < a) : 0 < a / 2 := by
  exact half_pos h

/-- Real-number specialization of `mul_pos`. -/
lemma mul_pos_real (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  exact mul_pos ha hb

/-- Real-number specialization of `lt_min`. -/
lemma lt_min_real (a b c : ℝ) (hab : a < b) (hac : a < c) : a < min b c := by
  exact lt_min hab hac

/-- Real-number specialization of `zero_lt_one`. -/
lemma zero_lt_one_real : (0 : ℝ) < 1 := by
  exact zero_lt_one

/-- Real-number specialization of `div_pos`. -/
lemma div_pos_real (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  exact div_pos ha hb

/-- Real-number specialization of `abs_le`. -/
lemma abs_le_real (a b : ℝ) : |a| ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  exact abs_le

/-- Real-number specialization of `min_le_left`. -/
lemma min_le_left_real (a b : ℝ) : min a b ≤ a := by
  exact min_le_left a b

/-- Real-number specialization of `min_le_right`. -/
lemma min_le_right_real (a b : ℝ) : min a b ≤ b := by
  exact min_le_right a b

/-- Real-number specialization of `le_trans`. -/
lemma le_trans_real (a b c : ℝ) (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c := by
  exact le_trans h₁ h₂

/-- Real-number specialization of `add_le_add_right`. -/
lemma add_le_add_right_real (a b c : ℝ) (h : a ≤ b) : a + c ≤ b + c := by
  simpa [add_comm] using add_le_add_right h c

/-- Real-number specialization of `ne_of_gt`. -/
lemma ne_of_gt_real (a : ℝ) (h : 0 < a) : a ≠ 0 := by
  exact ne_of_gt h

/-- Real-number specialization of `mul_le_mul_of_nonneg_left`. -/
lemma mul_le_mul_of_nonneg_left_real (a b c : ℝ) (h : a ≤ b) (hc : 0 ≤ c) :
    c * a ≤ c * b := by
  exact mul_le_mul_of_nonneg_left h hc

/-- Real-number specialization of `mul_le_mul_of_nonneg_right`. -/
lemma mul_le_mul_of_nonneg_right_real (a b c : ℝ) (h : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by
  exact mul_le_mul_of_nonneg_right h hc

/-- Real-number specialization of `abs_nonneg`. -/
lemma abs_nonneg_real (a : ℝ) : 0 ≤ |a| := by
  exact abs_nonneg a

/-- Real-number specialization of `abs_add_le`. -/
lemma abs_add_le_real (a b : ℝ) : |a + b| ≤ |a| + |b| := by
  exact abs_add_le a b

/-- Real-number specialization of `abs_mul`. -/
lemma abs_mul_real (a b : ℝ) : |a * b| = |a| * |b| := by
  exact abs_mul a b

/-- Real-number specialization of `abs_div`. -/
lemma abs_div_real (a b : ℝ) : |a / b| = |a| / |b| := by
  exact abs_div a b

/-- Real-number specialization of `abs_of_pos`. -/
lemma abs_of_pos_real (a : ℝ) (h : 0 < a) : |a| = a := by
  exact abs_of_pos h

/-- Real-number specialization of `abs_of_nonneg`. -/
lemma abs_of_nonneg_real (a : ℝ) (h : 0 ≤ a) : |a| = a := by
  exact abs_of_nonneg h

/-- Real-number specialization of `abs_sub_comm`. -/
lemma abs_sub_comm_real (a b : ℝ) : |a - b| = |b - a| := by
  exact abs_sub_comm a b

/-- Real-number specialization of `div_le_iff₀`. -/
lemma lemma_3 (a b c : ℝ) (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := by
  exact div_le_iff₀ hc

-- ============================================================================
-- TheoremDoc entries — one per theorem in NewTheorem
-- ============================================================================

-- Custom helpers

/-- `half_le_of_abs_sub_le_half x x₀ h` converts `h : |x - x₀| ≤ x₀/2` into `x₀/2 ≤ x`. -/
TheoremDoc half_le_of_abs_sub_le_half as "half_le_of_abs_sub_le_half" in "ℝ"

/-- `sq_half_le_mul_of_half_le x x₀ hx₀ h` converts `hx₀ : 0 ≤ x₀` and `h : x₀/2 ≤ x`
    into `x₀ * x₀ / 2 ≤ x * x₀`. -/
TheoremDoc sq_half_le_mul_of_half_le as "sq_half_le_mul_of_half_le" in "ℝ"

/-- `lemma_1 a b ha hb` proves `1/a - 1/b = (b - a) / (a * b)` from `ha : a > 0` and `hb : b > 0`. -/
TheoremDoc lemma_1 as "lemma_1" in "ℝ"

/-- `sq_sub_sq_factor x y` proves `x^2 - y^2 = (x - y) * (x + y)`. -/
TheoremDoc sq_sub_sq_factor as "sq_sub_sq_factor" in "ℝ"

/-- `sub_eq_add_neg a b` rewrites `a - b` as `a + (-b)`. -/
TheoremDoc sub_eq_add_neg_real as "sub_eq_add_neg" in "ℝ"

/-- `add_assoc a b c` rewrites `(a + b) + c` as `a + (b + c)`. -/
TheoremDoc add_assoc_real as "add_assoc" in "ℝ"

/-- `add_comm a b` rewrites `a + b` as `b + a`. -/
TheoremDoc add_comm_real as "add_comm" in "ℝ"

/-- `add_zero a` rewrites `a + 0` as `a`. -/
TheoremDoc add_zero_real as "add_zero" in "ℝ"

/-- `eq_mul_one a` rewrites `a` as `a * 1`. -/
TheoremDoc eq_mul_one_real as "eq_mul_one" in "ℝ"

/-- `neg_eq_mul_neg_one a` rewrites `-a` as `a * (-1)`. -/
TheoremDoc neg_eq_mul_neg_one_real as "neg_eq_mul_neg_one" in "ℝ"

/-- `mul_add a b c` rewrites `a * (b + c)` as `a * b + a * c`. -/
TheoremDoc mul_add_real as "mul_add" in "ℝ"

/-- `lemma_2` proves `1 - 1/2 = 1/2`. -/
TheoremDoc lemma_2 as "lemma_2" in "ℝ"

/-- `sub_self a` proves `a - a = 0`. -/
TheoremDoc sub_self_real as "sub_self" in "ℝ"

/-- `mul_comm a b` rewrites `a * b` as `b * a`. -/
TheoremDoc mul_comm_real as "mul_comm" in "ℝ"

/-- `mul_assoc a b c` rewrites `(a * b) * c` as `a * (b * c)`. -/
TheoremDoc mul_assoc_real as "mul_assoc" in "ℝ"

/-- `abs_add_le_two_mul_abs_add_one x x₀ h` converts `h : |x - x₀| ≤ 1`
    into `|x + x₀| ≤ 2 * |x₀| + 1`. -/
TheoremDoc abs_add_le_two_mul_abs_add_one as "abs_add_le_two_mul_abs_add_one" in "ℝ"

-- Mathlib: positivity / ordering

/-- `half_pos h` converts `h : 0 < a` into `0 < a / 2`. -/
TheoremDoc half_pos_real as "half_pos" in "ℝ"

/-- `mul_pos ha hb` converts `ha : 0 < a` and `hb : 0 < b` into `0 < a * b`. -/
TheoremDoc mul_pos_real as "mul_pos" in "ℝ"

/-- `lt_min hab hac` converts `hab : a < b` and `hac : a < c` into `a < min b c`. -/
TheoremDoc lt_min_real as "lt_min" in "ℝ"

/-- `zero_lt_one` is the inequality `0 < 1`. -/
TheoremDoc zero_lt_one_real as "zero_lt_one" in "ℝ"

/-- `div_pos ha hb` converts `ha : 0 < a` and `hb : 0 < b` into `0 < a / b`. -/
TheoremDoc div_pos_real as "div_pos" in "ℝ"

/-- `le_and_le_of_le_min h` converts `h : a ≤ min b c` into `a ≤ b ∧ a ≤ c`. -/
TheoremDoc le_and_le_of_le_min as "le_and_le_of_le_min" in "ℝ"

/-- `abs_le` rewrites `|a| ≤ b` as `-b ≤ a ∧ a ≤ b`. -/
TheoremDoc abs_le_real as "abs_le" in "ℝ"

/-- `min_le_left a b` proves `min a b ≤ a`. -/
TheoremDoc min_le_left_real as "min_le_left" in "ℝ"

/-- `min_le_right a b` proves `min a b ≤ b`. -/
TheoremDoc min_le_right_real as "min_le_right" in "ℝ"

/-- `le_trans h₁ h₂` converts `h₁ : a ≤ b` and `h₂ : b ≤ c` into `a ≤ c`. -/
TheoremDoc le_trans_real as "le_trans" in "ℝ"

/-- `add_le_add_right h c` converts `h : a ≤ b` into `a + c ≤ b + c`. -/
TheoremDoc add_le_add_right_real as "add_le_add_right" in "ℝ"

/-- `ne_of_gt h` converts `h : 0 < a` into `a ≠ 0`. -/
TheoremDoc ne_of_gt_real as "ne_of_gt" in "ℝ"

/-- `mul_le_mul_of_nonneg_left h hc` converts `h : a ≤ b` and `hc : 0 ≤ c`
    into `c * a ≤ c * b`. -/
TheoremDoc mul_le_mul_of_nonneg_left_real as "mul_le_mul_of_nonneg_left" in "ℝ"

/-- `mul_le_mul_of_nonneg_right h hc` converts `h : a ≤ b` and `hc : 0 ≤ c`
    into `a * c ≤ b * c`. -/
TheoremDoc mul_le_mul_of_nonneg_right_real as "mul_le_mul_of_nonneg_right" in "ℝ"

/-- `mul_le_mul_right_of_pos hc h` converts `hc : 0 < c` and `h : a ≤ b`
    into `a * c ≤ b * c`. -/
TheoremDoc mul_le_mul_right_of_pos as "mul_le_mul_right_of_pos" in "ℝ"


-- Mathlib: absolute value / division

/-- `abs_nonneg a` proves `0 ≤ |a|`. -/
TheoremDoc abs_nonneg_real as "abs_nonneg" in "ℝ"

/-- `abs_add_le a b` proves `|a + b| ≤ |a| + |b|`. -/
TheoremDoc abs_add_le_real as "abs_add_le" in "ℝ"

/-- `abs_mul a b` proves `|a * b| = |a| * |b|`. -/
TheoremDoc abs_mul_real as "abs_mul" in "ℝ"

/-- `abs_div a b` proves `|a / b| = |a| / |b|`. -/
TheoremDoc abs_div_real as "abs_div" in "ℝ"

/-- `abs_of_pos h` converts `h : 0 < a` into `|a| = a`. -/
TheoremDoc abs_of_pos_real as "abs_of_pos" in "ℝ"

/-- `abs_of_nonneg h` converts `h : 0 ≤ a` into `|a| = a`. -/
TheoremDoc abs_of_nonneg_real as "abs_of_nonneg" in "ℝ"

/-- `abs_sub_comm a b` proves `|a - b| = |b - a|`. -/
TheoremDoc abs_sub_comm_real as "abs_sub_comm" in "ℝ"

/-- `lemma_3 a b c hc` rewrites `a / c ≤ b` as `a ≤ b * c` (requires `0 < c`). -/
TheoremDoc lemma_3 as "lemma_3" in "ℝ"
