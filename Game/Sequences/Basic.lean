import GameServer
import Mathlib
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sequences of Rationals (following Tao's Analysis I, Section 5.1)

Definitions here are adapted from
`teorth/analysis` — <https://github.com/teorth/analysis>,
specifically `Analysis/Section_5_1.lean` and the `Rat.Close` definition
from `Analysis/Section_4_3.lean`. Copied locally so the game does not
depend on that package.
-/

namespace Chapter5

/-- Rational distance predicate. `ε.Close x y` means `|x - y| ≤ ε`. -/
def Rat.Close (ε : ℚ) (x y : ℚ) : Prop := |x - y| ≤ ε

/-- The definition of rational closeness. -/
theorem Rat.Close_def (ε x y : ℚ) : Rat.Close ε x y ↔ |x - y| ≤ ε := Iff.rfl

/-- Rational distance as a value. -/
abbrev dist (x y : ℚ) : ℚ := |x - y|

lemma dist_eq (x y : ℚ) : dist x y = |x - y| := rfl

/--
Definition 5.1.1 (Sequence). A sequence of rationals starts at some integer
index `n₀` and vanishes for `n < n₀`.
-/
@[ext]
structure Sequence where
  n₀ : ℤ
  seq : ℤ → ℚ
  vanish : ∀ n < n₀, seq n = 0

instance Sequence.instCoeFun : CoeFun Sequence (fun _ ↦ ℤ → ℚ) where
  coe := fun a ↦ a.seq

/-- Functions `ℕ → ℚ` as sequences starting from 0. -/
@[coe]
def Sequence.ofNatFun (f : ℕ → ℚ) : Sequence where
  n₀ := 0
  seq n := if n ≥ 0 then f n.toNat else 0
  vanish := by grind

instance : Coe (ℕ → ℚ) Sequence where
  coe := Sequence.ofNatFun

abbrev Sequence.mk' (n₀ : ℤ) (a : { n // n ≥ n₀ } → ℚ) : Sequence where
  n₀ := n₀
  seq n := if h : n ≥ n₀ then a ⟨n, h⟩ else 0
  vanish := by grind

lemma Sequence.eval_mk {n n₀ : ℤ} (a : { n // n ≥ n₀ } → ℚ) (h : n ≥ n₀) :
    (Sequence.mk' n₀ a) n = a ⟨n, h⟩ := by grind

@[simp]
lemma Sequence.eval_coe (n : ℕ) (a : ℕ → ℚ) : (a : Sequence) n = a n := by
  norm_cast

@[simp]
lemma Sequence.eval_coe_at_int (n : ℤ) (a : ℕ → ℚ) :
    (a : Sequence) n = if n ≥ 0 then a n.toNat else 0 := by
  norm_cast

@[simp]
lemma Sequence.n0_coe (a : ℕ → ℚ) : (a : Sequence).n₀ = 0 := by norm_cast

/-- `Rat.Close ε x y` means `|x - y| ≤ ε`. -/
TheoremDoc Chapter5.Rat.Close as "Close" in "Seq"

/-- `Close_def` rewrites `Rat.Close ε x y` as `|x - y| ≤ ε`. -/
TheoremDoc Chapter5.Rat.Close_def as "Close_def" in "Seq"

end Chapter5

/-- Definition 5.1.3 (ε-steady). -/
abbrev Rat.Steady (ε : ℚ) (a : Chapter5.Sequence) : Prop :=
  ∀ n ≥ a.n₀, ∀ m ≥ a.n₀, Chapter5.Rat.Close ε (a n) (a m)

lemma Rat.steady_def (ε : ℚ) (a : Chapter5.Sequence) :
    ε.Steady a ↔ ∀ n ≥ a.n₀, ∀ m ≥ a.n₀, Chapter5.Rat.Close ε (a n) (a m) := by rfl

namespace Chapter5

/-- Definition 5.1.3 specialised to sequences built from `ℕ → ℚ`. -/
lemma Rat.Steady.coe (ε : ℚ) (a : ℕ → ℚ) :
    ε.Steady a ↔ ∀ n m : ℕ, Rat.Close ε (a n) (a m) := by
  constructor
  · intro h n m; specialize h n ?_ m ?_ <;> simp_all
  intro h n hn m hm
  lift n to ℕ using hn
  lift m to ℕ using hm
  simp [h n m]

/-- `Steady.coe` rewrites ε-steadiness of a nat-indexed function pointwise. -/
TheoremDoc Chapter5.Rat.Steady.coe as "Steady.coe" in "Seq"

end Chapter5
