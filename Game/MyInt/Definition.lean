import GameServer

/-!
# The Integers (following Tao's Analysis I, Section 4.1)

An integer is a formal difference `a —— b` of two natural numbers,
where `(a —— b)` and `(c —— d)` are considered equal when `a + d = c + b`.
-/

namespace MyInt

/-- An integer represented as a formal difference of two natural numbers. -/
structure Int where
  fst : Nat
  snd : Nat
deriving Repr

/-- Notation for formal difference: `a —— b` represents the integer a − b. -/
infixl:100 " —— " => Int.mk

/-- Integer equality: `(a —— b) ≡ᵢ (c —— d)` iff `a + d = c + b`.

This is a `def` (semireducible), which means:
  • The display layer (`exprToTree`, reducible transparency) does NOT unfold it
    → the frontend sees the `IntEq` constant and can render it as blue `=`.
  • The tactic engine (default/semireducible transparency) DOES unfold it
    → `drag_goal`, `drag_rw`, etc. see the underlying `Nat` equality.
-/
def IntEq (x y : Int) : Prop := x.fst + y.snd = y.fst + x.snd

/-- Notation for integer equality. -/
infix:50 " ≡ᵢ " => IntEq

/-- Integer addition: `(a —— b) +ᵢ (c —— d) = (a + c) —— (b + d)`. -/
def IntAdd (x y : Int) : Int := ⟨x.fst + y.fst, x.snd + y.snd⟩

/-- Notation for integer addition. -/
infixl:65 " +ᵢ " => IntAdd

/-- Integer negation: `-(a —— b) = (b —— a)`. -/
def IntNeg (x : Int) : Int := ⟨x.snd, x.fst⟩

/-- Standard notation for integer negation. -/
instance : Neg Int where
  neg := IntNeg

/-- The zero integer. -/
def IntZero : Int := ⟨0, 0⟩

-- ============================================================================
-- Intro / Elim rules for IntEq
-- ============================================================================

/-- Introduce an integer equality from the underlying natural number equality.
    `IntEq_mk h` converts `h : a + d = c + b` into `(a —— b) ≡ᵢ (c —— d)`. -/
theorem IntEq_mk {a b c d : Nat} (h : a + d = c + b) : (a —— b) ≡ᵢ (c —— d) := h

/-- Eliminate an integer equality to the underlying natural number equality.
    `IntEq_elim h` converts `h : (a —— b) ≡ᵢ (c —— d)` into `a + d = c + b`. -/
theorem IntEq_elim {a b c d : Nat} (h : (a —— b) ≡ᵢ (c —— d)) : a + d = c + b := h

/-- The definition of integer equality: `(a —— b) ≡ᵢ (c —— d)` holds iff
    `a + d = c + b`. -/
theorem IntEq_def (a b c d : Nat) : (a —— b) ≡ᵢ (c —— d) ↔ a + d = c + b :=
  ⟨id, id⟩

/-- The definition of integer negation: `(-(a —— b)) ≡ᵢ (c —— d)` holds iff
    `b + d = c + a`. -/
theorem IntNeg_def (a b c d : Nat) : (-(a —— b)) ≡ᵢ (c —— d) ↔ b + d = c + a :=
  Iff.rfl

end MyInt

-- ============================================================================
-- NNG4 holdover theorems (outside MyInt namespace)
-- These match theorems the player proved in the Natural Numbers Game.
-- The theorems themselves are in Lean core; we just document them here.
-- ============================================================================

/-- `eq_refl a` is a proof that `a = a`. -/
theorem Nat.eq_refl' (a : Nat) : a = a := rfl

/-- `eq_refl a` is a proof that `a = a`. -/
TheoremDoc Nat.eq_refl' as "eq_refl" in "ℕ"

/-- `add_comm a b` is a proof that `a + b = b + a`. -/
TheoremDoc Nat.add_comm as "add_comm" in "ℕ"

/-- `add_assoc a b c` is a proof that `(a + b) + c = a + (b + c)`. -/
TheoremDoc Nat.add_assoc as "add_assoc" in "ℕ"

/-- `add_right_cancel h` converts `h : a + c = b + c` into `a = b`. -/
TheoremDoc Nat.add_right_cancel as "add_right_cancel" in "ℕ"

/-- `add_left_cancel h` converts `h : c + a = c + b` into `a = b`. -/
TheoremDoc Nat.add_left_cancel as "add_left_cancel" in "ℕ"

/-- `add_zero a` is a proof that `a + 0 = a`. -/
TheoremDoc Nat.add_zero as "add_zero" in "ℕ"

/-- `zero_add a` is a proof that `0 + a = a`. -/
TheoremDoc Nat.zero_add as "zero_add" in "ℕ"

-- Nat.add_add_add_comm already exists in Lean core
/-- `add_add_add_comm a b c d` is a proof that `(a + b) + (c + d) = (a + c) + (b + d)`. -/
TheoremDoc Nat.add_add_add_comm as "add_add_add_comm" in "ℕ"

/-- Natural number trichotomy: for any `a` and `b`, either `a = b`, or one is
    strictly greater than the other (with an explicit witness). -/
theorem Nat.eq_or_lt_or_gt' (a b : Nat) :
    a = b ∨ (∃ k, a = b + (k + 1)) ∨ (∃ k, b = a + (k + 1)) := by
  rcases Nat.lt_or_ge a b with h | h
  · right; right; exact ⟨b - a - 1, by omega⟩
  · rcases Nat.lt_or_ge b a with h2 | h2
    · right; left; exact ⟨a - b - 1, by omega⟩
    · left; omega

/-- Natural number trichotomy: for any `a` and `b`, either `a = b`, or one is
    strictly greater than the other (with an explicit witness). -/
TheoremDoc Nat.eq_or_lt_or_gt' as "eq_or_lt_or_gt" in "ℕ"

-- ============================================================================
-- Integer-specific theorem docs
-- ============================================================================

/-- `IntEq_mk h` converts a natural-number equality `a + d = c + b`
    into the integer equality `(a —— b) ≡ᵢ (c —— d)`. -/
TheoremDoc MyInt.IntEq_mk as "IntEq_mk" in "ℤ"

/-- `IntEq_elim h` converts an integer equality `(a —— b) ≡ᵢ (c —— d)`
    into the natural-number equality `a + d = c + b`. -/
TheoremDoc MyInt.IntEq_elim as "IntEq_elim" in "ℤ"

/-- `IntEq_def` is the iff characterization of integer equality:
    `(a —— b) ≡ᵢ (c —— d) ↔ a + d = c + b`.
    Drag in the default (forward) direction to unpack the integer equality into
    the underlying natural-number equality, or right-click to reverse the arrow
    and repack it. -/
TheoremDoc MyInt.IntEq_def as "IntEq_def" in "ℤ"

/-- `IntNeg_def` is the iff characterization of integer negation:
    `(-(a —— b)) ≡ᵢ (c —— d) ↔ b + d = c + a`.
    Drag in the default (forward) direction to unpack the negated integer into
    the underlying natural-number equality, or right-click to reverse the arrow
    and repack it. -/
TheoremDoc MyInt.IntNeg_def as "IntNeg_def" in "ℤ"
