import Game.Levels.Integers.L06_NegWellDefined

World "Integers"
Level 7
Title "The Trichotomy of Integers"

namespace MyInt

Introduction
"
Every integer is exactly one of: zero, positive, or negative.

In terms of formal differences: given any `(a —— b)`, either
`a = b` (the integer is zero), or `a > b` (it's positive),
or `a < b` (it's negative).

This is the boss level! Use `eq_or_lt_or_gt` from your inventory,
which gives you `a = b ∨ (∃ k, a = b + (k + 1)) ∨ (∃ k, b = a + (k + 1))`.
"

NewTheorem Nat.eq_or_lt_or_gt'

/-- Every integer is zero, positive, or negative. -/
Statement int_trichotomy (a b : Nat) :
    ((a —— b) ≡ᵢ (0 —— 0)) ∨
    (∃ k, (a —— b) ≡ᵢ ((k + 1) —— 0)) ∨
    (∃ k, (a —— b) ≡ᵢ (0 —— (k + 1))) := by
  -- Use Nat trichotomy
  rcases Nat.eq_or_lt_or_gt' a b with h | ⟨k, hk⟩ | ⟨k, hk⟩
  · -- Case a = b → integer is zero
    left
    apply IntEq_mk
    omega
  · -- Case a = b + (k + 1) → integer is positive
    right; left
    exact ⟨k, by apply IntEq_mk; omega⟩
  · -- Case b = a + (k + 1) → integer is negative
    right; right
    exact ⟨k, by apply IntEq_mk; omega⟩

DisabledTheorem MyInt.int_eq_refl MyInt.int_eq_symm MyInt.int_eq_trans
  MyInt.int_add_well_defined MyInt.int_add_comm MyInt.int_neg_well_defined

TheoremDoc MyInt.int_trichotomy as "int_trichotomy" in "ℤ"

TheoremTab "ℤ"

Conclusion
"
Every integer falls into exactly one of three categories!
This is a fundamental property that distinguishes the integers
from just being pairs of natural numbers.
"

end MyInt
