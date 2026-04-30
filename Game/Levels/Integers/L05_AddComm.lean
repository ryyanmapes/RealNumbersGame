import Game.Levels.Integers.L04_AddWellDefined

World "Integers"
Level 5
Title "Integer Addition is Commutative"

namespace MyInt

Introduction
"
Prove that integer addition is commutative:
`(a + c) —— (b + d) ≡ᵢ (c + a) —— (d + b)`.

This reduces to showing `(a + c) + (d + b) = (c + a) + (b + d)`,
which follows from commutativity of natural number addition.
"

/-- Integer addition is commutative. -/
Statement int_add_comm (a b c d : Nat) :
    ((a + c) —— (b + d)) ≡ᵢ ((c + a) —— (d + b)) := by
  apply IntEq_mk
  -- Goal: (a + c) + (d + b) = (c + a) + (b + d)
  rw [Nat.add_comm a c, Nat.add_comm b d]

DisabledTheorem MyInt.int_eq_refl MyInt.int_eq_symm MyInt.int_eq_trans MyInt.int_add_well_defined

TheoremDoc MyInt.int_add_comm as "int_add_comm" in "ℤ"

TheoremTab "ℤ"

Conclusion
"
Integer addition inherits commutativity directly from the natural numbers.
"

end MyInt
