import Game.Metadata

World "Integers"
Level 1
Title "Integer Equality is Reflexive"

namespace MyInt

Introduction
"
We define the integers as formal differences `a —— b` of natural numbers.
Two integers are equal, written `≡ᵢ`, when `a + d = c + b`.

Prove that every integer is equal to itself.
"

/-- Integer equality is reflexive: every integer equals itself. -/
Statement int_eq_refl (a b : Nat) : (a —— b) ≡ᵢ (a —— b) := by
  apply IntEq_mk
  rfl

TheoremDoc MyInt.int_eq_refl as "int_eq_refl" in "ℤ"

NewTheorem MyInt.IntEq_def Nat.add_comm Nat.add_assoc Nat.add_zero Nat.zero_add

TheoremTab "ℤ"

Conclusion
"
The integer `(a —— b)` equals itself because `a + b = a + b`.
"

end MyInt
