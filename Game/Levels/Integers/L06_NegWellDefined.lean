import Game.Levels.Integers.L05_AddComm

World "Integers"
Level 6
Title "Equal Integers Have Equal Negations"

namespace MyInt

Introduction
"
We define the negation of an integer by `-(a —— b) = (b —— a)`.

For this to make sense, we must check that equal integers have
equal negations. That is: if `(a —— b) ≡ᵢ (a' —— b')`,
then `(-(a —— b)) ≡ᵢ (-(a' —— b'))`.
"

/-- Integer negation respects integer equality (is well-defined). -/
Statement int_neg_well_defined (a b a' b' : Nat)
    (h : (a —— b) ≡ᵢ (a' —— b')) :
    (-(a —— b)) ≡ᵢ (-(a' —— b')) := by
  apply IntEq_mk
  have h' := IntEq_elim h  -- h' : a + b' = a' + b
  -- Goal: b + a' = b' + a
  rw [Nat.add_comm b a', Nat.add_comm b' a]
  rw [h']

DisabledTheorem MyInt.int_eq_refl MyInt.int_eq_symm MyInt.int_eq_trans
  MyInt.int_add_well_defined MyInt.int_add_comm

TheoremDoc MyInt.int_neg_well_defined as "int_neg_well_defined" in "ℤ"

NewTheorem MyInt.IntNeg_def

TheoremTab "ℤ"

Conclusion
"
Integer negation is well-defined! Taking the negative of a formal
difference respects the equivalence relation.
"

end MyInt
