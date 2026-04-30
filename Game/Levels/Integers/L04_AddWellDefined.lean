import Game.Levels.Integers.L03_IntEqTrans

World "Integers"
Level 4
Title "Integer Addition is Well-Defined"

namespace MyInt

Introduction
"
We define integer addition by `(a —— b) +ᵢ (c —— d) = (a + c) —— (b + d)`.

For this to make sense, we must check that equal integers produce
equal sums. That is: if `(a —— b) ≡ᵢ (a' —— b')` and
`(c —— d) ≡ᵢ (c' —— d')`, then
`(a + c) —— (b + d) ≡ᵢ (a' + c') —— (b' + d')`.
"

/-- Integer addition respects integer equality (is well-defined). -/
Statement int_add_well_defined (a b a' b' c d c' d' : Nat)
    (h1 : (a —— b) ≡ᵢ (a' —— b'))
    (h2 : (c —— d) ≡ᵢ (c' —— d')) :
    ((a + c) —— (b + d)) ≡ᵢ ((a' + c') —— (b' + d')) := by
  apply IntEq_mk
  have h1' := IntEq_elim h1  -- h1' : a + b' = a' + b
  have h2' := IntEq_elim h2  -- h2' : c + d' = c' + d
  -- Goal: (a + c) + (b' + d') = (a' + c') + (b + d)
  -- Adding h1' and h2': (a + b') + (c + d') = (a' + b) + (c' + d)
  -- Rearranging both sides gives the goal.
  have step : (a + b') + (c + d') = (a' + b) + (c' + d) := by rw [h1', h2']
  omega

DisabledTheorem MyInt.int_eq_refl MyInt.int_eq_symm MyInt.int_eq_trans

TheoremDoc MyInt.int_add_well_defined as "int_add_well_defined" in "ℤ"

TheoremTab "ℤ"

Conclusion
"
Integer addition is well-defined! The operation on representatives
respects the equivalence relation.
"

end MyInt
