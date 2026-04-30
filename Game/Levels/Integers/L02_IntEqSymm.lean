import Game.Levels.Integers.L01_IntEqRefl

World "Integers"
Level 2
Title "Integer Equality is Symmetric"

namespace MyInt

Introduction
"
If `(a —— b) ≡ᵢ (c —— d)`, then `(c —— d) ≡ᵢ (a —— b)`.

Under the hood, this means: if `a + d = c + b`, then `c + b = a + d`.
"

/-- Integer equality is symmetric. -/
Statement int_eq_symm (a b c d : Nat)
    (h : (a —— b) ≡ᵢ (c —— d)) : (c —— d) ≡ᵢ (a —— b) := by
  apply IntEq_mk
  have h' := IntEq_elim h
  rw [h']

TheoremDoc MyInt.int_eq_symm as "int_eq_symm" in "ℤ"

NewTactic symm

DisabledTheorem MyInt.int_eq_refl

TheoremTab "ℤ"

Conclusion
"
Symmetry is straightforward: just flip the underlying natural number equality.
"

end MyInt
