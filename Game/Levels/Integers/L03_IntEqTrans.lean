import Game.Levels.Integers.L02_IntEqSymm

World "Integers"
Level 3
Title "Integer Equality is Transitive"

namespace MyInt

Introduction
"
If `(a —— b) ≡ᵢ (c —— d)` and `(c —— d) ≡ᵢ (e —— f)`,
then `(a —— b) ≡ᵢ (e —— f)`.

This is the trickiest equivalence-relation property. The key idea:
add the two underlying equations, rearrange, then cancel.
"

/-- Integer equality is transitive. -/
Statement int_eq_trans (a b c d e f : Nat)
    (h1 : (a —— b) ≡ᵢ (c —— d))
    (h2 : (c —— d) ≡ᵢ (e —— f)) :
    (a —— b) ≡ᵢ (e —— f) := by
  apply IntEq_mk
  have h1' := IntEq_elim h1  -- h1' : a + d = c + b
  have h2' := IntEq_elim h2  -- h2' : c + f = e + d
  -- Goal: a + f = e + b
  -- Key insight: adding h1' and h2' gives
  --   (a + d) + (c + f) = (c + b) + (e + d)
  -- Rearranging both sides:
  --   (a + f) + (c + d) = (e + b) + (c + d)
  -- Then cancel (c + d).
  apply Nat.add_right_cancel (m := c + d)
  -- Goal: (a + f) + (c + d) = (e + b) + (c + d)
  -- Both sides can be rearranged to match h1' and h2'
  have step : (a + d) + (c + f) = (c + b) + (e + d) := by rw [h1', h2']
  omega

NewTheorem Nat.add_right_cancel Nat.add_left_cancel Nat.add_add_add_comm Nat.eq_refl'

DisabledTheorem MyInt.int_eq_refl MyInt.int_eq_symm Nat.add_zero Nat.zero_add

TheoremDoc MyInt.int_eq_trans as "int_eq_trans" in "ℤ"

TheoremTab "ℤ"

Conclusion
"
By adding the two underlying equations and cancelling,
we showed that integer equality is transitive. Together with
reflexivity and symmetry, this makes `≡ᵢ` an equivalence relation!
"

end MyInt
