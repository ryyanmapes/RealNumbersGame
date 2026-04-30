import Game.Sequences.Basic

namespace Chapter5

/--
`Sequence.from a n₁` is the sequence `a` restarted at index `n₁`
(intended for `n₁ ≥ a.n₀`).
-/
abbrev Sequence.from (a : Sequence) (n₁ : ℤ) : Sequence :=
  mk' (max a.n₀ n₁) (fun n ↦ a (n : ℤ))

lemma Sequence.from_eval (a : Sequence) {n₁ n : ℤ} (hn : n ≥ n₁) :
    (a.from n₁) n = a n := by
  simp [hn]; intro h; exact (a.vanish _ h).symm

end Chapter5

/-- Definition 5.1.6 (Eventually ε-steady). -/
abbrev Rat.EventuallySteady (ε : ℚ) (a : Chapter5.Sequence) : Prop :=
  ∃ N ≥ a.n₀, ε.Steady (a.from N)

lemma Rat.eventuallySteady_def (ε : ℚ) (a : Chapter5.Sequence) :
    ε.EventuallySteady a ↔ ∃ N ≥ a.n₀, ε.Steady (a.from N) := by rfl

namespace Chapter5

/-- Definition 5.1.8 (Cauchy sequence). -/
abbrev Sequence.IsCauchy (a : Sequence) : Prop :=
  ∀ ε > (0 : ℚ), ε.EventuallySteady a

lemma Sequence.isCauchy_def (a : Sequence) :
    a.IsCauchy ↔ ∀ ε > (0 : ℚ), ε.EventuallySteady a := by rfl

/-- Cauchy for a sequence built from `ℕ → ℚ`, in familiar `∃ N, ∀ j k ≥ N` form.
Faithful copy of `Sequence.IsCauchy.coe` from `teorth/analysis` Section_5_1. -/
lemma Sequence.IsCauchy.coe (a : ℕ → ℚ) :
    (a : Sequence).IsCauchy ↔ ∀ ε > (0 : ℚ), ∃ N, ∀ j ≥ N, ∀ k ≥ N,
    dist (a j) (a k) ≤ ε := by
  constructor <;> intro h ε hε
  · -- Forward: Cauchy ⇒ ∃ N, ∀ j k ≥ N, |a j - a k| ≤ ε
    choose N hN h' using h ε hε
    simp at hN
    lift N to ℕ using hN
    refine ⟨N, ?_⟩
    intro j hj k hk
    rw [Rat.steady_def] at h'
    have hjZ : (N : ℤ) ≤ (j : ℤ) := by exact_mod_cast hj
    have hkZ : (N : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
    have hjN₀ : ((a : Sequence).from (N : ℤ)).n₀ ≤ (j : ℤ) := by
      show max ((a : Sequence).n₀) (N : ℤ) ≤ (j : ℤ)
      simp; omega
    have hkN₀ : ((a : Sequence).from (N : ℤ)).n₀ ≤ (k : ℤ) := by
      show max ((a : Sequence).n₀) (N : ℤ) ≤ (k : ℤ)
      simp; omega
    have hstep := h' (j : ℤ) hjN₀ (k : ℤ) hkN₀
    unfold Rat.Close at hstep
    rw [Sequence.from_eval _ hjZ, Sequence.from_eval _ hkZ] at hstep
    simpa [dist] using hstep
  · -- Reverse: (∃ N, …) ⇒ Cauchy
    choose N h' using h ε hε
    refine ⟨(N : ℤ), by simp, ?_⟩
    intro n hn m hm
    have hn' : max ((a : Sequence).n₀) (N : ℤ) ≤ n := hn
    have hm' : max ((a : Sequence).n₀) (N : ℤ) ≤ m := hm
    simp at hn' hm'
    have hn₀ : (0 : ℤ) ≤ n := by omega
    have hm₀ : (0 : ℤ) ≤ m := by omega
    have hnN : (N : ℤ) ≤ n := by omega
    have hmN : (N : ℤ) ≤ m := by omega
    lift n to ℕ using hn₀
    lift m to ℕ using hm₀
    have hnN' : N ≤ n := by exact_mod_cast hnN
    have hmN' : N ≤ m := by exact_mod_cast hmN
    unfold Rat.Close
    rw [Sequence.from_eval _ hnN, Sequence.from_eval _ hmN]
    simpa [dist] using h' n hnN' m hmN'

end Chapter5
