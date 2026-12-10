module

public import EvenBeta.Asymptotics
public import EvenBeta.Criterion

@[expose] public section

/-! Apply the weak-rank criterion to the precise target vector of the paper
and remove the adjoined constant before taking the asymptotic bound. -/

namespace EvenBeta

open Filter

noncomputable def betaTarget (s : ℕ) (j : Fin (s / 2 + 1)) : ℝ :=
  if j.val = 0 then 1 else beta (2 * j.val)

@[simp] theorem betaTarget_zero (s : ℕ) : betaTarget s 0 = 1 := by
  simp [betaTarget]

theorem valueSpan_betaTarget (s : ℕ) : valueSpan (betaTarget s) = spanWithOne s := by
  unfold valueSpan spanWithOne
  congr 1
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    by_cases hj : j.val = 0
    · exact Set.mem_insert_iff.mpr (.inl (by simp [betaTarget, hj]))
    · apply Set.mem_insert_of_mem
      exact ⟨j.val, ⟨by omega, Nat.lt_succ_iff.mp j.isLt⟩, by simp [betaTarget, hj]⟩
  · intro hx
    rcases Set.mem_insert_iff.mp hx with rfl | ⟨j, hj, rfl⟩
    · exact ⟨0, betaTarget_zero s⟩
    · refine ⟨⟨j, Nat.lt_succ_iff.mpr hj.2⟩, ?_⟩
      have hn : j ≠ 0 := by have hh := hj.1; omega
      simp [betaTarget, hn]

/-- The requirements on the rows constructed in Sections 3–6. -/
structure ExponentialForms (s : ℕ) (u v : ℝ) where
  indices : Filter ℕ
  nonempty : NeBot indices
  unbounded : indices ≤ atTop
  rowCount : ℕ → ℕ
  rows : ∀ n, Fin (rowCount n) → Fin (s / 2 + 1) → ℤ
  coefficient_bound : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in indices, ∀ i j,
    |(rows n i j : ℝ)| ≤ Real.exp ((u + ε) * n)
  value_bound : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in indices, ∀ i,
    |∑ j, (rows n i j : ℝ) * betaTarget s j| ≤ Real.exp ((v + ε) * n)
  weak_rank : ∀ᶠ n in indices, ∀ z : Fin (s / 2 + 1) → ℚ,
    (∀ i, ∑ j, (rows n i j : ℚ) * z j = 0) → z 0 = 0

theorem evenBetaDimension_of_forms {s : ℕ} {u v : ℝ}
    (hu : 0 < u) (hv : v < 0) (f : ExponentialForms s u v) :
    -v / u ≤ (evenBetaDimension s : ℝ) := by
  let _ : NeBot f.indices := f.nonempty
  have h := weak_rank_dimension (betaTarget s) 0 (betaTarget_zero s) f.rows f.unbounded
    hu hv f.coefficient_bound f.value_bound f.weak_rank
  rw [valueSpan_betaTarget] at h
  apply evenBeta_lower_bound_of_spanWithOne
  rwa [neg_div, ← sub_eq_add_neg]

/-- The published conclusion follows from the existence of the row families
with the rates and weak rank proved in Sections 3–6 of the paper. -/
theorem even_beta_independence_of_linear_forms
    (forms : ∀ᶠ m in atTop, Nonempty (ExponentialForms (34 * m) (logCoeffRate m) (logValueRate m))) :
    ∃ N : ℕ, ∀ s : ℕ, N ≤ s → Even s →
      (21 / 100 : ℝ) * Real.sqrt ((s : ℝ) / Real.log (s : ℝ)) ≤
        (evenBetaDimension s : ℝ) := by
  apply lower_bound_of_rate_bound
  filter_upwards [forms, rates_sign_eventually] with m hm hs
  exact evenBetaDimension_of_forms hs.1 hs.2 hm.some

end EvenBeta
