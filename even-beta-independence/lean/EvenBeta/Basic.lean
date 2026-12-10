module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

namespace EvenBeta

noncomputable def beta (s : ℕ) : ℝ :=
  ∑' m : ℕ, (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) ^ s

noncomputable def evenBetaSpan (s : ℕ) : Submodule ℚ ℝ :=
  Submodule.span ℚ ((fun j : ℕ ↦ beta (2 * j)) '' Set.Icc 1 (s / 2))

noncomputable def evenBetaDimension (s : ℕ) : ℕ :=
  Module.finrank ℚ (evenBetaSpan s)

theorem beta_summable {s : ℕ} (hs : 2 ≤ s) :
    Summable (fun m : ℕ ↦ (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) ^ s) := by
  have h : Summable (fun m : ℕ ↦ 1 / (((m + 1 : ℕ) : ℝ) ^ s)) :=
    (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.mpr (by omega : 1 < s))
  apply h.of_norm_bounded
  intro m
  have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hden : (((m + 1 : ℕ) : ℝ) ^ s) ≤ (2 * (m : ℝ) + 1) ^ s := by
    gcongr
    push_cast
    have hm' : (0 : ℝ) ≤ m := by positivity
    linarith
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
  exact one_div_le_one_div_of_le (by positivity) hden

instance finite_evenBetaSpan (s : ℕ) : Module.Finite ℚ (evenBetaSpan s) :=
  Module.Finite.span_of_finite ℚ ((Set.finite_Icc 1 (s / 2)).image _)

theorem evenBetaSpan_mono : Monotone evenBetaSpan := by
  intro a b hab
  apply Submodule.span_mono
  intro x hx
  obtain ⟨j, hj, rfl⟩ := hx
  refine ⟨j, ⟨hj.1, hj.2.trans (Nat.div_le_div_right hab)⟩, rfl⟩

/-- Increasing the cutoff preserves every generator of the span. -/
theorem evenBetaDimension_mono : Monotone evenBetaDimension :=
  fun _ _ hab ↦ Submodule.finrank_mono (evenBetaSpan_mono hab)

/-- The span of the target vector in the linear-independence criterion. -/
noncomputable def spanWithOne (s : ℕ) : Submodule ℚ ℝ :=
  Submodule.span ℚ (insert 1 ((fun j : ℕ ↦ beta (2 * j)) '' Set.Icc 1 (s / 2)))

/-- Adjoining the constant target coordinate costs at most one dimension. -/
theorem finrank_spanWithOne_le (s : ℕ) :
    Module.finrank ℚ (spanWithOne s) ≤ evenBetaDimension s + 1 := by
  rw [spanWithOne, Submodule.span_insert, evenBetaDimension]
  change Module.finrank ℚ ↥((ℚ ∙ (1 : ℝ)) ⊔ evenBetaSpan s) ≤ _
  have h := Submodule.finrank_sup_add_finrank_inf_eq (ℚ ∙ (1 : ℝ)) (evenBetaSpan s)
  rw [finrank_span_singleton one_ne_zero] at h
  omega

theorem evenBeta_lower_bound_of_spanWithOne {s : ℕ} {c : ℝ}
    (h : 1 + c ≤ (Module.finrank ℚ (spanWithOne s) : ℝ)) :
    c ≤ (evenBetaDimension s : ℝ) := by
  have h' : (Module.finrank ℚ (spanWithOne s) : ℝ) ≤ (evenBetaDimension s : ℝ) + 1 := by
    exact_mod_cast finrank_spanWithOne_le s
  linarith

end EvenBeta
