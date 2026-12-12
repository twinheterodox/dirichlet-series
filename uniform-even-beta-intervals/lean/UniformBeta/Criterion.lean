module

public import FifteenBeta.PrimeLaw

@[expose] public section

namespace UniformBeta
open FifteenBeta (poles trimmed numerator_symm expansion_exists prime_law)

open PoweredBeta (Pole rowConstant rho beta gridTerm indices mem_indices tendsto_gridTerm Dilates Forms irrational_of_forms)

open Finset Filter
open scoped Topology

noncomputable section
variable {q : ℕ}

/-- The power is q and the derivative order is 2r. -/
def targets (q r : ℕ) : Finset ℕ := Icc (r+1) ((31*q+2*r)/2)

def seed (r : ℕ) (hq : 0 < q) := rowConstant (2*r+1) 1 (trimmed hq)

def form (r : ℕ) (hq : 0 < q) (d : ℕ) : ℝ :=
  (rowConstant (2*r+1) 1 (poles hq d) : ℝ) +
    ∑ j ∈ targets q r, (rho (2*r+1) (poles hq d) (2*j) : ℝ) * beta (2*j)

theorem form_series (r : ℕ) (hq : 0 < q) (d : ℕ) :
    Tendsto (fun M ↦ ∑ l ∈ range M, gridTerm (2*r+1) 1 (poles hq d) l)
      atTop (𝓝 (form r hq d)) := by
  have he : indices (2*r+1) (31*q+(2*r+1)-1) = targets q r := by
    ext j
    rw [mem_indices, targets, mem_Icc]
    omega
  simpa only [he, Nat.cast_one, one_pow, one_mul, form, poles] using
    tendsto_gridTerm (show Odd (2*r+1) from ⟨r,rfl⟩) ((show Even 96 by decide).mul_right d)
      (show Odd 1 by decide) (numerator_symm d 1 q)
      (expansion_exists (d := d) hq (le_refl 1)).choose_spec

/-- Arithmetic and analytic estimates for the same multiplier. -/
structure Estimates (r : ℕ) (hq : 0 < q) where
  δ : ℕ → ℚ
  nonzero : ∀ᶠ d in atTop, δ d ≠ 0
  constant : ∀ d, 0 < d → ∃ z : ℤ, (z:ℚ) = δ d * rowConstant (2*r+1) 1 (poles hq d)
  coeff : ∀ d, 0 < d → ∀ j ∈ targets q r,
    ∃ z : ℤ, (z:ℚ) = δ d * rho (2*r+1) (poles hq d) (2*j)
  decay : Tendsto (fun d ↦ (δ d : ℝ) * form r hq d) atTop (𝓝 0)

/-- The prime dilation applies to the undifferentiated power. -/
theorem of_estimates (r : ℕ) (hq : 0 < q) (h : Estimates r hq)
    (hs : seed r hq ≠ 0) : ∃ j ∈ targets q r, Irrational (beta (2*j)) := by
  obtain ⟨P, hP⟩ := prime_law hq
  let f : Forms (targets q r) :=
    { constant := fun d ↦ rowConstant (2*r+1) 1 (poles hq d)
      coeff := fun d j ↦ rho (2*r+1) (poles hq d) (2*j)
      scale := h.δ
      scale_ne := h.nonzero
      clear_constant := h.constant
      clear_coeff := h.coeff
      decay := h.decay }
  apply irrational_of_forms f hs (1356*q+2*r) (P+193)
  · intro p hp hbound hmod
    obtain ⟨u, hu⟩ := hP p (by omega)
    refine ⟨u, hu.unit, ?_⟩
    have he := hu.row_close (2*r+1) (by omega) (by omega) hmod
    rw [show 1325*q+31*q+(2*r+1-1) = 1356*q+2*r by omega] at he
    simpa only [f, seed, BetaCommon.localNorm, Rat.cast_sub, Rat.cast_mul,
      Rat.cast_pow, Rat.cast_natCast] using he
  · intro p hp hbound j _
    obtain ⟨u, hu⟩ := hP p (by omega)
    have he := hu.coeff_small (2*r+1) (2*j)
    rw [show 1325*q+31*q+(2*r+1-1) = 1356*q+2*r by omega] at he
    simpa only [f, BetaCommon.localNorm, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast] using he

end
end UniformBeta
