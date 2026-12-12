module

public import PoweredBeta.Dilation
public import PoweredBeta.Zeros
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace PoweredBeta

open Finset Filter
open scoped Topology

noncomputable section
variable {q : ℕ}

/-- Coefficients of the full kernel at n = 480d. -/
def poles (hq : 0 < q) (d : ℕ) : Pole (480*d) → Fin (35*q) → ℚ :=
  (expansion_exists (d := d) hq (le_refl 1)).choose

/-- The base coefficients omit the two outer zeros ±1601. -/
def trimmed (hq : 0 < q) : Pole 480 → Fin (35*q) → ℚ :=
  (expansion_exists (d := 1) hq (Nat.zero_le 1)).choose

def seed (hq : 0 < q) := rowConstant (2*q+1) 1 (trimmed hq)

def form (hq : 0 < q) (d : ℕ) : ℝ :=
  (rowConstant (2*q+1) 1 (poles hq d) : ℝ) +
    ∑ j ∈ targets q, (rho (2*q+1) (poles hq d) (2*j) : ℝ) * beta (2*j)

theorem form_series (hq : 0 < q) (d : ℕ) :
    Tendsto (fun M ↦ ∑ l ∈ range M, gridTerm (2*q+1) 1 (poles hq d) l)
      atTop (𝓝 (form hq d)) := by
  exact powered_expansion ((show Even 480 by decide).mul_right d) (numerator_symm d 1 q)
    (expansion_exists (d := d) hq (le_refl 1)).choose_spec

def cost : ℝ := 12507029707866288048422972493354331 /
  790300921079786767495600904601600

theorem margin : -744/25 + cost + 20 * Real.log 2 < -714/10000 := by
  unfold cost
  linarith only [Real.log_two_lt_d9]

/-- Arithmetic and analytic estimates for the same multiplier. -/
structure Estimates (hq : 0 < q) where
  δ : ℕ → ℚ
  nonzero : ∀ᶠ d in atTop, δ d ≠ 0
  constant : ∀ d, 0 < d → ∃ z : ℤ, (z:ℚ) = δ d * rowConstant (2*q+1) 1 (poles hq d)
  coeff : ∀ d, 0 < d → ∀ j ∈ targets q,
    ∃ z : ℤ, (z:ℚ) = δ d * rho (2*q+1) (poles hq d) (2*j)
  decay : Tendsto (fun d ↦ (δ d : ℝ) * form hq d) atTop (𝓝 0)

def primeLaw (hq : 0 < q) : Prop :=
  ∃ P : ℕ, ∀ (p : ℕ) [Fact p.Prime], P ≤ p →
    ∃ u : ℚ, Dilates p (8591*q) (poles hq p) (trimmed hq) u

/-- The power criterion, reduced to the cost estimates, the raw coefficient
dilation law, and the single trimmed seed. The primes 1 mod 4 suffice. -/
theorem of_estimates (hq : 0 < q) (h : Estimates hq) (hprime : primeLaw hq)
    (hs : seed hq ≠ 0) : ∃ j ∈ targets q, Irrational (beta (2*j)) := by
  obtain ⟨P, hP⟩ := hprime
  let f : Forms (targets q) :=
    { constant := fun d ↦ rowConstant (2*q+1) 1 (poles hq d)
      coeff := fun d j ↦ rho (2*q+1) (poles hq d) (2*j)
      scale := h.δ
      scale_ne := h.nonzero
      clear_constant := h.constant
      clear_coeff := h.coeff
      decay := h.decay }
  apply irrational_of_forms f hs (8628*q) (P+961)
  · intro p hp hbound hmod
    obtain ⟨u, hu⟩ := hP p (by omega)
    refine ⟨u, hu.unit, ?_⟩
    have he := hu.row_close (2*q+1) (by omega) (by omega) hmod
    rw [show 8591*q+35*q+(2*q+1-1) = 8628*q by omega] at he
    simpa only [f, seed, BetaCommon.localNorm, Rat.cast_sub, Rat.cast_mul,
      Rat.cast_pow, Rat.cast_natCast] using he
  · intro p hp hbound j _
    obtain ⟨u, hu⟩ := hP p (by omega)
    have he := hu.coeff_small (2*q+1) (2*j)
    rw [show 8591*q+35*q+(2*q+1-1) = 8628*q by omega] at he
    simpa only [f, BetaCommon.localNorm, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast] using he

end
end PoweredBeta
