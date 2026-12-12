module

public import GrowingPeriod.Finish
public import Mathlib.NumberTheory.ZetaValues

@[expose] public section
noncomputable section
namespace GrowingPeriod
open AsymptoticBeta hiding gain
open PeriodicDirichlet Real Filter Finset
open scoped Topology

theorem correction_bound (P : Primes) : correction P false ≤ kappa / zeta 2 := by
  have hd : Tendsto (fun T : Primes ↦ correction T false) atTop (𝓝 (kappa / zeta 2)) := by
    have h := density_limit.div (zeta_finite (r := 2) (by decide))
      (zeta_pos (r := 2) (by decide)).ne'
    apply h.congr
    intro T
    simp only [Pi.div_apply,correction,Bool.false_eq_true,ite_false,gain,drag,localZeta,prod_inv_distrib,div_inv_eq_mul]
  exact ge_of_tendsto hd (by filter_upwards [eventually_ge_atTop P] with T ht using correction_mono ht false)

theorem universal_factor (D : ℕ) [NeZero D] :
    π^2/6/(D:ℝ) ≤ K D / R D := by
  have hz : zeta 2 = π^2/6 := by
    rw [zeta_eq (by decide)]
    simpa only [one_div] using hasSum_zeta_two.tsum_eq
  have h := correction_bound (primesOf D)
  have hd : 0 < (D:ℝ) := by exact_mod_cast NeZero.pos D
  have hp := gain_pos (primesOf D)
  have hv := drag_pos (primesOf D)
  rw [← hz,← gain_K,div_div,← cost_general,limitGain,costFactor]
  have he : 0 < zeta 2 := zeta_pos (by decide)
  simp only [correction,localPrimes,factorD,Bool.false_eq_true,ite_false] at h ⊢
  field_simp at h ⊢
  linarith

theorem universal_count (η ε : ℝ) (hη : 0 < η) (hη₁ : η < 1)
    (hε : 0 < ε) (hε₁ : ε < 1) :
    ∃ N : ℕ, ∀ s : ℕ, N ≤ s → ∀ (D : ℕ) [NeZero D], (D:ℝ) ≤ (s:ℝ)^(1-η) →
      ∀ δ ≤ 1, ∀ f : ZMod D → ℚ, f ≠ 0 →
        (1-ε)*π*sqrt (2/3) * sqrt ((s:ℝ)*log (log s)/(D*log ((s:ℝ)*D))) ≤
          (count f δ s:ℝ) := by
  obtain ⟨N,hN⟩ := irrational_count η ε hη hη₁ hε hε₁
  refine ⟨N,fun s hs D _ hd δ hδ f hf ↦ ?_⟩
  have h := (hN s hs D hd δ hδ f hf).1
  have hp := sub_pos.mpr hε₁
  have hu := sqrt_le_sqrt (universal_factor D)
  have hv : 0 ≤ scaleD s D := sqrt_nonneg _
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (1-ε)*2)) hv).trans h)
  have he : 2 * sqrt (π^2/6) = π * sqrt (2/3) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    ring
  rw [mul_comm (D:ℝ) (log _),← div_div,sqrt_div' _ (Nat.cast_nonneg D),
    sqrt_div' (π^2/6) (Nat.cast_nonneg D),scaleD,mul_assoc (1-ε) π,← he]
  exact le_of_eq (by ring)

end GrowingPeriod
