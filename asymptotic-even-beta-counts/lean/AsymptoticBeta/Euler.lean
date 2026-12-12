module

public import AsymptoticBeta.Basic
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.Analysis.PSeries

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Filter Nat
open scoped Topology

private def term (r : ℕ) (hr : 1 < r) : ℕ →*₀ ℝ where
  toFun n := ((n : ℝ) ^ r)⁻¹
  map_one' := by simp
  map_mul' a b := by simp [mul_pow, mul_comm]
  map_zero' := by simp [show r ≠ 0 by omega]

theorem zeta_eq {r : ℕ} (hr : 1 < r) :
    zeta r = ∑' n : ℕ, ((n:ℝ) ^ r)⁻¹ := by
  rw [(Real.summable_nat_pow_inv.mpr hr).tsum_eq_zero_add]
  simp [zeta, show r ≠ 0 by omega, one_div]

theorem zeta_pos {r : ℕ} (hr : 1 < r) : 0 < zeta r := by
  rw [zeta_eq hr]
  exact (Real.summable_nat_pow_inv.mpr hr).tsum_pos (fun _ ↦ by positivity) 1 (by simp)

theorem kappa_pos : 0 < kappa :=
  div_pos (mul_pos (zeta_pos (by decide)) (zeta_pos (by decide))) (zeta_pos (by decide))

def localZeta (r : ℕ) (p : Primes) : ℝ := (1 - ((p.val : ℝ) ^ r)⁻¹)⁻¹

theorem zeta_finite {r : ℕ} (hr : 1 < r) :
    Tendsto (fun P : Finset Primes ↦ ∏ p ∈ P, localZeta r p) atTop (𝓝 (zeta r)) := by
  rw [zeta_eq hr]
  have hs : Summable fun n ↦ ‖term r hr n‖ := by
    refine (Real.summable_nat_pow_inv.mpr hr).congr fun n ↦ ?_
    exact (Real.norm_of_nonneg (show 0 ≤ ((n:ℝ)^r)⁻¹ by positivity)).symm
  exact EulerProduct.eulerProduct_completely_multiplicative_hasProd hs

def densityFactor (p : Primes) : ℝ := 1 + 1 / ((p.val:ℝ) * (p.val - 1 : ℝ))

theorem densityFactor_eq (p : Primes) :
    densityFactor p = localZeta 2 p * localZeta 3 p / localZeta 6 p := by
  have hp : 1 < (p.val:ℝ) := by exact_mod_cast p.property.one_lt
  have hp' : 0 < (p.val:ℝ) := by linarith
  have h₂ := pow_lt_pow_left₀ hp (by norm_num) (show 2 ≠ 0 by decide)
  have h₃ := pow_lt_pow_left₀ hp (by norm_num) (show 3 ≠ 0 by decide)
  have h₆ := pow_lt_pow_left₀ hp (by norm_num) (show 6 ≠ 0 by decide)
  simp only [one_pow] at h₂ h₃ h₆
  unfold densityFactor localZeta
  rw [← one_div ((p.val:ℝ)^2), ← one_div ((p.val:ℝ)^3), ← one_div ((p.val:ℝ)^6),
    sub_div' (show (p.val:ℝ)^2 ≠ 0 by positivity),
    sub_div' (show (p.val:ℝ)^3 ≠ 0 by positivity),
    sub_div' (show (p.val:ℝ)^6 ≠ 0 by positivity)]
  simp only [one_mul]
  field_simp [sub_ne_zero.mpr hp.ne', sub_ne_zero.mpr h₂.ne', sub_ne_zero.mpr h₃.ne',
    sub_ne_zero.mpr h₆.ne']
  ring

theorem density_limit :
    Tendsto (fun P : Finset Primes ↦ ∏ p ∈ P, densityFactor p) atTop (𝓝 kappa) := by
  have t := ((zeta_finite (r := 2) (by decide)).mul
    (zeta_finite (r := 3) (by decide))).div (zeta_finite (r := 6) (by decide))
      (zeta_pos (by decide)).ne'
  refine t.congr fun P ↦ ?_
  simp only [Pi.div_apply, densityFactor_eq, Finset.prod_div_distrib, Finset.prod_mul_distrib]

end AsymptoticBeta
