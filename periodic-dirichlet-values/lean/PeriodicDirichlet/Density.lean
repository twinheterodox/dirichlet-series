module

public import PeriodicDirichlet.SupportGrid
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

@[expose] public section
noncomputable section
namespace PeriodicDirichlet
open AsymptoticBeta Finset

/-- The paper's density for the denominator class with gcd d. -/
def classDensity (D d : ℕ) : ℝ :=
  ∑ e ∈ (D/d).divisors, (ArithmeticFunction.moebius e : ℝ) * K (d*e)

namespace Support

def rho (p : ℕ) : ℝ := 1 + 1 / ((p:ℝ)*(p-1:ℝ))
def factor (p : ℕ) : ℝ := rho p * (1 - (p:ℝ)⁻¹)

theorem gain_eq (n : ℕ) : gain (primesOf n) = ∏ p ∈ n.primeFactors, rho p :=
  prod_primesOf n rho

theorem totient_eq (n : ℕ) :
    (n.totient:ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p:ℝ)⁻¹) := by
  have h := congrArg (fun q : ℚ ↦ (q : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  push_cast at h
  exact h

theorem K_eq (n : ℕ) [NeZero n] : K n = kappa / (n * ∏ p ∈ n.primeFactors, factor p) := by
  rw [← gain_K,limitGain,gain_eq,totient_eq]
  unfold factor
  rw [prod_mul_distrib,← div_div]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

def ratio (d : ℕ) : ArithmeticFunction ℝ where
  toFun n := 1 / (n * ∏ p ∈ n.primeFactors \ d.primeFactors, factor p)
  map_zero' := by simp

theorem ratio_apply (d n : ℕ) :
    ratio d n = 1 / (n * ∏ p ∈ n.primeFactors \ d.primeFactors, factor p) := rfl

theorem ratio_mul (d : ℕ) : (ratio d).IsMultiplicative := by
  constructor
  · simp [ratio_apply]
  intro m n hc
  have hu : (m*n).primeFactors \ d.primeFactors =
      (m.primeFactors \ d.primeFactors) ∪ (n.primeFactors \ d.primeFactors) := by
    rw [hc.primeFactors_mul]
    ext p
    simp only [mem_sdiff,mem_union]
    tauto
  have hd := hc.disjoint_primeFactors.mono
    (sdiff_subset (s := m.primeFactors) (t := d.primeFactors))
    (sdiff_subset (s := n.primeFactors) (t := d.primeFactors))
  rw [ratio_apply,ratio_apply,ratio_apply,hu,prod_union hd,Nat.cast_mul]
  simp only [one_div,mul_inv_rev]
  ring

theorem split_prod {d n : ℕ} (hd : d ≠ 0) (hn : n ≠ 0) (F : ℕ → ℝ) :
    ∏ p ∈ (d*n).primeFactors, F p = (∏ p ∈ d.primeFactors, F p) *
      ∏ p ∈ n.primeFactors \ d.primeFactors, F p := by
  rw [Nat.primeFactors_mul hd hn]
  have he : d.primeFactors ∪ n.primeFactors =
      d.primeFactors ∪ (n.primeFactors \ d.primeFactors) := by
    ext p
    simp only [mem_union,mem_sdiff]
    tauto
  rw [he,prod_union disjoint_sdiff_self_right]

theorem K_mul (d n : ℕ) [NeZero d] [NeZero n] : K (d*n) = K d * ratio d n := by
  rw [K_eq,K_eq,ratio_apply,split_prod (NeZero.ne d) (NeZero.ne n),Nat.cast_mul]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem prime_factor (d : ℕ) {p : ℕ} (hp : Nat.Prime p) :
    1 - ratio d p = (1 - (p:ℝ)⁻¹) / (if p ∉ d.primeFactors then rho p else 1) := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  rw [ratio_apply,hp.primeFactors]
  by_cases h : p ∈ d.primeFactors
  · have he : ({p} : Finset ℕ) \ d.primeFactors = ∅ := by simp [h]
    simp [he,h]
  have he : ({p} : Finset ℕ) \ d.primeFactors = {p} := by ext; simp; grind
  rw [he,prod_singleton,ite_eq_left h,factor]
  have hh : 0 < 1 - (p:ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp1)
  have hh' : 0 < rho p := by unfold rho; positivity
  field_simp
  unfold rho
  field_simp
  ring

theorem density_prod (d r : ℕ) [NeZero d] [NeZero r] :
    classDensity (d*r) d = K d * (sieve (primesOf r) /
      ∏ p ∈ r.primeFactors \ d.primeFactors, rho p) := by
  rw [classDensity,Nat.mul_div_cancel_left _ (NeZero.pos d)]
  have h0 := ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub
    (ratio d) (ratio_mul d) (NeZero.ne r)
  have h1 : ∏ p ∈ r.primeFactors, (1 - ratio d p) =
      sieve (primesOf r) / ∏ p ∈ r.primeFactors \ d.primeFactors, rho p := by
    simp only [sieve,prod_primesOf r (fun p ↦ 1 - (p:ℝ)⁻¹)]
    have he : r.primeFactors \ d.primeFactors = r.primeFactors.filter (· ∉ d.primeFactors) := by
      ext; simp
    rw [he,prod_filter,← prod_div_distrib]
    exact prod_congr rfl fun p hp ↦ prime_factor d (Nat.prime_of_mem_primeFactors hp)
  rw [← h1,h0,mul_sum]
  refine sum_congr rfl fun e he ↦ ?_
  let : NeZero e := ⟨(Nat.pos_of_mem_divisors he).ne'⟩
  rw [K_mul]
  ring

theorem density_eq (d r : ℕ) [NeZero d] [NeZero r] :
    classDensity (d*r) d * d.totient = limitGain (d*r) * sieve (primesOf r) := by
  have ht : (d.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos d)).ne'
  rw [density_prod,← gain_K,limitGain,limitGain,gain_eq,gain_eq,
    split_prod (NeZero.ne d) (NeZero.ne r)]
  rw [mul_right_comm,div_mul_cancel₀ _ ht]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end Support
end PeriodicDirichlet
