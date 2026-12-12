module

public import PeriodicDirichlet.Basic
public import AsymptoticBeta.Closure

@[expose] public section
noncomputable section
namespace PeriodicDirichlet
open Finset AsymptoticBeta
abbrev Primes := Finset Nat.Primes

def gain (P : Primes) := ∏ p ∈ P, densityFactor p
def drag (V : Primes) := ∏ p ∈ V, (1 - ((p.val:ℝ)^2)⁻¹)

theorem mean_factor (P : Primes) (u : Nat.Primes → ℝ) :
    ∑ n ∈ Icc 1 (period P), ∏ p ∈ P, (1 + if p.val ∣ n then u p else 0) =
      (period P:ℝ) * ∏ p ∈ P, (1 + u p / p.val) := by
  have ex (Q : Primes) (n : ℕ) : (∏ p ∈ Q, if p.val ∣ n then u p else 0) =
      (if period Q ∣ n then (1:ℝ) else 0) * ∏ p ∈ Q, u p := by
    split_ifs with h
    · rw [one_mul]
      exact prod_congr rfl fun p hp ↦ ite_eq_left (period_dvd.mp h p hp)
    · rw [period_dvd] at h
      push Not at h
      obtain ⟨p, hp, hn⟩ := h
      rw [zero_mul]
      exact prod_eq_zero hp (ite_eq_right hn)
  simp only [prod_one_add,ex]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun Q hQ ↦ ?_
  rw [← sum_mul,weight_sum P Q (mem_powerset.mp hQ),prod_div_distrib]
  simp only [period,Nat.cast_prod]
  ring

theorem mean_ratio (P V : Primes) (h : Disjoint P V) :
    ∑ n ∈ Icc 1 (period (P ∪ V)), boost P n / boost V n =
      (period (P ∪ V):ℝ) * (gain P * drag V) := by
  let u := fun p : Nat.Primes ↦ if p ∈ P then 1/((p.val:ℝ)-1) else -(p.val:ℝ)⁻¹
  have hv (p : Nat.Primes) (hp : p ∈ V) : u p = -(p.val:ℝ)⁻¹ :=
    ite_eq_right (disjoint_right.mp h hp)
  have he (n : ℕ) : boost P n / boost V n =
      ∏ p ∈ P ∪ V, (1 + if p.val ∣ n then u p else 0) := by
    rw [prod_union h,div_eq_mul_inv,boost,boost,← prod_inv_distrib]
    congr 1
    · exact prod_congr rfl fun p hp ↦ by simp [u,hp]
    refine prod_congr rfl fun p hp ↦ ?_
    rw [hv p hp]
    have ht : 1 < (p.val:ℝ) := by exact_mod_cast p.property.one_lt
    split_ifs
    · apply inv_eq_of_mul_eq_one_right
      field_simp
      ring
    · simp
  simp_rw [he]
  rw [mean_factor,prod_union h,gain,drag]
  congr 1
  congr 1
  · refine prod_congr rfl fun p hp ↦ ?_
    simp only [u,hp,ite_true,densityFactor,div_eq_mul_inv,mul_inv]
    ring
  refine prod_congr rfl fun p hp ↦ ?_
  rw [hv p hp]
  ring

theorem boost_periodic {P S : Primes} (h : P ⊆ S) (n k : ℕ) :
    boost P (n+k*period S) = boost P n := by
  unfold boost
  refine prod_congr rfl fun p hp ↦ ?_
  simp only [Nat.dvd_add_left (dvd_mul_of_dvd_right (period_dvd.mp (dvd_refl (period S)) p (h hp)) k)]

end PeriodicDirichlet
