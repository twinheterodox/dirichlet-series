module
public import PeriodicDirichlet.Size
public import PeriodicDirichlet.Constants

@[expose] public section
noncomputable section
namespace PeriodicDirichlet.Support
open AsymptoticBeta Finset

/-- The sieve excludes primes dividing D/d from the quotient b/d. -/
def clearOf (V : Primes) (n : ℕ) : Prop := ∀ p ∈ V, ¬p.val ∣ n

instance (V : Primes) (n : ℕ) : Decidable (clearOf V n) := by
  unfold clearOf
  infer_instance

def sieve (V : Primes) : ℝ := ∏ p ∈ V, (1 - (p.val:ℝ)⁻¹)

theorem sieve_pos (V : Primes) : 0 < sieve V := by
  apply prod_pos
  intro p _
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast p.property.one_lt))

theorem mean_sift (P V : Primes) (h : Disjoint P V) :
    ∑ n ∈ Icc 1 (period (P ∪ V)), (if clearOf V n then boost P n else 0) =
      (period (P ∪ V):ℝ) * (gain P * sieve V) := by
  let u := fun p : Nat.Primes ↦ if p ∈ P then 1/((p.val:ℝ)-1) else -1
  have hv (p : Nat.Primes) (hp : p ∈ V) : u p = -1 :=
    ite_eq_right (disjoint_right.mp h hp)
  have he (n : ℕ) : (if clearOf V n then boost P n else 0) =
      ∏ p ∈ P ∪ V, (1 + if p.val ∣ n then u p else 0) := by
    rw [prod_union h]
    split_ifs with hn
    · rw [prod_eq_one (s := V) (by
        intro p hp
        simp [hn p hp]),mul_one]
      exact prod_congr rfl fun p hp ↦ by simp [u,hp]
    · unfold clearOf at hn
      push Not at hn
      obtain ⟨p,hp,hd⟩ := hn
      rw [prod_eq_zero hp (by simp [hd,hv p hp]),mul_zero]
  simp_rw [he]
  rw [mean_factor,prod_union h,gain,sieve]
  congr 1
  congr 1
  · refine prod_congr rfl fun p hp ↦ ?_
    simp only [u,hp,ite_true,densityFactor,div_eq_mul_inv,mul_inv]
    ring
  refine prod_congr rfl fun p hp ↦ ?_
  rw [hv p hp]
  ring

variable {P V : Primes} {X : ℝ} {n : ℕ}

theorem clear_shift (k : ℕ) :
    clearOf V (n+k*width P V) ↔ clearOf V n := by
  have hd (p : Nat.Primes) (hp : p ∈ V) : p.val ∣ k*width P V :=
    dvd_mul_of_dvd_right (period_dvd.mp (dvd_refl (period (P ∪ V))) p
      (mem_union_right _ hp)) k
  exact ⟨fun h p hp ↦ mt (Nat.dvd_add_left (hd p hp)).mpr (h p hp),
    fun h p hp ↦ mt (Nat.dvd_add_left (hd p hp)).mp (h p hp)⟩

theorem sift_cost (h : Disjoint P V) (hX : 0 ≤ X) :
    ∑ n ∈ (indices P V X).filter (clearOf V), (n:ℝ) / boost P n ≤
      X / 2 * (X * (gain P * sieve V) + width P V) := by
  have hb (i : ℕ) (hi : i ∈ Icc 1 (width P V)) :
      ∑ k ∈ range (lengthAt P V X i), (if clearOf V (i+k*width P V)
          then (↑(i+k*width P V:ℕ):ℝ) / boost P (i+k*width P V) else 0)
        ≤ X / 2 * (X * (if clearOf V i then boost P i else 0) / width P V + 1) := by
    by_cases hc : clearOf V i
    · have h1 (k : ℕ) : boost V (i+k*width P V) = 1 := by
        refine prod_eq_one fun p hp ↦ ?_
        simp [(clear_shift k).mpr hc p hp]
      have h2 : boost V i = 1 := prod_eq_one fun p hp ↦ by simp [hc p hp]
      simpa only [clear_shift,hc,ite_true,h1,h2,div_one] using block_cost hX hi
    · simp [clear_shift,hc]
      positivity
  rw [sum_filter,indices,sum_image (number_inj ..),blocks,sum_sigma]
  refine (sum_le_sum fun i hi ↦ hb i hi).trans_eq ?_
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
  simp_rw [div_eq_mul_inv _ (width P V:ℝ)]
  rw [← sum_mul,← mul_sum]
  simp only [Nat.card_Icc,Nat.add_sub_cancel,mul_one,width,mean_sift P V h]
  have := period_pos (P ∪ V)
  field_simp

end PeriodicDirichlet.Support
