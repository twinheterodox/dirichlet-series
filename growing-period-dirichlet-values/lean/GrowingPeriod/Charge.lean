module

public import GrowingPeriod.Grids

@[expose] public section
noncomputable section
namespace GrowingPeriod
open AsymptoticBeta PeriodicDirichlet Finset Real Filter
variable {D : ℕ} [NeZero D] {P V : Primes} {u : Bool}

theorem factor_le (D : ℕ) (u : Bool) : factorD D u ≤ (D:ℝ) := by
  cases u
  · exact le_rfl
  · change (D.totient:ℝ) ≤ D;exact_mod_cast Nat.totient_le D

theorem factor_ge (D : ℕ) [NeZero D] (u : Bool) : 1 ≤ factorD D u := by
  cases u
  · change 1 ≤ (D:ℝ);exact_mod_cast NeZero.pos D
  · change 1 ≤ (D.totient:ℝ);exact_mod_cast Nat.totient_pos.mpr (NeZero.pos D)

theorem factor_log {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : ℕ) [NeZero D] (u : Bool),
      log D - log (factorD D u) ≤ C + δ * log D := by
  obtain ⟨c,hc,h⟩ := surcharge_bound (half_pos hδ)
  refine ⟨2*c,by positivity,fun D _ u ↦ ?_⟩
  have h₁ : (1:ℝ) ≤ D := by exact_mod_cast NeZero.pos D
  have hl := log_nonneg h₁
  cases u
  · simp only [factorD,Bool.false_eq_true,ite_false,sub_self]; positivity
  change log (D:ℝ) - log (D.totient:ℝ) ≤ _
  have he : log (D:ℝ) - log (D.totient:ℝ) = ∑ p ∈ D.primeFactors, log (inverseFactor p) := by
    have ht : 0 < (D.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos D)
    have hp (p : ℕ) (hx : p ∈ D.primeFactors) : 0 < inverseFactor p :=
      zero_lt_one.trans_le (inverseFactor_pos (Nat.prime_of_mem_primeFactors hx))
    conv_lhs => lhs;rw [← totient_product D,log_mul ht.ne' (prod_pos hp).ne']
    rw [log_prod (fun p h ↦ (hp p h).ne'),add_sub_cancel_left]
  rw [he]
  refine le_trans (b := 2 * ∑ p ∈ D.primeFactors, surcharge p) ?_ (by linarith [h D (NeZero.pos D)])
  rw [mul_sum]
  refine sum_le_sum fun p hp ↦ ?_
  have h₂ : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have h₃ : 0 < (p:ℝ)-1 := by linarith
  have h₄ : 1/2 ≤ log (p:ℝ) := by
    have ht := one_sub_inv_le_log_of_pos (show 0 < (p:ℝ) by linarith)
    have hi := inv_anti₀ (by norm_num : (0:ℝ)<2) h₂
    linarith
  apply (log_le_sub_one_of_pos (zero_lt_one.trans_le
    (inverseFactor_pos (Nat.prime_of_mem_primeFactors hp)))).trans
  rw [inverseFactor,add_sub_cancel_left,surcharge,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) h₃.le

theorem log_charge_bound (P : Primes) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : ℕ) [NeZero D] (u : Bool) (V : Primes),
      Disjoint P (primesOf D) → V ⊆ localPrimes D u → ∀ X : ℝ, 1 < X →
      log (normalizingFactor (shifts D u P V X)) ≤
        X / 2 * (X * (gain P * (factorD D u * drag V)) + factorD D u * width P V) *
          ((1+δ)*log (D*X) + C) := by
  obtain ⟨C,hC,hc⟩ := surcharge_bound hδ
  obtain ⟨c,hpos,ht⟩ := shifts_height P
  let B := C + (1+δ)*|log c|
  have hB : 0 ≤ B := by unfold B;positivity
  refine ⟨B,hB,fun D _ u V hp hv X hX ↦ ?_⟩
  have hd : 1 ≤ (D:ℝ) := by exact_mod_cast NeZero.pos D
  have hx : 0 < X := by linarith
  have hl := log_nonneg (one_le_mul_of_one_le_of_one_le hd hX.le)
  have hq : ∀ q ∈ shifts D u P V X, 0 < q := fun _ h ↦ lt_trans Nat.zero_lt_one (mem_filter.mp h).2
  rw [normalizingFactor,Nat.cast_prod,log_prod]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (shifts_cost hp hv hx.le)
      (show 0 ≤ (1+δ)*log (D*X) + B by positivity))
    rw [sum_mul]
    refine sum_le_sum fun q h ↦ ?_
    rw [log_charge (hq q h)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hm := log_le_log (show 0 < (q:ℝ) by exact_mod_cast hq q h) (ht D u V X hx.le q h)
    rw [mul_comm (D:ℝ) c,mul_assoc,log_mul hpos.ne' (by positivity)] at hm
    have hm' : log q ≤ |log c| + log (D*X) := by linarith [le_abs_self (log c)]
    unfold B
    linarith [hc q (hq q h),mul_le_mul_of_nonneg_left hm' hδ.le]
  · exact fun q h ↦ by exact_mod_cast (charge_pos (hq q h)).ne'

end GrowingPeriod
