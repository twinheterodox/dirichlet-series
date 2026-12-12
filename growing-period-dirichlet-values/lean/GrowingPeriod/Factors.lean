module

public import GrowingPeriod.Budget

@[expose] public section
noncomputable section
namespace GrowingPeriod
open AsymptoticBeta hiding gain
open PeriodicDirichlet Finset Real Filter
open scoped Topology

def correction (P : Primes) (u : Bool) := gain P * drag (if u then ∅ else P)

theorem correction_mono {P T : Primes} (hp : P ⊆ T) (u : Bool) :
    correction P u ≤ correction T u := by
  have hd (p : Nat.Primes) : 1 ≤ densityFactor p := by
    have h : 1 < (p.val:ℝ) := by exact_mod_cast p.property.one_lt
    exact le_add_of_nonneg_right (by positivity)
  cases u
  · simp only [correction,Bool.false_eq_true,ite_false,gain,drag,← prod_mul_distrib]
    have hh (p : Nat.Primes) : 1 ≤ densityFactor p * (1-((p.val:ℝ)^2)⁻¹) := by
      have h : 1 < (p.val:ℝ) := by exact_mod_cast p.property.one_lt
      have hs : 0 < (p.val:ℝ)-1 := by linarith
      have he : densityFactor p * (1-((p.val:ℝ)^2)⁻¹) = 1 + ((p.val:ℝ)^3)⁻¹ := by
        unfold densityFactor
        field_simp;ring
      rw [he];exact le_add_of_nonneg_right (by positivity)
    exact prod_le_prod_of_subset_of_one_le₀ hp (fun i _ ↦ zero_le_one.trans (hh i)) (fun i _ _ ↦ hh i)
  · simp only [correction,ite_true,drag,prod_empty,mul_one,gain]
    exact prod_le_prod_of_subset_of_one_le₀ hp (fun i _ ↦ zero_le_one.trans (hd i)) (fun i _ _ ↦ hd i)

theorem compare (T : Primes) (D : ℕ) (u : Bool) :
    gain T * drag (T ∩ localPrimes D u) ≤
      gain (T \ primesOf D) * (gain (primesOf D) * drag (localPrimes D u)) := by
  let A := primesOf D
  have he : gain T = gain (T \ A) * gain (T ∩ A) := by
    have hh : T \ (T ∩ A) = T \ A := by ext;simp
    unfold gain
    rw [← hh,prod_sdiff inter_subset_left]
  have h := mul_le_mul_of_nonneg_left (correction_mono (inter_subset_right (s₁ := T) (s₂ := A)) u)
    (gain_pos (T \ A)).le
  rw [he,mul_assoc]
  cases u <;> simpa only [correction,localPrimes,ite_true,Bool.false_eq_true,ite_false,inter_empty,A] using h

theorem approx {ε : ℝ} (hε : 0 < ε) (h₁ : ε < 1) :
    ∃ T : Primes, (1-ε)^2 * kappa < gain T := by
  have h : (1-ε)^2*kappa < kappa :=
    mul_lt_of_lt_one_left kappa_pos (by nlinarith)
  exact (density_limit.eventually (lt_mem_nhds h)).exists

def constant (T P V : Primes) (ε : ℝ) :=
  (1-ε)*2*sqrt (kappa*gain P/(gain T*drag V))

theorem constant_lt {T : Primes} {ε : ℝ} (h₁ : ε < 1) (h : (1-ε)^2*kappa < gain T)
    (P V : Primes) : constant T P V ε < 2*sqrt (gain P/drag V) := by
  have hp := gain_pos P
  have ht := gain_pos T
  have hv := drag_pos V
  have hk := kappa_pos
  have he := sub_pos.mpr h₁
  unfold constant
  rw [← sq_lt_sq₀ (by positivity) (by positivity),mul_pow,mul_pow,mul_pow,
    sq_sqrt (by positivity),sq_sqrt (by positivity)]
  field_simp
  linarith

theorem constant_le (T : Primes) (D : ℕ) [NeZero D] (u : Bool) {ε : ℝ} (h₁ : ε < 1) (s : ℝ) :
    (1-ε)*2*sqrt (limitGain D/costFactor D u) * scaleD s D ≤
      constant T (T \ primesOf D) (T ∩ localPrimes D u) ε * window s D u := by
  have hd := gain_pos (primesOf D)
  have ht := gain_pos T
  have hf := factorD_pos D u
  have hv := drag_pos (T ∩ localPrimes D u)
  have hm := drag_pos (localPrimes D u)
  have hk := kappa_pos
  have he := sub_pos.mpr h₁
  have hs : 0 ≤ scaleD s D := sqrt_nonneg _
  have hp := gain_pos (T \ primesOf D)
  rw [constant,window,mul_div_left_comm,mul_comm (scaleD s D)]
  apply mul_le_mul_of_nonneg_right _ hs
  rw [mul_div_assoc,← sqrt_div (by positivity)]
  refine mul_le_mul_of_nonneg_left (sqrt_le_sqrt ?_) (by positivity)
  rw [limitGain,costFactor]
  have h := compare T D u
  field_simp
  nlinarith

end GrowingPeriod
