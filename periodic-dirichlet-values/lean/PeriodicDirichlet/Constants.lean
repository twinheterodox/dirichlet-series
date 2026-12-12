module

public import PeriodicDirichlet.System
public import AsymptoticBeta.GridCost

@[expose] public section
noncomputable section
namespace PeriodicDirichlet
open AsymptoticBeta Finset Real Filter
open scoped Topology
variable {D : ℕ} [NeZero D]

theorem gain_pos (P : Primes) : 0 < gain P := by
  refine prod_pos fun p _ ↦ ?_
  have h : 1 < (p.val:ℝ) := by exact_mod_cast p.property.one_lt
  unfold densityFactor
  positivity

theorem costFactor_pos (D : ℕ) [NeZero D] (u : Bool) : 0 < costFactor D u := by
  apply mul_pos (factorD_pos D u)
  refine prod_pos fun p _ ↦ ?_
  have ht : 1 < (p.val:ℝ) := by exact_mod_cast p.property.one_lt
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_pow₀ ht (by decide)))

theorem cost_general (D : ℕ) : costFactor D false = (D.totient:ℝ) * R D := by
  have h := congrArg (fun q : ℚ ↦ (q : ℝ)) (Nat.totient_eq_mul_prod_factors D)
  push_cast at h
  simp only [costFactor,factorD,localPrimes,Bool.false_eq_true,ite_false,drag,R]
  rw [prod_primesOf D (fun p ↦ 1 - ((p:ℝ)^2)⁻¹),h,mul_assoc,← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun p _ ↦ by ring

theorem cost_units (D : ℕ) : costFactor D true = (D.totient:ℝ) := by
  simp [costFactor,factorD,localPrimes,drag]

def limitGain (D : ℕ) := kappa / gain (primesOf D)

theorem gain_tends (D : ℕ) :
    Tendsto (fun P : Primes ↦ gain (P \ primesOf D)) atTop (𝓝 (limitGain D)) := by
  refine (density_limit.div_const (gain (primesOf D))).congr' ?_
  filter_upwards [eventually_ge_atTop (primesOf D)] with P hp
  have he : gain P = gain (P \ primesOf D) * gain (primesOf D) :=
    (prod_sdiff hp).symm
  change gain P / gain (primesOf D) = _
  rw [he,mul_div_cancel_right₀ _ (gain_pos _).ne']

theorem gain_K (D : ℕ) [NeZero D] : limitGain D / D.totient = K D := by
  have hd := NeZero.pos D
  have ht : 0 < (D.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  have hi := totient_product D
  have he : gain (primesOf D) =
      ∏ p ∈ D.primeFactors, (1+1/((p:ℝ)*(p-1:ℝ))) :=
    prod_primesOf D (fun p ↦ 1+1/((p:ℝ)*(p-1:ℝ)))
  have hf : (D:ℝ) = ∏ p ∈ D.primeFactors, (p:ℝ)^(D.factorization p) := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization (NeZero.ne D)
  have hr : (D.totient:ℝ)⁻¹ = (∏ p ∈ D.primeFactors, inverseFactor p) / D := by
    rw [eq_div_iff (by positivity),← hi,inv_mul_cancel_left₀ ht.ne']
  rw [limitGain,he,div_eq_mul_inv _ (D.totient:ℝ),hr,hf,K,div_eq_mul_inv,mul_assoc,
    ← prod_inv_distrib,← prod_div_distrib,← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun p hp ↦ ?_
  have ht : 1 < (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have hp0 : 0 < (p:ℝ)^2-p+1 := by nlinarith
  have hp1 : 0 < 1 + 1/((p:ℝ)*(p-1:ℝ)) := by positivity
  unfold inverseFactor
  field_simp
  ring

end PeriodicDirichlet
