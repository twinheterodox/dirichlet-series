module

public import AsymptoticBeta.Mean

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Finset Filter
open scoped Topology

def two : Nat.Primes := ⟨2, Nat.prime_two⟩

theorem density_tends :
    Tendsto (fun P : Finset Nat.Primes ↦ density (P.erase two)) atTop (𝓝 (kappa / 3)) := by
  refine (density_limit.div_const 3).congr' ?_
  filter_upwards [eventually_ge_atTop ({two} : Finset Nat.Primes)] with P hP
  have h : two ∈ P := singleton_subset_iff.mp hP
  have ht : densityFactor two = 3/2 := by norm_num [densityFactor, two]
  rw [← mul_prod_erase P densityFactor h, ht]
  unfold density
  ring

def inverseFactor (p : ℕ) : ℝ := 1 + 1 / ((p:ℝ) - 1)

theorem inverseFactor_pos {p : ℕ} (hp : p.Prime) : 1 ≤ inverseFactor p := by
  have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  exact le_add_of_nonneg_right (by positivity)

theorem totient_product (n : ℕ) :
    (n.totient:ℝ) * ∏ p ∈ n.primeFactors, inverseFactor p = (n:ℝ) := by
  have h := congrArg (fun q : ℚ ↦ (q : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  push_cast at h
  rw [h, mul_assoc, ← prod_mul_distrib]
  suffices (∏ p ∈ n.primeFactors, (1 - (p:ℝ)⁻¹) * inverseFactor p) = 1 by rw [this, mul_one]
  apply prod_eq_one
  intro p hp
  have t : 1 < (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  unfold inverseFactor
  field_simp
  ring

theorem boost_le {P : Finset Nat.Primes} (hP : two ∉ P) {n : ℕ} (hn : 0 < n) :
    2 * boost P n ≤ ∏ p ∈ (4*n).primeFactors, inverseFactor p := by
  let V := P.filter fun p ↦ p.val ∣ n
  let U := V.image (fun p : Nat.Primes ↦ p.val)
  have ht : 2 ∉ U := by
    intro h
    obtain ⟨p,hp,he⟩ := mem_image.mp h
    have : p = two := Subtype.ext he
    exact hP (this ▸ (mem_filter.mp hp).1)
  have hu : insert 2 U ⊆ (4*n).primeFactors := by
    intro p hp
    refine Nat.mem_primeFactors.mpr ⟨?_,?_,by positivity⟩
    · rcases mem_insert.mp hp with rfl|hp
      · exact Nat.prime_two
      obtain ⟨q, _, rfl⟩ := mem_image.mp hp
      exact q.property
    · rcases mem_insert.mp hp with rfl|hp
      · exact dvd_mul_of_dvd_left (by decide : 2 ∣ 4) n
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
      exact dvd_mul_of_dvd_right (mem_filter.mp hq).2 _
  have he : boost P n = ∏ p ∈ U, inverseFactor p := by
    have inj : Function.Injective (fun p : Nat.Primes ↦ p.val) := fun _ _ e ↦ Subtype.ext e
    unfold U V boost
    rw [prod_image inj.injOn, prod_filter]
    refine prod_congr rfl fun p hp ↦ ?_
    by_cases h : p.val ∣ n <;> simp [inverseFactor,h]
  have ht' : inverseFactor 2 = 2 := by norm_num [inverseFactor]
  calc
    _ = ∏ p ∈ insert 2 U, inverseFactor p := by rw [prod_insert ht, ht', he]
    _ ≤ _ := prod_le_prod_of_subset_of_one_le₀ hu
      (fun _ hp ↦ zero_le_one.trans (inverseFactor_pos (Nat.prime_of_mem_primeFactors (hu hp))))
      (fun _ hp _ ↦ inverseFactor_pos (Nat.prime_of_mem_primeFactors hp))

theorem totient_bound {P : Finset Nat.Primes} (hP : two ∉ P) {n : ℕ} (hn : 0 < n) :
    (Nat.totient (4*n):ℝ) ≤ 2*n / boost P n := by
  have ht := mul_le_mul_of_nonneg_left (boost_le hP hn)
    (Nat.cast_nonneg (α := ℝ) (Nat.totient (4*n)))
  rw [totient_product (4*n)] at ht
  push_cast at ht
  apply (le_div_iff₀ (boost_pos P n)).mpr
  linarith

end AsymptoticBeta
