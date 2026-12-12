module

public import PeriodicDirichlet.Average

@[expose] public section
noncomputable section
namespace PeriodicDirichlet
open AsymptoticBeta Finset
variable {D n : ℕ} [NeZero D] {P : Primes}

def primesOf (D : ℕ) : Primes := D.primeFactors.subtype Nat.Prime

theorem mem_primesOf (p : Nat.Primes) : p ∈ primesOf D ↔ p.val ∣ D := by
  change (⟨p.val,p.property⟩ : {x // Nat.Prime x}) ∈ D.primeFactors.subtype Nat.Prime ↔ _
  rw [mem_subtype,Nat.mem_primeFactors]
  exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨p.property,h,NeZero.ne D⟩⟩

theorem prod_primesOf (D : ℕ) (g : ℕ → ℝ) :
    ∏ p ∈ primesOf D, g p.val = ∏ p ∈ D.primeFactors, g p := by
  refine prod_bij (fun p _ ↦ p.val) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · exact fun p hp ↦ mem_subtype.mp hp
  · exact fun p _ q _ h ↦ Subtype.ext h
  · exact fun p h ↦ ⟨⟨p,Nat.prime_of_mem_primeFactors h⟩,mem_subtype.mpr h,rfl⟩

theorem boost_all {n : ℕ} (_hn : 0 < n) :
    (n.totient:ℝ) * boost (primesOf n) n = n := by
  have he : boost (primesOf n) n = ∏ p ∈ primesOf n, inverseFactor p.val := by
    refine prod_congr rfl fun p hp ↦ ?_
    rw [ite_eq_left (Nat.dvd_of_mem_primeFactors (mem_subtype.mp hp))]
    rfl
  rw [he,prod_primesOf,totient_product]

theorem boost_any (P : Primes) {n : ℕ} (hn : 0 < n) :
    (n.totient:ℝ) * boost P n ≤ n := by
  have : NeZero n := ⟨hn.ne'⟩
  refine le_trans ?_ (boost_all hn).le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : boost P n = boost (P ∩ primesOf n) n := by
    symm
    exact prod_subset inter_subset_left (fun p hp hn ↦ by
      have hh : ¬p.val ∣ n := fun h ↦ hn (mem_inter.mpr ⟨hp,(mem_primesOf p).mpr h⟩)
      simp [hh])
  rw [he]
  refine prod_le_prod_of_subset_of_one_le₀ inter_subset_right ?_ ?_
  · intro p _
    have ht : 1 < (p.val:ℝ) := by exact_mod_cast p.property.one_lt
    split_ifs <;> positivity
  intro p _ _
  have ht : 1 < (p.val:ℝ) := by exact_mod_cast p.property.one_lt
  split_ifs <;> exact le_add_of_nonneg_right (by positivity)

theorem boost_linear (P : Primes) {n : ℕ} (hn : 0 < n) : boost P n ≤ n := by
  have h : (1:ℝ) ≤ n.totient := by exact_mod_cast Nat.totient_pos.mpr hn
  exact (le_mul_of_one_le_left (boost_pos P n).le h).trans (boost_any P hn)

theorem boost_union {P V : Primes} (h : Disjoint P V) (n : ℕ) :
    boost (P ∪ V) n = boost P n * boost V n := prod_union h

theorem unit_cost (h : Disjoint P (primesOf D)) (hn : 0 < n) :
    ((D*n).totient:ℝ) ≤ D.totient * (n:ℝ) / boost P n := by
  have hd := NeZero.pos D
  have he : boost P (D*n) = boost P n := by
    refine prod_congr rfl fun p hp ↦ ?_
    have ht : ¬ p.val ∣ D := mt (mem_primesOf p).mpr (disjoint_left.mp h hp)
    simp [p.property.dvd_mul,ht]
  have he' : boost (primesOf D) (D*n) = boost (primesOf D) D := by
    refine prod_congr rfl fun p hp ↦ ?_
    simp [p.property.dvd_mul,(mem_primesOf p).mp hp]
  have ht := boost_any (P ∪ primesOf D) (Nat.mul_pos hd hn)
  rw [boost_union h,he,he',Nat.cast_mul,← boost_all hd] at ht
  rw [le_div_iff₀ (boost_pos P n)]
  apply le_of_mul_le_mul_right _ (boost_pos (primesOf D) D)
  linarith

end PeriodicDirichlet
