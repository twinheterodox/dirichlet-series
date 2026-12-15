module

public import PeriodicDirichlet.SupportRows

@[expose] public section
noncomputable section
namespace PeriodicDirichlet.Support
open AsymptoticBeta Finset
variable {D : ℕ} [NeZero D] {G : Finset ℕ} {P : Primes} {X : ℝ}

def margin (D : ℕ) (G : Finset ℕ) (P : Primes) : ℝ :=
  ∑ d ∈ D.divisors, (d.totient:ℝ) * (supportCut G (D/d):ℝ)⁻¹ * width P (primesOf (D/d))

theorem cost_eq (D : ℕ) (G : Finset ℕ) :
    supportCost D G = ∑ d ∈ D.divisors, (d.totient:ℝ) *
      sieve (primesOf (D/d)) * ((supportCut G (D/d):ℝ)⁻¹)^2 := by
  refine sum_congr rfl fun d _ ↦ ?_
  rw [sieve,prod_primesOf (D/d) (fun p ↦ 1 - (p:ℝ)⁻¹)]

theorem cost_pos (hG : G ⊆ D.divisors) (hne : G.Nonempty) : 0 < supportCost D G := by
  rw [cost_eq]
  obtain ⟨g,hg⟩ := hne
  have hc := (cutoff_spec hG hg (one_dvd g)).1
  have ht := Nat.totient_pos.mpr (NeZero.pos D)
  apply sum_pos'
  · intro d _
    have := sieve_pos (primesOf (D/d))
    positivity
  refine ⟨D,Nat.mem_divisors.mpr ⟨dvd_rfl,NeZero.ne D⟩,?_⟩
  rw [Nat.div_self (NeZero.pos D)]
  have := sieve_pos (primesOf 1)
  positivity

theorem disjoint_sub (hP : Disjoint P (primesOf D)) {k : ℕ} [NeZero k] (hk : k ∣ D) :
    Disjoint P (primesOf k) := by
  refine disjoint_left.mpr fun p hp hm ↦ disjoint_left.mp hP hp ?_
  exact (mem_primesOf p).mpr (((mem_primesOf p).mp hm).trans hk)

theorem pool_cost (hP : Disjoint P (primesOf D)) (G : Finset ℕ) (hX : 0 ≤ X)
    {d : ℕ} (hd : d ∈ D.divisors) :
    ∑ b ∈ pool D G P X d, (b.totient:ℝ) ≤
    X / 2 * (X * (gain P * (d.totient * sieve (primesOf (D/d)) * ((supportCut G (D/d):ℝ)⁻¹)^2)) +
      d.totient * (supportCut G (D/d):ℝ)⁻¹ * width P (primesOf (D/d))) := by
  have hd' := Nat.pos_of_mem_divisors hd
  have hdd := (Nat.mem_divisors.mp hd).1
  let : NeZero d := ⟨hd'.ne'⟩
  let : NeZero (D/d) := ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos D) hdd) hd').ne'⟩
  let V := primesOf (D/d)
  let Y := X * (supportCut G (D/d):ℝ)⁻¹
  have hY : 0 ≤ Y := by unfold Y; positivity
  have hs := sift_cost (disjoint_sub hP (Nat.div_dvd_of_dvd hdd)) hY
  rw [pool,sum_image (mul_right_injective₀ hd'.ne').injOn]
  calc
    _ ≤ ∑ n ∈ (indices P V Y).filter (clearOf V), d.totient * ((n:ℝ) / boost P n) := by
      refine sum_le_sum fun n hn ↦ ?_
      rw [← mul_div_assoc]
      exact unit_cost (disjoint_sub hP hdd) (index_upper hY (mem_filter.mp hn).1).1
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans_eq ?_
      unfold Y
      ring

theorem union_cost (S : Finset ℕ) (F : ℕ → Finset ℕ) :
    ∑ b ∈ S.biUnion F, (b.totient:ℝ) ≤ ∑ d ∈ S, ∑ b ∈ F d, (b.totient:ℝ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [biUnion_insert,sum_insert ha]
    refine le_trans ?_ (add_le_add_right ih _)
    rw [← sum_union_inter]
    have h0 : 0 ≤ ∑ b ∈ F a ∩ S.biUnion F, (b.totient:ℝ) := by positivity
    exact le_add_of_nonneg_right h0

theorem grid_cost (hP : Disjoint P (primesOf D)) (G : Finset ℕ) (hX : 0 ≤ X) :
    ∑ b ∈ grid D G P X, (b.totient:ℝ) ≤
      X / 2 * (X * (gain P * supportCost D G) + margin D G P) := by
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ ↦ by positivity)).trans ?_
  refine (union_cost D.divisors (pool D G P X)).trans ?_
  rw [cost_eq,margin,mul_sum,mul_sum,← sum_add_distrib,mul_sum]
  exact sum_le_sum fun d hd ↦ pool_cost hP G hX hd

theorem weight_le (k : ℕ) : (k:ℝ)⁻¹ ≤ 1 := by
  by_cases hk : k = 0
  · simp [hk]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk)

theorem grid_height (D : ℕ) [NeZero D] (G : Finset ℕ) (P : Primes) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℝ, 0 ≤ X → ∀ q ∈ grid D G P X, (q:ℝ) ≤ c * X := by
  let c := ∏ p ∈ P, inverseFactor p.val
  have hd := NeZero.pos D
  have hl : 1 ≤ c := one_le_prod₀ fun p _ ↦ inverseFactor_pos p.property
  have hc : 0 < c := by linarith
  refine ⟨D*c,by positivity,?_⟩
  intro X hX q hq
  obtain ⟨d,hdm,hq⟩ := mem_biUnion.mp (mem_filter.mp hq).1
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hq
  obtain ⟨hn',hb⟩ := index_upper (X := X * (supportCut G (D/d):ℝ)⁻¹)
    (by positivity) (mem_filter.mp hn).1
  have hb' := hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hX (weight_le _)) (boost_pos P n).le)
  have hi : boost P n ≤ c := by
    apply prod_le_prod₀
    · intro p _
      have ht : 1 < (p.val:ℝ) := by exact_mod_cast p.property.one_lt
      split_ifs <;> positivity
    intro p _
    split_ifs
    · exact le_rfl
    simpa using inverseFactor_pos p.property
  have hq' : ((d*n:ℕ):ℝ) ≤ D * (n:ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right n (Nat.le_of_dvd hd (Nat.mem_divisors.mp hdm).1)
  rw [mul_assoc,mul_comm c]
  exact hq'.trans (mul_le_mul_of_nonneg_left (hb'.trans (mul_le_mul_of_nonneg_left hi hX))
    (by positivity))

end PeriodicDirichlet.Support
