module

public import PeriodicDirichlet.Rows
public import PeriodicDirichlet.Size

@[expose] public section
noncomputable section
namespace PeriodicDirichlet
open AsymptoticBeta Finset
variable {D n : ℕ} [NeZero D] {P : Primes} {u : Bool} {X : ℝ} {f : ZMod D → ℚ}

def spanD (D : ℕ) (u : Bool) (P : Primes) := width P (localPrimes D u)

/-- Using one fewer period here lets the larger grid include all reduced fractions. -/
def free (D : ℕ) (u : Bool) (P : Primes) (X : ℝ) :=
  (indices P (localPrimes D u) (X-spanD D u P)).image (D*·)

def reduced (D : ℕ) (u : Bool) (P : Primes) (X : ℝ) :=
  ((indices P (localPrimes D u) X).biUnion (layer D u)).filter (1 < ·)

def costFactor (D : ℕ) (u : Bool) := factorD D u * drag (localPrimes D u)

theorem system_family (hX : (spanD D u P:ℝ) ≤ X) (hu : u = true → OnUnits f) :
    Family (free D u P X) (reduced D u P X) f where
  positive q hq := by
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hq
    exact Nat.mul_pos (NeZero.pos D) (index_upper (sub_nonneg.mpr hX) hn).1
  divides q hq := by
    obtain ⟨n,_,rfl⟩ := mem_image.mp hq
    exact dvd_mul_right ..
  large _ h := (mem_filter.mp h).2
  cover q hq a ha haq hf := by
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hq
    obtain ⟨b,hb,hq,hb',hr⟩ := reduced_row (dvd_mul_right D n) ha haq hf hu
    exact mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨mem_biUnion.mpr
      ⟨_,index_divisor hX hn (part_dvd hq),hb'⟩,hb⟩,hr⟩

theorem free_count (D : ℕ) [NeZero D] (u : Bool) (P : Primes) (X : ℝ) :
    (X-spanD D u P) * gain P - spanD D u P ≤ ((free D u P X).card:ℝ) := by
  rw [free,card_image_of_injective _ (mul_right_injective₀ (NeZero.ne D))]
  exact index_count ..

theorem reduced_cost (hp : Disjoint P (primesOf D)) (u : Bool) (hX : 0 ≤ X) :
    ∑ b ∈ reduced D u P X, (b.totient:ℝ) ≤
      X / 2 * (X * (gain P * costFactor D u) + factorD D u * spanD D u P) := by
  let V := localPrimes D u
  have hd : Disjoint P V := by cases u <;> simp [V,localPrimes,hp]
  have hc := index_cost hd hX
  have ha := factorD_pos D u
  calc
    _ ≤ ∑ b ∈ (indices P V X).biUnion (layer D u), (b.totient:ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ ↦ by positivity)
    _ ≤ ∑ n ∈ indices P V X, ∑ b ∈ layer D u n, (b.totient:ℝ) :=
      by
        apply le_of_eq
        apply sum_biUnion
        intro n _ m _ h
        refine disjoint_left.mpr fun b hn hm ↦ h ?_
        cases u
        · exact (mem_filter.mp hn).2.symm.trans (mem_filter.mp hm).2
        · simp only [layer,ite_true,mem_singleton] at hn hm
          exact Nat.eq_of_mul_eq_mul_left (NeZero.pos D) (hn.symm.trans hm)
    _ ≤ ∑ n ∈ indices P V X, factorD D u * (n / boost P n / boost V n) :=
      sum_le_sum fun n hn ↦ layer_cost hp u (index_upper hX hn).1
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left hc ha.le).trans_eq ?_
      unfold costFactor spanD V
      ring

theorem reduced_height (D : ℕ) [NeZero D] (u : Bool) (P : Primes) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℝ, 0 ≤ X → ∀ q ∈ reduced D u P X, (q:ℝ) ≤ c * X := by
  let c := ∏ p ∈ P, inverseFactor p.val
  have hd := NeZero.pos D
  have hl : 1 ≤ c := one_le_prod₀ fun p _ ↦ inverseFactor_pos p.property
  have hc : 0 < c := by linarith
  refine ⟨D*c,by positivity,?_⟩
  intro X hX q hq
  obtain ⟨n,hn,hq⟩ := mem_biUnion.mp (mem_filter.mp hq).1
  obtain ⟨hn',hb⟩ := index_upper hX hn
  have hi : boost P n ≤ c := by
    apply prod_le_prod₀
    · intro p _
      have ht : 1 < (p.val:ℝ) := by exact_mod_cast p.property.one_lt
      split_ifs <;> positivity
    intro p _
    split_ifs
    · exact le_rfl
    simpa using inverseFactor_pos p.property
  have hq' : (q:ℝ) ≤ D * (n:ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hd hn') (layer_le hq)
  rw [mul_assoc,mul_comm c]
  exact hq'.trans (mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hi hX))
    (by positivity))

end PeriodicDirichlet
