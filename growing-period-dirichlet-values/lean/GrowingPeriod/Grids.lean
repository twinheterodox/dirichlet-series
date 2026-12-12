module

public import PeriodicDirichlet.Finish

@[expose] public section
noncomputable section
namespace GrowingPeriod
open PeriodicDirichlet
open AsymptoticBeta Finset
variable {D n : ℕ} [NeZero D] {P V : Primes} {u : Bool} {X : ℝ} {f : ZMod D → ℚ}

/-- Only a fixed finite set of local primes enters the counting period. -/
def grids (D : ℕ) (P V : Primes) (X : ℝ) :=
  (indices P V (X-width P V)).image (D*·)

def shifts (D : ℕ) (u : Bool) (P V : Primes) (X : ℝ) :=
  ((indices P V X).biUnion (layer D u)).filter (1 < ·)


theorem grids_family (hX : (width P V:ℝ) ≤ X) (hu : u = true → OnUnits f) :
    Family (grids D P V X) (shifts D u P V X) f where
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

theorem grids_count (D : ℕ) [NeZero D] (P V : Primes) (X : ℝ) :
    (X-width P V) * gain P - width P V ≤ ((grids D P V X).card:ℝ) := by
  rw [grids,card_image_of_injective _ (mul_right_injective₀ (NeZero.ne D))]
  exact index_count ..

theorem shifts_cost (hp : Disjoint P (primesOf D)) (hv : V ⊆ localPrimes D u) (hX : 0 ≤ X) :
    ∑ b ∈ shifts D u P V X, (b.totient:ℝ) ≤
      X / 2 * (X * (gain P * (factorD D u * drag V)) + factorD D u * width P V) := by
  have hd := Disjoint.mono_right hv (show Disjoint P (localPrimes D u) by
    cases u <;> simp [localPrimes,hp])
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
      sum_le_sum fun n hn ↦ by
        apply (layer_cost hp u (index_upper hX hn).1).trans
        apply mul_le_mul_of_nonneg_left _ ha.le
        apply div_le_div_of_nonneg_left (div_nonneg (Nat.cast_nonneg _) (boost_pos ..).le) (boost_pos ..)
        have hd : Disjoint V (localPrimes D u \ V) := disjoint_left.mpr fun _ h h' ↦ (mem_sdiff.mp h').2 h
        have he : boost V n * boost (localPrimes D u \ V) n = boost (localPrimes D u) n := by
          rw [← boost_union hd,union_sdiff_of_subset hv]
        exact (le_mul_of_one_le_right (boost_pos ..).le (boost_one _ _)).trans_eq he
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left hc ha.le).trans_eq ?_
      ring

theorem shifts_height (P : Primes) :
    ∃ c : ℝ, 0 < c ∧ ∀ (D : ℕ) [NeZero D] (u : Bool) (V : Primes) (X : ℝ), 0 ≤ X →
      ∀ q ∈ shifts D u P V X, (q:ℝ) ≤ D*c * X := by
  let c := ∏ p ∈ P, inverseFactor p.val
  have hl : 1 ≤ c := one_le_prod₀ fun p _ ↦ inverseFactor_pos p.property
  have hc : 0 < c := by linarith
  refine ⟨c,hc,?_⟩
  intro D _ u V X hX q hq
  have hd := NeZero.pos D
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

end GrowingPeriod
