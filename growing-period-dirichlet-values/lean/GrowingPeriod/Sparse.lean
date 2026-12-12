module

public import GrowingPeriod.Double
public import Mathlib.Algebra.Field.ZMod
public import GrowingPeriod.Halves

@[expose] public section
noncomputable section
namespace GrowingPeriod.Selected
open AsymptoticBeta PeriodicDirichlet Finset
variable {P V : Primes} {X : ℝ} {r : Bool} {f : ZMod 5 → ℚ}

theorem index_pos (hx : 0 ≤ X) : ∀ n ∈ indices P V X, 0 < n :=
  fun _ hn ↦ (index_upper hx hn).1

def sparse (r : Bool) (P : Primes) (X : ℝ) (hx : 0 ≤ X) : Selection :=
  join (halves r (indices P ∅ X) (index_pos hx))
    (halves (!r) (indices (P.erase two) {two} X) (index_pos hx))

theorem eligible (h : two ∈ P) (hX : (width P ∅:ℝ) ≤ X)
    (hf : ∀ z, f z ≠ 0 → pair5 r z) :
    Eligible (GrowingPeriod.grids 5 P ∅ X) (sparse r P X ((Nat.cast_nonneg _).trans hX)) f where
  positive q hq := by
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hq
    exact Nat.mul_pos (by decide) (index_pos (sub_nonneg.mpr hX) n hn)
  divides q hq := by
    obtain ⟨n,_,rfl⟩ := mem_image.mp hq
    exact dvd_mul_right ..
  cover q hq a ha haq hf' := by
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hq
    have hu : OnUnits f := by
      intro z hz
      by_contra h0
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      exact hz (isUnit_iff_ne_zero.mpr (pair_ne _ _ (hf z h0)))
    obtain ⟨b,hb,hq,hb',hr⟩ := reduced_row (u := true) (dvd_mul_right 5 n) ha haq hf'
      (fun _ ↦ hu)
    have he : b = 5 * part 5 b := by simpa [layer] using hb'
    obtain ⟨m,rfl⟩ : 5 ∣ b := ⟨_,he⟩
    obtain ⟨k,hk⟩ := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 5) hq
    subst n
    obtain ⟨j,hj,hc,hr⟩ := mem_row.mp hr
    have hp : 0 < k := Nat.pos_of_mul_pos_left (index_pos (sub_nonneg.mpr hX) _ hn)
    have he' : a = j*k := by
      have hq' : (5:ℚ) * m ≠ 0 := by exact_mod_cast (by omega : 5*m ≠ 0)
      rw [← mul_assoc,Nat.cast_mul (5*m) k,← mul_div_mul_right (a := (j:ℚ)) (b := ((5*m:ℕ):ℚ)) (by positivity : (k:ℚ) ≠ 0)] at hr
      have hden : ((5*m:ℕ):ℚ) * k ≠ 0 := by push_cast; positivity
      replace hr := (div_left_inj₀ hden).mp hr
      exact_mod_cast hr.symm
    apply mem_union.mpr
    by_cases hj' : pair5 r j
    · exact Or.inl (mem_biUnion.mpr ⟨m,index_divisor hX hn (dvd_mul_right ..),
        half_mem.mpr ⟨j,hj,hc,hj',hr⟩⟩)
    have hnz : (j:ZMod 5) ≠ 0 := by
      intro heq
      apply pair_ne _ _ (hf _ hf')
      rw [he',Nat.cast_mul,heq,zero_mul]
    have hk' : 1 < k := by
      by_contra! hle
      have heq : a = j := by rw [he',show k = 1 by omega,mul_one]
      exact hj' (heq ▸ hf _ hf')
    exact Or.inr (mem_biUnion.mpr ⟨m,complementary h hX hn hk',
      half_mem.mpr ⟨j,hj,hc,pair_other _ _ hnz hj',hr⟩⟩)

end GrowingPeriod.Selected
