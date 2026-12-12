module

public import PeriodicDirichlet.Basic
public import AsymptoticBeta.Weights

@[expose] public section
noncomputable section
namespace PeriodicDirichlet
open Finset AsymptoticBeta BetaCommon

theorem common_int (g : ℕ → ℝ) (S : Finset ℕ) : ∃ M : ℤ, M ≠ 0 ∧
    ∀ r ∈ S, ¬Irrational (g r) → ∃ z : ℤ, (z:ℝ) = M * g r := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,by simp⟩
  | @insert j S _ ih =>
    obtain ⟨M,hM,h⟩ := ih
    by_cases hj : Irrational (g j)
    · refine ⟨M,hM,?_⟩
      intro r hr hr'
      exact h r ((mem_insert.mp hr).resolve_left fun he ↦ hr' (he.symm ▸ hj)) hr'
    rw [irrational_iff_ne_rational] at hj
    push Not at hj
    obtain ⟨a,b,hb,he⟩ := hj
    refine ⟨b*M,mul_ne_zero hb hM,?_⟩
    intro r hr hr'
    rcases mem_insert.mp hr with rfl|hr
    · exact ⟨a*M,by rw [he,Int.cast_mul, Int.cast_mul];field_simp⟩
    obtain ⟨z,hz⟩ := h r hr hr'
    exact ⟨b*z,by rw [Int.cast_mul,hz,Int.cast_mul,mul_assoc]⟩

variable {D : ℕ} [NeZero D] {s δ : ℕ} {Q : Finset ℕ} {f : ZMod D → ℚ}

/-- One additional equation at exponent zero removes the common endpoint. -/
structure Coeffs (Q : Finset ℕ) (f : ZMod D → ℚ) (δ s : ℕ) where
  k : ℕ
  x : Fin (k+1) ↪o ℕ
  mem : ∀ i, x i ∈ Q
  w : Fin (k+1) → ℤ
  last : w (Fin.last k) ≠ 0
  zero : ∑ i, w i = 0
  integral : ∀ i r, ∃ z : ℤ, (z:ℚ) = w i * f r
  clears : ∀ r, 2 ≤ r → r ≤ s → r % 2 = δ →
    ∃ z : ℤ, (z:ℝ) = (mixture x w r:ℝ) * L f r

theorem coeffs_exist (hQ : ∀ q ∈ Q, 0 < q) (h : count f δ s + 1 < Q.card) :
    Nonempty (Coeffs Q f δ s) := by
  classical
  let B := (Icc 2 s).filter fun j ↦ j % 2 = δ ∧ Irrational (L f j)
  let bad := insert 0 B
  let k := bad.card
  have hk : k = count f δ s + 1 := card_insert_of_notMem (by simp [B])
  obtain ⟨U,_,hu,hcard⟩ := exists_subsuperset_card_eq (empty_subset Q) (by simp)
    (show k+1 ≤ Q.card by omega)
  let x := U.orderEmbOfFin hcard
  have hx (i) : x i ∈ Q := hu (U.orderEmbOfFin_mem hcard i)
  let g : Fin k ≃ bad := (bad.equivFinOfCardEq rfl).symm
  obtain ⟨w,hw,hw'⟩ := exists_cancellation_weights x (fun i ↦ (g i).val)
    (x.injective.comp (Fin.castSucc_injective _)) (fun i ↦ hQ _ (hx _))
    (Subtype.val_injective.comp g.injective)
  have hz (r : ℕ) (hr : r ∈ bad) : mixture x w r = 0 := by
    obtain ⟨j,hj⟩ := g.surjective ⟨_,hr⟩
    simpa only [mixture,hj] using hw' j
  obtain ⟨N,hN,hc⟩ := common_int (L f) (range (s+1))
  obtain ⟨M,hM,hf⟩ := common_int (fun r ↦ (f r:ℝ)) (range D)
  refine ⟨⟨k,x,hx,fun i ↦ (M*N)*w i,mul_ne_zero (mul_ne_zero hM hN) hw,?_,?_,?_⟩⟩
  · have ht := hz 0 (mem_insert_self ..)
    simp only [mixture,pow_zero,mul_one] at ht
    rw [← mul_sum,ht,mul_zero]
  · intro i r
    obtain ⟨z,ht⟩ := hf r.val (mem_range.mpr r.val_lt) (by
      rw [ZMod.natCast_zmod_val]
      exact fun h ↦ h ⟨_,rfl⟩)
    rw [ZMod.natCast_zmod_val] at ht
    have ht' : (z:ℚ) = M * f r := by exact_mod_cast ht
    exact ⟨z*N*w i,by push_cast;rw [ht'];ring⟩
  intro r hr hrs hδ
  have hs : mixture x (fun i ↦ (M*N)*w i) r = (M*N) * mixture x w r := by
    simp only [mixture,mul_sum,mul_assoc]
  rw [hs]
  by_cases irr : Irrational (L f r)
  · have ht := hz r (mem_insert_of_mem (mem_filter.mpr ⟨mem_Icc.mpr ⟨hr,hrs⟩,hδ,irr⟩))
    exact ⟨0,by simp [ht]⟩
  obtain ⟨z,ht⟩ := hc r (mem_range.mpr (by omega)) irr
  exact ⟨M*z*mixture x w r,by push_cast;rw [ht];ring⟩

end PeriodicDirichlet
