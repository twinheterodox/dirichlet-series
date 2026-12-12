module

public import AsymptoticBeta.Fractions
public import BetaCommon.Cancellation
public import Mathlib.Data.Finset.Sort

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Finset BetaCommon

theorem common_multiplier (S : Finset ℕ) : ∃ M : ℤ, M ≠ 0 ∧
    ∀ r ∈ S, ¬Irrational (beta r) → ∃ z : ℤ, (z:ℝ) = M * beta r := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,by simp⟩
  | @insert j S _ ih =>
    obtain ⟨M,hM,h⟩ := ih
    by_cases hj : Irrational (beta j)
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

def mixture {k : ℕ} (x : Fin (k+1) → ℕ) (w : Fin (k+1) → ℤ) (r : ℕ) : ℤ :=
  ∑ i, w i * (x i : ℤ)^r

structure Weights (Q : Finset ℕ) (s : ℕ) where
  k : ℕ
  x : Fin (k+1) ↪o ℕ
  mem : ∀ i, x i ∈ Q
  w : Fin (k+1) → ℤ
  last : w (Fin.last k) ≠ 0
  clears : ∀ r, 0 < r → r ≤ s → Even r →
    ∃ z : ℤ, (z:ℝ) = (mixture x w r:ℝ) * beta r

theorem weights_exist {s : ℕ} {Q : Finset ℕ} (hQ : good Q)
    (h : irrationalCount s < Q.card) : Nonempty (Weights Q s) := by
  classical
  let bad := (Icc 1 (s/2)).filter (fun j ↦ Irrational (beta (2*j)))
  let k := bad.card
  obtain ⟨U,_,hu,hcard⟩ := exists_subsuperset_card_eq (empty_subset Q) (by simp) (show k+1 ≤ Q.card from h)
  let x := U.orderEmbOfFin hcard
  have hx (i) : x i ∈ Q := hu (U.orderEmbOfFin_mem hcard i)
  let g : Fin k ≃ bad := (bad.equivFinOfCardEq rfl).symm
  let e (j : Fin k) := 2 * (g j : ℕ)
  have he : Function.Injective e := by
    intro i j h
    apply g.injective
    apply Subtype.ext
    unfold e at h
    omega
  obtain ⟨w,hw,hw'⟩ := exists_cancellation_weights x e
    (x.injective.comp (Fin.castSucc_injective _)) (fun i ↦ (hQ _ (hx _)).1) he
  obtain ⟨M,hM,hc⟩ := common_multiplier (range (s+1))
  refine ⟨⟨k,x,hx,fun i ↦ M*w i,mul_ne_zero hM hw,?_⟩⟩
  intro r hr hrs heven
  have hs : mixture x (fun i ↦ M*w i) r = M * mixture x w r := by
    simp only [mixture,mul_sum,mul_assoc]
  rw [hs]
  by_cases irr : Irrational (beta r)
  · have hbad : r/2 ∈ bad := mem_filter.mpr ⟨mem_Icc.mpr
      ⟨by have := Nat.even_iff.mp heven;omega, by omega⟩,
      by rwa [show 2*(r/2) = r by have := Nat.even_iff.mp heven;omega]⟩
    obtain ⟨j,hj⟩ := g.surjective ⟨_,hbad⟩
    have hej : e j = r := by
      unfold e
      rw [hj]
      change 2*(r/2)=r
      have := Nat.even_iff.mp heven
      omega
    have h0 : mixture x w r = 0 := by simpa only [mixture,hej] using hw' j
    exact ⟨0,by simp [h0]⟩
  obtain ⟨z,hz⟩ := hc r (mem_range.mpr (by omega)) irr
  exact ⟨z*mixture x w r,by rw [Int.cast_mul,hz,Int.cast_mul];ring⟩

end AsymptoticBeta
