module
public import Counts.Cube
public import Mathlib.Data.Finset.Prod
@[expose] public section
noncomputable section
namespace Counts
open Finset
open scoped Classical

private theorem fresh {B M : Family} {Q R : Face}
    (h : B.card * M.card < (#(Q \ R)).choose 3) :
    ∃ T ⊆ Q \ R, #T = 3 ∧ ∀ L ∈ M, Disjoint L T → L ∪ T ∉ B := by
  let E := (B ×ˢ M).image (fun w ↦ w.1 \ w.2)
  have hlt : #E < #((Q \ R).powersetCard 3) := by
    rw [card_powersetCard]
    exact lt_of_le_of_lt card_image_le (by rw [card_product]; exact h)
  obtain ⟨T, ht, he⟩ := not_subset.mp (mt card_le_card (not_le.mpr hlt))
  obtain ⟨hq, hc⟩ := mem_powersetCard.mp ht
  refine ⟨T, hq, hc, fun L hl hd hb ↦ he ?_⟩
  exact mem_image.mpr ⟨(L ∪ T, L), mem_product.mpr ⟨hb, hl⟩, union_sdiff_cancel_left hd⟩

private theorem cancel_more {M : Family} {R T : Face} {i : ℕ}
    (h : ∀ K : Face, #(K ∩ R) < i → effect M K = 0)
    (hdis : ∀ L ∈ M, Disjoint L T) (hd : Disjoint R T) (ht : #T = 3)
    (K : Face) (hk : #(K ∩ (R ∪ T)) < i + 1) : effect (twice M T) K = 0 := by
  rw [effect_twice hdis (by rw [ht]; decide)]
  by_cases hkt : Disjoint K T
  · rw [sdiff_eq_self_of_disjoint hkt, sub_self]
  obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp hkt
  have hss : K ∩ R ⊂ K ∩ (R ∪ T) := by
    simp only [ssubset_def]
    exact ⟨by grind, fun hs ↦ disjoint_left.mp hd
      (mem_inter.mp (hs (mem_inter.mpr ⟨hx, mem_union_right _ hx'⟩))).2 hx'⟩
  have hkr : #(K ∩ R) < i := lt_of_lt_of_le (card_lt_card hss) (Nat.lt_succ_iff.mp hk)
  rw [h K hkr, h _ (lt_of_le_of_lt (card_le_card (by grind)) hkr), sub_self]

private theorem build_cube (B : Family) (Q J : Face) (hd : Disjoint J Q)
    (h : B.card * 32 < (Q.card - 9).choose 3) (hj : J.card ≤ 2)
    (i : ℕ) (hi : i ≤ 3) :
    ∃ (R : Face) (M : Family), R ⊆ Q ∧ #R = 3*i ∧ #M ≤ 4*2^i ∧ J.powerset ⊆ M ∧
      (∀ L ∈ M, L ⊆ J ∪ R) ∧ (∀ L ∈ M, L ∈ B → L ∈ J.powerset) ∧
      (∀ K : Face, #(K ∩ R) < i → effect M K = 0) := by
  induction i with
  | zero =>
    refine ⟨∅, J.powerset, by simp, by simp, ?_, Subset.refl _,
      fun L hl ↦ (mem_powerset.mp hl).trans subset_union_left,
      fun _ hl _ ↦ hl, fun _ e ↦ False.elim (Nat.not_lt_zero _ e)⟩
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hj
  | succ i ih =>
    obtain ⟨R, M, hR, hr, hm, hp, hsub, havoid, hcancel⟩ := ih (by omega)
    have hsize : M.card ≤ 32 :=
      hm.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide : 0 < 2)
        (by omega : i ≤ 3)))
    have hc : B.card * M.card < (#(Q \ R)).choose 3 := by
      rw [card_sdiff_of_subset hR]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hsize)
        (lt_of_lt_of_le h (Nat.choose_le_choose _ (by omega)))
    obtain ⟨T, ht, h3, hnot⟩ := fresh hc
    have htq : T ⊆ Q := ht.trans sdiff_subset
    have hrt : Disjoint R T := disjoint_sdiff_self_right.mono_right ht
    have hdt : Disjoint (J ∪ R) T := disjoint_union_left.mpr ⟨hd.mono_right htq, hrt⟩
    have hdis : ∀ L ∈ M, Disjoint L T := fun L hl ↦ hdt.mono_left (hsub L hl)
    refine ⟨R ∪ T, twice M T, union_subset hR htq, ?_, ?_,
      hp.trans subset_union_left, ?_, ?_, cancel_more hcancel hdis hrt h3⟩
    · rw [card_union_of_disjoint hrt, h3, hr, Nat.mul_succ]
    · rw [pow_succ, ← mul_assoc]
      exact (card_union_le _ _).trans (by have e : #(M.image (· ∪ T)) ≤ #M := card_image_le; omega)
    · intro L hl
      rcases mem_union.mp hl with hl | hl
      · exact (hsub L hl).trans (by grind)
      · obtain ⟨U, hu, rfl⟩ := mem_image.mp hl
        have := hsub U hu
        grind
    · intro L hl hb
      rcases mem_union.mp hl with hl | hl
      · exact havoid L hl hb
      · obtain ⟨U, hu, rfl⟩ := mem_image.mp hl
        exact False.elim (hnot _ hu (hdis _ hu) hb)

/-- A collection of at most 32 fresh flips isolating exactly one requested count. -/
theorem impulse (B : Family) (Q J : Face) (hd : Disjoint J Q)
    (h : B.card * 32 < (Q.card - 9).choose 3) (hj : J.card ≤ 2) :
    ∃ M : Family, #M ≤ 32 ∧ Disjoint B M ∧ (∀ L ∈ M, L ⊆ J ∪ Q) ∧
      ∀ K : Face, #K ≤ 2 →
        effect M K = if K = J then -((-1 : ℤ) ^ K.card) else 0 := by
  obtain ⟨R, M, hR, _, hm, hp, hs, hb, hz⟩ := build_cube B Q J hd h hj 3 le_rfl
  refine ⟨M \ J.powerset, (card_le_card sdiff_subset).trans hm, ?_, ?_, ?_⟩
  · exact disjoint_left.mpr fun L hL hl ↦
      (mem_sdiff.mp hl).2 (hb L (mem_sdiff.mp hl).1 hL)
  · exact fun L hl ↦ (hs L (mem_sdiff.mp hl).1).trans (union_subset_union (Subset.refl _) hR)
  intro K hk
  have he := hz K (lt_of_le_of_lt (card_le_card inter_subset_left) (Nat.lt_succ_of_le hk))
  have he' := effect_union (show Disjoint (M \ J.powerset) J.powerset from sdiff_disjoint) K
  rw [sdiff_union_of_subset hp, he, effect_power] at he'
  by_cases e : K = J
  · subst K; simp at he' ⊢; omega
  · simp [e] at he' ⊢; exact he'.symm

end Counts
