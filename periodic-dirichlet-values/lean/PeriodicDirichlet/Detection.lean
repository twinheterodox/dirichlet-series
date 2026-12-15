module
public import PeriodicDirichlet.Series
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
noncomputable section
namespace PeriodicDirichlet
open Finset Module
variable {D : ℕ} [NeZero D]

theorem term_summable (f : ZMod D → ℚ) {j : ℕ} (hj : 2 ≤ j) :
    Summable fun n : ℕ ↦ (f n : ℝ) / (n:ℝ)^j := by
  obtain ⟨C,_,hb⟩ := coeff_bound f
  refine ((Real.summable_one_div_nat_pow.mpr
    (show 1 < j by omega)).mul_left C).of_norm_bounded fun n ↦ ?_
  simp only [Real.norm_eq_abs,abs_div,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^j),
    ← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (hb _) (by positivity)

/-- Kernel of evaluation modulo the rational numbers. -/
private def rationalAt (D j : ℕ) [NeZero D] (hj : 2 ≤ j) : Submodule ℚ (ZMod D → ℚ) where
  carrier := {f | ∃ a : ℚ, (a : ℝ) = L f j}
  zero_mem' := ⟨0, by simp [L]⟩
  add_mem' := by
    rintro f g ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a+b, ?_⟩
    rw [Rat.cast_add, ha, hb]
    simp only [L, Pi.add_apply, Rat.cast_add, add_div]
    exact ((term_summable f hj).tsum_add (term_summable g hj)).symm
  smul_mem' := by
    rintro a f ⟨b, hb⟩
    refine ⟨a*b, ?_⟩
    rw [Rat.cast_mul, hb]
    simp only [L, Pi.smul_apply, smul_eq_mul, Rat.cast_mul, mul_div_assoc, tsum_mul_left]

/-- Select one common detecting set by strictly decreasing the dimension. -/
private theorem select_block (V : Submodule ℚ (ZMod D → ℚ)) (A : Finset ℕ)
    (hj : ∀ j ∈ A, 2 ≤ j)
    (hA : ∀ f ∈ V, f ≠ 0 → ∃ j ∈ A, Irrational (L f j)) :
    ∃ B ⊆ A, B.card ≤ finrank ℚ V ∧ ∀ f ∈ V, f ≠ 0 → ∃ j ∈ B, Irrational (L f j) := by
  classical
  by_cases h : ∃ f ∈ V, f ≠ 0
  · obtain ⟨f,hf,hne⟩ := h
    obtain ⟨j,hjA,hij⟩ := hA f hf hne
    let W := V ⊓ rationalAt D j (hj j hjA)
    have hlt : W < V := lt_of_le_not_ge inf_le_left (fun hle ↦ hij (hle hf).2)
    have hdim : finrank ℚ W < finrank ℚ V := Submodule.finrank_lt_finrank_of_lt hlt
    obtain ⟨B,hB,hsize,hdetect⟩ := select_block W A hj
      (fun g hg ↦ hA g hg.1)
    refine ⟨insert j B, insert_subset hjA hB, (card_insert_le j B).trans ?_, ?_⟩
    · omega
    intro g hg hne'
    by_cases hi : Irrational (L g j)
    · exact ⟨j,mem_insert_self _ _,hi⟩
    obtain ⟨k,hk,hik⟩ := hdetect g ⟨hg,not_not.mp hi⟩ hne'
    exact ⟨k,mem_insert_of_mem hk,hik⟩
  · exact ⟨∅,empty_subset _,by simp,fun f hf hn ↦ (h ⟨f,hf,hn⟩).elim⟩
termination_by finrank ℚ V


/-- A common detecting family of size ⌈M/r⌉ for all nonzero rational directions.
Here r is the dimension of V and ⌈M/r⌉ = (M-1)/r + 1 for M positive. -/
theorem simultaneous_detection (V : Submodule ℚ (ZMod D → ℚ))
    (hV : 0 < finrank ℚ V) (δ s M : ℕ) (hM : 0 < M)
    (h : ∀ f ∈ V, f ≠ 0 → M ≤ count f δ s) :
    ∃ S : Finset (Finset ℕ), S.card = (M-1) / finrank ℚ V + 1 ∧
      (∀ B ∈ S, B ⊆ (Icc 2 s).filter (fun j ↦ j % 2 = δ) ∧ B.card ≤ finrank ℚ V ∧
        ∀ f ∈ V, f ≠ 0 → ∃ j ∈ B, Irrational (L f j)) ∧
      ∀ B ∈ S, ∀ C ∈ S, B ≠ C → Disjoint B C := by
  classical
  have hv : ∃ f ∈ V, f ≠ 0 := by
    obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hV
    exact ⟨f,f.property,fun h ↦ hf (Subtype.ext h)⟩
  let A := (Icc 2 s).filter fun j ↦ j % 2 = δ
  let r := finrank ℚ V
  suffices how : ∀ k : ℕ, k ≤ (M-1)/r+1 →
      ∃ S : Finset (Finset ℕ), S.card = k ∧
        (∀ B ∈ S, B ⊆ A ∧ B.card ≤ r ∧
          ∀ f ∈ V, f ≠ 0 → ∃ j ∈ B, Irrational (L f j)) ∧
        ∀ B ∈ S, ∀ C ∈ S, B ≠ C → Disjoint B C from how _ le_rfl
  intro k
  induction k with
  | zero => exact fun _ ↦ ⟨∅,by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨S,hcard,hsets,hdis⟩ := ih (by omega)
    let U := S.biUnion id
    have hU : U.card < M := by
      have hb : U.card ≤ S.card*r :=
        card_biUnion_le_card_mul S id r fun B hB ↦ (hsets B hB).2.1
      rw [hcard] at hb
      have hkr := (Nat.le_div_iff_mul_le hV).mp (show k ≤ (M-1)/finrank ℚ V by
        change k ≤ (M-1)/r
        omega)
      exact lt_of_le_of_lt (hb.trans hkr) (by omega)
    have hA : ∀ f ∈ V, f ≠ 0 → ∃ j ∈ A \ U, Irrational (L f j) := by
      intro f hf hne
      by_contra! hh
      apply (not_le_of_gt hU)
      refine (h f hf hne).trans (card_le_card ?_)
      intro j hj
      obtain ⟨hj,hjδ,hir⟩ := mem_filter.mp hj
      by_contra ho
      exact hh j (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hj,hjδ⟩,ho⟩) hir
    obtain ⟨B,hB,hb,hdet⟩ := select_block V (A \ U)
      (fun j hj ↦ (mem_Icc.mp (mem_filter.mp (mem_sdiff.mp hj).1).1).1) hA
    have hd : ∀ C ∈ S, Disjoint B C := by
      intro C hc
      exact disjoint_left.mpr fun j hj hjc ↦ (mem_sdiff.mp (hB hj)).2
        (mem_biUnion.mpr ⟨C,hc,hjc⟩)
    have hnew : B ∉ S := by
      intro hh
      obtain ⟨f,hf,hne⟩ := hv
      obtain ⟨j,hj,_⟩ := hdet f hf hne
      exact disjoint_left.mp (hd B hh) hj hj
    refine ⟨insert B S,by rw [card_insert_of_notMem hnew,hcard],?_,?_⟩
    · intro C hc
      rcases mem_insert.mp hc with rfl|hc
      · exact ⟨fun j hj ↦ (mem_sdiff.mp (hB hj)).1,hb,hdet⟩
      · exact hsets C hc
    · intro C hc E he hne
      rcases mem_insert.mp hc with rfl|hC <;> rcases mem_insert.mp he with rfl|hE
      · exact (hne rfl).elim
      · exact hd E hE
      · exact (hd C hC).symm
      · exact hdis C hC E hE hne

end PeriodicDirichlet
