module
public import Counts.Flip
@[expose] public section
noncomputable section
namespace Counts
open Finset
open scoped Classical

theorem empty_query (n : ℕ) : ∅ ∈ queries n := mem_queries.mpr (by simp)
@[simp] theorem row_empty (n : ℕ) : row n ∅ = n := by simp [row, factor]

theorem fits_of_queries {n : ℕ} (hn : 0 < n) {F : ℕ → ℕ} {A : Set ℕ}
    (h : ∀ K ∈ queries n, count A (row n K) = F (row n K)) : fits F A 2 n := by
  refine ⟨by simpa using h _ (empty_query n), fun _ p hp hd ↦ ?_, fun _ p q hp hq he hd ↦ ?_⟩
  · have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, hn.ne'⟩
    simpa [row, factor] using h {p} (mem_queries.mpr (by simp [hmem]))
  · have hmem : p ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, (dvd_mul_right p q).trans hd, hn.ne'⟩
    have hmem' : q ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq, (dvd_mul_left q p).trans hd, hn.ne'⟩
    simpa [row, factor, he] using h {p,q} (mem_queries.mpr (⟨insert_subset_iff.mpr ⟨hmem, singleton_subset_iff.mpr hmem'⟩, by simp [he]⟩))

private theorem separate {i j n d W : ℕ} (hi : i ≤ W) (hj : j ≤ W) (hd : W < d)
    (h : d ∣ n+i) (h' : d ∣ n+j) : i = j := by
  rcases lt_trichotomy i j with hlt | e | hlt
  · have hh : d ∣ j-i := by simpa [Nat.add_sub_add_left] using Nat.dvd_sub h' h
    have := Nat.le_of_dvd (by omega : 0 < j-i) hh
    omega
  · exact e
  · have hh : d ∣ i-j := by simpa [Nat.add_sub_add_left] using Nat.dvd_sub h h'
    have := Nat.le_of_dvd (by omega : 0 < i-j) hh
    omega

/-- A single choice for the entire window, including all simultaneous deletions. -/
theorem window {c : ℕ → ℕ} (hc : allowed c) {n W : ℕ} (hn : 0 < n)
    (hw : ∀ j ≤ W, largeRows (n+j) W) :
    ∃ A : Set ℕ, 0 ∉ A ∧ ∀ j ≤ W, fits (table c) A 2 (n+j) := by
  choose M hM he using fun j hj ↦ interpolate (Nat.add_pos_left hn j) (hw j hj) hc
  let S : Set ℕ := {d | ∃ (i : ℕ) (hi : i ≤ W), d ∈ (M i hi).image (row (n+i))}
  refine ⟨flipAt S, by simp [flipAt], fun j hj ↦ fits_of_queries (Nat.add_pos_left hn j)
    (fun K hk ↦ ?_)⟩
  have hs : ∀ d, ∀ _ : d ∣ n+j, d ∈ S ↔ d ∈ (M j hj).image (row (n+j)) := by
    intro d hd
    refine ⟨?_, fun h ↦ ⟨j, hj, h⟩⟩
    rintro ⟨i, hi, h⟩
    obtain ⟨L, hl, rfl⟩ := mem_image.mp h
    obtain ⟨hL, hlarge⟩ := hM i hi L hl
    have hij := separate hi hj hlarge (row_dvd hL) hd
    subst i
    exact mem_image_of_mem _ hl
  have hv := local_value (Nat.add_pos_left hn j) (fun L hl ↦ (hM j hj L hl).1)
    (he j hj) hs hk
  rw [table, ← hv, Int.toNat_natCast]

theorem table_eq {c : ℕ → ℕ} (hc : allowed c) {n : ℕ} (hn : 0 < n) :
    (table c n : ℤ) = value c n := by
  have hw : largeRows n 0 := fun J hj ↦ by
    simpa using row_pos hn (mem_queries.mp hj).1
  obtain ⟨M, hm, he⟩ := interpolate hn hw hc
  have h := local_value hn (fun L hl ↦ (hm L hl).1) he
    (S := ↑(M.image (row n))) (fun _ _ ↦ Iff.rfl) (empty_query n)
  rw [row_empty] at h
  rw [table, ← h, Int.toNat_natCast]

theorem matches_zero {c : ℕ → ℕ} {u : ℕ} (h : c u = 0) :
    count ordinary u = table c u := by simp [table, value, h]

end Counts
