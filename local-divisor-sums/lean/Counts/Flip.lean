module
public import Counts.Interpolate
@[expose] public section
noncomputable section
namespace Counts
open Finset
open scoped Classical

def ordinary : Set ℕ := {d | d ≠ 0 ∧ sign d = 1}
def flipAt (S : Set ℕ) : Set ℕ := {d | d ≠ 0 ∧ (d ∈ S ↔ sign d ≠ 1)}

def value (c : ℕ → ℕ) (u : ℕ) : ℤ := count ordinary u + sign u * c u

def table (c : ℕ → ℕ) (u : ℕ) : ℕ := (value c u).toNat

theorem sign_cases (d : ℕ) : sign d = 1 ∨ sign d = -1 := by
  unfold sign
  exact neg_one_pow_eq_or ℤ _

private theorem difference (S : Set ℕ) {d : ℕ} (hd : d ≠ 0) :
    (if d ∈ flipAt S then (1 : ℤ) else 0) - (if d ∈ ordinary then (1 : ℤ) else 0) =
    if d ∈ S then -sign d else 0 := by
  rcases sign_cases d with h | h <;> by_cases hs : d ∈ S <;> simp [flipAt, ordinary, hd, h, hs]

private theorem count_sum (S : Set ℕ) (u : ℕ) :
    (count S u : ℤ) = ∑ d ∈ u.divisors, if d ∈ S then (1 : ℤ) else 0 := by
  rw [← sum_filter]
  simp [count]

theorem count_change (S : Set ℕ) {u : ℕ} (hu : 0 < u) (D : Finset ℕ)
    (hs : ∀ d, ∀ _ : d ∣ u, d ∈ S ↔ d ∈ D) :
    (count (flipAt S) u : ℤ) - count ordinary u = ∑ d ∈ D, if d ∣ u then -sign d else 0 := by
  have eq : {d ∈ u.divisors | d ∈ S} = {d ∈ D | d ∣ u} := by
    ext d
    simp only [mem_filter, Nat.mem_divisors]
    exact ⟨fun ⟨⟨h, _⟩, e⟩ ↦ ⟨(hs d h).mp e, h⟩, fun ⟨e, h⟩ ↦ ⟨⟨h, hu.ne'⟩, (hs d h).mpr e⟩⟩
  rw [count_sum, count_sum, ← sum_sub_distrib, ← sum_filter, ← eq, sum_filter]
  exact sum_congr rfl fun d hd ↦ difference S (Nat.pos_of_mem_divisors hd).ne'

theorem local_value {n : ℕ} (hn : 0 < n) {c : ℕ → ℕ} {M : Family}
    (hm : ∀ L ∈ M, L ⊆ n.primeFactors)
    (he : ∀ K ∈ queries n, effect M K = -((-1 : ℤ) ^ K.card) * c (row n K))
    {S : Set ℕ} (hs : ∀ d, ∀ _ : d ∣ n, d ∈ S ↔ d ∈ M.image (row n))
    {K : Face} (hk : K ∈ queries n) :
    (count (flipAt S) (row n K) : ℤ) = value c (row n K) := by
  have hK := (mem_queries.mp hk).1
  have hi : Set.InjOn (row n) ↑M := fun _ hl _ hj e ↦ row_inj hn (hm _ hl) (hm _ hj) e
  have hs' : ∀ d, ∀ _ : d ∣ row n K, d ∈ S ↔ d ∈ M.image (row n) :=
    fun d hd ↦ hs d (hd.trans (row_dvd hK))
  have h := count_change S (row_pos hn hK) _ hs'
  rw [sum_image hi] at h
  have eq : (count (flipAt S) (row n K) : ℤ) - count ordinary (row n K) =
      -sign n * effect M K := by
    rw [h, effect, mul_sum]
    refine sum_congr rfl fun L hl ↦ ?_
    simp only [row_dvd_iff hn (hm L hl) hK, sign_row hn (hm L hl)]
    split <;> ring
  rw [he K hk] at eq
  rw [value, sign_row hn hK]
  linarith

end Counts
