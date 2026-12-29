module
public import Counts.Cube
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
@[expose] public section
noncomputable section
namespace Counts
open Finset
open scoped Classical

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

def factor (J : Face) := ∏ p ∈ J, p
def row (n : ℕ) (J : Face) := n / factor J
def sign (n : ℕ) : ℤ := (-1 : ℤ) ^ (Ω n)

variable {n : ℕ} {J K L : Face}

theorem factor_mono (h : K ⊆ L) : factor K ∣ factor L :=
  prod_dvd_prod_of_subset _ _ _ h

theorem factor_dvd (h : J ⊆ n.primeFactors) : factor J ∣ n :=
  (factor_mono h).trans n.prod_primeFactors_dvd

theorem row_dvd (h : J ⊆ n.primeFactors) : row n J ∣ n :=
  Nat.div_dvd_of_dvd (factor_dvd h)

theorem row_pos (hn : 0 < n) (h : J ⊆ n.primeFactors) : 0 < row n J :=
  Nat.pos_of_dvd_of_pos (row_dvd h) hn

theorem factor_recover (h : J ⊆ n.primeFactors) : (factor J).primeFactors = J :=
  Nat.primeFactors_prod fun _ hp ↦ (Nat.mem_primeFactors.mp (h hp)).1

theorem row_dvd_iff (hn : 0 < n) (hl : L ⊆ n.primeFactors) (hk : K ⊆ n.primeFactors) :
    row n L ∣ row n K ↔ K ⊆ L := by
  rw [row, row, Nat.div_dvd_div_iff_left hn (factor_dvd hl) (factor_dvd hk)]
  refine ⟨fun h ↦ ?_, factor_mono⟩
  have h' := Nat.primeFactors_mono h (Nat.pos_of_dvd_of_pos (factor_dvd hl) hn).ne'
  rwa [factor_recover hl, factor_recover hk] at h'

theorem row_inj (hn : 0 < n) (hl : L ⊆ n.primeFactors) (hk : K ⊆ n.primeFactors)
    (he : row n L = row n K) : L = K :=
  Subset.antisymm ((row_dvd_iff hn hk hl).mp (dvd_of_eq he.symm))
    ((row_dvd_iff hn hl hk).mp (dvd_of_eq he))

theorem omega_factor (hn : 0 < n) (hj : J ⊆ n.primeFactors) : Ω (factor J) = #J := by
  induction J using Finset.induction_on with
  | empty => simp [factor]
  | @insert p J hp ih =>
    obtain ⟨h, hJ⟩ := insert_subset_iff.mp hj
    have hpr := (Nat.mem_primeFactors.mp h).1
    have hf := (Nat.pos_of_dvd_of_pos (factor_dvd hJ) hn).ne'
    rw [show factor (insert p J) = p * factor J from prod_insert hp,
      cardFactors_mul hpr.ne_zero hf, cardFactors_apply_prime hpr,
      ih hJ, card_insert_of_notMem hp, add_comm]

theorem sign_row (hn : 0 < n) (hj : J ⊆ n.primeFactors) :
    sign (row n J) = sign n * (-1 : ℤ)^J.card := by
  have he : Ω n = Ω (row n J) + #J := by
    rw [← omega_factor hn hj, ← cardFactors_mul (row_pos hn hj).ne'
      (Nat.pos_of_dvd_of_pos (factor_dvd hj) hn).ne', row, Nat.div_mul_cancel (factor_dvd hj)]
  unfold sign
  rw [he, pow_add, mul_assoc, ← mul_pow]
  simp

private theorem split_pool (P : Face) :
    ∃ Q ⊆ P, #P ≤ 2 * #Q + 1 ∧ factor Q * factor Q ≤ factor P := by
  obtain ⟨S, hs, hc⟩ := exists_subset_card_eq (show #P / 2 ≤ #P from Nat.div_le_self _ _)
  have eq : factor (P \ S) * factor S = factor P := prod_sdiff hs
  have hsd := card_sdiff_of_subset hs
  rw [← eq]
  rcases le_total (factor S) (factor (P \ S)) with h | h
  · exact ⟨S, hs, by omega, Nat.mul_le_mul_right _ h⟩
  · exact ⟨P \ S, sdiff_subset, by omega, Nat.mul_le_mul_left _ h⟩

theorem pool (hn : 0 < n) (hj : J ⊆ n.primeFactors) (hc : #J ≤ 2) :
    ∃ Q : Face, Disjoint J Q ∧ #n.primeFactors ≤ 2 * #Q + 3 ∧
      ∀ L ⊆ J ∪ Q, L ⊆ n.primeFactors ∧ row n J ≤ row n L ^ 2 := by
  obtain ⟨Q, hq, hsize, hprod⟩ := split_pool (n.primeFactors \ J)
  rw [card_sdiff_of_subset hj] at hsize
  have hd : Disjoint J Q := disjoint_sdiff_self_right.mono_right hq
  have hu : J ∪ Q ⊆ n.primeFactors := union_subset hj (hq.trans sdiff_subset)
  refine ⟨Q, hd, by omega, fun L hl ↦ ⟨hl.trans hu, ?_⟩⟩
  have huq : row n (J ∪ Q) * factor Q = row n J := by
    have eq : factor (J ∪ Q) = factor J * factor Q := prod_union hd
    have hh := factor_dvd hu
    rw [eq, ← Nat.dvd_div_iff_mul_dvd (factor_dvd hj)] at hh
    rw [row, eq, ← Nat.div_div_eq_div_mul, Nat.div_mul_cancel hh, row]
  have hdv : factor (n.primeFactors \ J) ∣ row n J := by
    rw [row, Nat.dvd_div_iff_mul_dvd (factor_dvd hj), mul_comm,
      show factor (n.primeFactors \ J) * factor J = factor n.primeFactors from prod_sdiff hj]
    exact n.prod_primeFactors_dvd
  have hle : row n (J ∪ Q) ≤ row n L :=
    Nat.le_of_dvd (row_pos hn (hl.trans hu)) ((row_dvd_iff hn hu (hl.trans hu)).mpr hl)
  have hqle : factor Q ≤ row n (J ∪ Q) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_dvd_of_pos (factor_dvd (hq.trans sdiff_subset)) hn)
    rw [huq]
    exact hprod.trans (Nat.le_of_dvd (row_pos hn hj) hdv)
  rw [← huq, pow_two]
  exact Nat.mul_le_mul hle (hqle.trans hle)

end Counts
