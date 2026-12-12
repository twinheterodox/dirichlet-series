module

public import UniformBeta.Multiplier
public import UniformBeta.Size

@[expose] public section
noncomputable section
namespace UniformBeta
open FifteenBeta (H poles coefficient_bridge expansion_exists)
open Finset BetaIrr BetaIrr.Fifteen BetaIrr.Fifteen.Arith
open BetaIrr.PFData (Bq)
open PoweredBeta (Pole polePoint order piece correction rowConstant rho derived valueAt)
variable {q : ℕ}

def multiplier (q u d : ℕ) : ℚ := (D (d-1)^q * (extra (d-1) : ℚ)^(2*u-2*q)) * gridScale (d-1) q u

theorem multiplier_pos (q u d : ℕ) : 0 < multiplier q u d := by
  unfold multiplier gridScale
  have := D_pos (d-1)
  have := extra_pos (d-1)
  positivity

theorem weight_eq (m u : ℕ) (hq : 0 < q) (k : Pole (nOf m)) (j : Fin (31*q)) :
    gridScale m q u * derived (2*u+1) (poles hq (m+1)) k j =
      weight m q u k.val j * 2 ^ order (2*u+1) j := by
  unfold derived gridScale weight
  rw [Nat.add_sub_cancel, show order (2*u+1) j = 31*q-j.val + 2*u from rfl, pow_add]
  calc
    _ = (2^(H m*q) * poles hq (m+1) k j) * 2^(2*u) *
        (((31*q-j.val+2*u-1).choose (2*u) : ℕ):ℚ) := by ring
    _ = _ := by rw [coefficient_bridge]; ring

theorem constant_eq (m u : ℕ) (hq : 0 < q) :
    gridScale m q u * rowConstant (2*u+1) 1 (poles hq (m+1)) =
      correction (nOf m) (weight m q u) (order (2*u+1)) := by
  rw [rowConstant, mul_neg, mul_sum, correction, ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine sum_congr rfl fun k _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [Nat.cast_one, one_pow, mul_one, Bq]
  erw [← mul_assoc, mul_left_comm, weight_eq]

theorem piece_zero (m u : ℕ) (hq : 0 < q) (hu : 2*u < 3*q) (l : ℕ) (hl : l ∈ Icc 1 (nOf m)) :
    ∑ k ∈ range (nOf m+1), piece (weight m q u) (order (2*u+1)) l k = 0 := by
  rw [mem_Icc] at hl
  have hz : valueAt (2*u+1) (poles hq (m+1)) (-(2*((l-1:ℕ):ℚ)+1)) = 0 :=
    correction_zero hu (expansion_exists (d := m+1) hq (le_refl 1)).choose_spec
      (show l-1 < nOf m by omega)
  rw [← Fin.sum_univ_eq_sum_range, ← mul_zero (gridScale m q u), ← hz, valueAt, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [piece, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  have hx : -(2*((l-1:ℕ):ℚ)+1) - polePoint k = 2 * ((k.val:ℚ)-l+1/2) := by
    rw [polePoint, Nat.cast_sub hl.1, Nat.cast_one]; ring
  erw [hx, mul_div_assoc', weight_eq, mul_pow, mul_comm (2^_), mul_div_mul_right _ _
    (show (2:ℚ)^order (2*u+1) j ≠ 0 by positivity)]
  exact (div_eq_mul_inv _ _).symm

theorem integral_constant (hq : 0 < q) (u : ℕ) (hu : 2*u < 3*q) (hqu : q ≤ u) (d : ℕ) (hd : 0 < d) :
    ∃ z : ℤ, (z:ℚ) = multiplier q u d * rowConstant (2*u+1) 1 (poles hq d) := by
  cases d with
  | zero => omega
  | succ m =>
    rw [multiplier, Nat.add_sub_cancel, mul_assoc, constant_eq]
    exact clear_correction m q u hqu (piece_zero m u hq hu)

theorem integral_coeff (hq : 0 < q) (u : ℕ) (hqu : q ≤ u) (d : ℕ) (hd : 0 < d) (r : ℕ) (_ : r ∈ targets q u) :
    ∃ z : ℤ, (z:ℚ) = multiplier q u d * rho (2*u+1) (poles hq d) (2*r) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [multiplier, Nat.succ_sub_one, rho]
  split
  · rename_i h
    let j : Fin (31*q) := ⟨_,h.1⟩
    have hZ (k : Pole (nOf m)) := clear_weight m q u hqu k.val (Nat.le_of_lt_succ k.isLt) j
    choose z hz using hZ
    refine ⟨∑ k, (-1:ℤ)^k.val * z k, ?_⟩
    rw [Int.cast_sum, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, hz]
    rw [mul_left_comm ((D m ^ q * (extra m : ℚ)^(2*u-2*q)) * gridScale m q u) ((-1:ℚ)^k.val), mul_assoc (D m ^ q * (extra m : ℚ)^(2*u-2*q))]
    exact congrArg (fun x ↦ (-1:ℚ)^k.val * ((D m ^ q * (extra m : ℚ)^(2*u-2*q)) * x)) (weight_eq m u hq k j).symm
  · exact ⟨0, by simp⟩

end UniformBeta
