module

public import AsymptoticBeta.Evaluate
public import AsymptoticBeta.Coefficients

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Polynomial Finset BetaCommon
variable {s n : ℕ}

abbrev Table (n s : ℕ) := Pole n → Fin s → ℚ

def ord (j : Fin s) := s - j.val

theorem ord_pos (j : Fin s) : 0 < ord j := Nat.sub_pos_of_lt j.isLt

def value (c : Table n s) (t : ℚ) := ∑ i, ∑ j, c i j / (t + i.val) ^ ord j
def paired (c : Table n s) : Table n s :=
  fun i j ↦ c i j + (-1 : ℚ) ^ ord j * c i.rev j

def integralTable (c : Table n s) : Prop := ∀ i j, ∃ z : ℤ,
  (z:ℚ) = (n.lcmUpto:ℚ) ^ j.val * c i j

theorem paired_integral {c : Table n s} (hc : integralTable c) : integralTable (paired c) := by
  intro i j
  obtain ⟨a,ha⟩ := hc i j
  obtain ⟨b,hb⟩ := hc i.rev j
  refine ⟨a + (-1:ℤ)^ord j * b,?_⟩
  rw [Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,ha,hb,paired]
  ring

theorem paired_odd (c : Table n s) (j : Fin s) (hj : Odd (ord j)) :
    ∑ i, paired c i j = 0 := by
  have he := Equiv.sum_comp (Fin.revPerm (n := n+1)) (fun i ↦ c i j)
  simp only [Fin.revPerm_apply] at he
  simp only [paired,hj.neg_one_pow,neg_one_mul,sum_add_distrib,sum_neg_distrib,he,add_neg_cancel]

theorem paired_value (c : Table n s) (t : ℚ) :
    value (paired c) t = value c t + value c (-(n:ℚ)-t) := by
  have h := Equiv.sum_comp (Fin.revPerm (n := n+1))
    (fun i : Pole n ↦ ∑ j, c i j / (-(n:ℚ)-t + i.val)^ord j)
  simp only [Fin.revPerm_apply] at h
  unfold value
  rw [← h,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  have he : -(n:ℚ)-t+i.rev.val = -(t+i.val) := by
    rw [Fin.val_rev,show n+1-(i.val+1) = n-i.val by omega,Nat.cast_sub hi]
    ring
  rw [paired,he,neg_pow (t+i.val),add_div,div_eq_mul_inv (c i.rev j),mul_inv,
    ← inv_pow,inv_neg,inv_one]
  ring

theorem value_eq {c : Table n s} {P : ℚ[X]} (hc : Expands P c)
    (t : ℚ) (ht : ∀ i : Pole n, t+i.val ≠ 0) :
    value c t = P.eval t / (poleDen s n).eval t := by
  have he := hc.eval t (by simpa [polePoint] using ht)
  simpa [value,ord,polePoint,Rat.castHom_rat,eval₂_id] using he.symm

end AsymptoticBeta
