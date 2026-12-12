module

public import PeriodicDirichlet.Harmonic

@[expose] public section
noncomputable section
namespace PeriodicDirichlet
open Finset AsymptoticBeta BetaCommon
variable {n s : ℕ} {T : Finset ℚ} (δ : ℕ)

def symPair (δ : ℕ) (c : Table n s) : Table n s :=
  fun i j ↦ c i j + (-1 : ℚ) ^ δ * (-1 : ℚ) ^ ord j * c i.rev j

theorem symPair_integral {c : Table n s} (hc : integralTable c) : integralTable (symPair δ c) := by
  intro i j
  obtain ⟨a,ha⟩ := hc i j
  obtain ⟨b,hb⟩ := hc i.rev j
  refine ⟨a + (-1:ℤ)^δ * (-1:ℤ)^ord j * b,?_⟩
  rw [Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_pow,Int.cast_pow,Int.cast_neg,Int.cast_one,ha,hb,symPair]
  ring

theorem symPair_value (c : Table n s) (t : ℚ) :
    value (symPair δ c) t = value c t + (-1:ℚ)^δ * value c (-(n:ℚ)-t) := by
  have h := Equiv.sum_comp (Fin.revPerm (n := n+1))
    (fun i : Pole n ↦ ∑ j, c i j / (-(n:ℚ)-t + i.val)^ord j)
  simp only [Fin.revPerm_apply] at h
  unfold value
  rw [← h,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  have he : -(n:ℚ)-t+i.rev.val = -(t+i.val) := by
    rw [Fin.val_rev,show n+1-(i.val+1) = n-i.val by omega,Nat.cast_sub hi]
    ring
  rw [symPair,he,neg_pow (t+i.val),add_div,div_eq_mul_inv (c i.rev j),mul_inv,
    ← inv_pow,inv_neg,inv_one]
  ring

theorem symPair_zero {c : Table n s} (hc : zeros T c)
    (hr : ∀ t ∈ T, 1-t ∈ T) : zeros T (symPair δ c) := by
  intro t hm i l hl
  rw [symPair_value,hc t hm i l hl,zero_add]
  let j : Pole n := ⟨n,by omega⟩
  have he : -(n:ℚ)-(l+t-i.val) = ((i.val-l-1:ℕ):ℚ)+(1-t)-j.val := by
    rw [Nat.cast_sub (by omega : 1 ≤ i.val-l),Nat.cast_sub hl.le,Nat.cast_one]
    change -(n:ℚ)-(l+t-i.val) = _ + _ - (n:ℚ)
    ring
  rw [he]
  rw [hc _ (hr _ hm) j _ (by change i.val-l-1 < n;omega),mul_zero]


theorem pair_sum (c : Table n s) (j : Fin s) :
    ∑ i, symPair δ c i j = (1 + (-1:ℚ)^δ * (-1:ℚ)^ord j) * ∑ i, c i j := by
  have he := Equiv.sum_comp (Fin.revPerm (n := n+1)) (fun i ↦ c i j)
  simp only [Fin.revPerm_apply] at he
  simp only [symPair,sum_add_distrib,← mul_sum,he,add_mul,one_mul]

theorem pair_vanish (hδ : δ ≤ 1) (c : Table n s) (j : Fin s) (hj : ord j % 2 ≠ δ) :
    ∑ i, symPair δ c i j = 0 := by
  have ho : Odd (δ + ord j) := Nat.odd_iff.mpr (by omega)
  rw [pair_sum,← pow_add,ho.neg_one_pow,add_neg_cancel,zero_mul]

end PeriodicDirichlet
