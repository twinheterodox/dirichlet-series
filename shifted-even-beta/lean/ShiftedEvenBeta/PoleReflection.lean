module

public import ShiftedEvenBeta.Poles

@[expose] public section

namespace ShiftedEvenBeta

open Polynomial Finset BetaCommon

/-- Reflection of the pole grid reverses the index. -/
theorem polePoint_rev {n : ℕ} (i : Pole n) : polePoint i.rev = -2 * (n : ℚ) - polePoint i := by
  have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  unfold polePoint
  rw [Fin.val_rev, show n + 1 - (i.val + 1) = n - i.val by omega, Nat.cast_sub hi]
  ring

private theorem reflection_sign {n a j : ℕ} (hn : Odd n) (hj : j ≤ a) :
    (-1 : ℚ)^(a*n) * (-1 : ℚ)^j = (-1 : ℚ)^(a-j) := by
  have ha : Even (n+1) := by
    have hh := Nat.odd_iff.mp hn
    rw [Nat.even_iff]
    omega
  have hb : Even (a*n+j+(a-j)) := by
    rw [Nat.add_assoc, Nat.add_sub_of_le hj, ← Nat.mul_succ]
    exact ha.mul_left a
  let x := (-1 : ℚ)^(a*n) * (-1 : ℚ)^j
  let b := (-1 : ℚ)^(a-j)
  have hs : x * b = 1 := by dsimp [x, b]; rw [← pow_add, ← pow_add, hb.neg_one_pow]
  have ht : b * b = 1 := by dsimp [b]; rw [← pow_add]; exact (show Even (a-j+(a-j)) from ⟨_, rfl⟩).neg_one_pow
  change x = b
  calc
    x = x * (b * b) := by rw [ht, mul_one]
    _ = b := by rw [← mul_assoc, hs, one_mul]

theorem Expands.reflect {a n : ℕ} (hn : Odd n) {P : Polynomial ℚ}
    {c : Pole n → Fin a → ℚ} (hc : Expands P c) :
    Expands (P.comp (C (-2*(n:ℚ)) - X))
      (fun i j ↦ (-1 : ℚ)^(a-(j:ℕ)) * c i.rev j) := by
  let T : Polynomial ℚ := C (-2*(n:ℚ)) - X
  let g := T.compRingHom
  have hx (i : Pole n) : g (X - C (polePoint i)) = -(X - C (polePoint i.rev)) := by
    change (X - C (polePoint i)).comp T = _
    rw [sub_comp, X_comp, C_comp, polePoint_rev, map_sub]
    dsimp only [T]
    abel
  have hC (z : ℚ) : g (C z) = C z := C_comp
  let F (i : Pole n) : Polynomial ℚ := X - C (polePoint i)
  let d (i : Pole n) (j : Fin a) := (-1 : ℚ)^(a-(j:ℕ)) * c i.rev j
  have hpow (i : Pole n) (j : ℕ) : g (F i ^ j) = ((-1 : Polynomial ℚ)^j) * F i.rev ^ j := by
    rw [map_pow, show g (F i) = -F i.rev from hx i,
      show -F i.rev = (-1 : Polynomial ℚ) * F i.rev from (neg_one_mul _).symm, mul_pow]
  have H (i : Pole n) : g (otherPoleFactors polePoint a i) =
      (-1 : Polynomial ℚ)^(a*n) * otherPoleFactors polePoint a i.rev := by
    change g (∏ l ∈ univ.erase i, F l ^ a) = _
    simp only [map_prod, hpow, prod_mul_distrib, prod_const, ← pow_mul, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, Nat.add_sub_cancel]
    congr 1
    change (∏ l ∈ univ.erase i, F l.rev ^ a) = ∏ l ∈ univ.erase i.rev, F l ^ a
    apply prod_equiv (Fin.revPerm (n := n+1))
    · intro k
      simp only [mem_erase, mem_univ, and_true, Fin.revPerm_apply]
      exact not_congr (Fin.revPerm (n := n+1)).injective.eq_iff.symm
    · intro k _
      rfl
  change P = _ at hc
  let G (i : Pole n) := otherPoleFactors polePoint a i * ∑ j : Fin a, d i j • F i ^ (j : ℕ)
  change g P = ∑ i, G i
  calc
    g P = ∑ i, g (otherPoleFactors polePoint a i * ∑ j : Fin a, c i j • F i ^ (j : ℕ)) := by
      rw [hc, map_sum]
    _ = ∑ i : Pole n, G (Fin.revPerm i) := by
      apply sum_congr rfl
      intro i _
      simp only [G, Fin.revPerm_apply]
      rw [map_mul, map_sum, H, mul_sum, mul_sum]
      apply sum_congr rfl
      intro j _
      simp only [d, Fin.rev_rev, smul_eq_C_mul, map_mul, hC, hpow]
      have he : (-1 : Polynomial ℚ) ^ (a*n) * (-1 : Polynomial ℚ) ^ (j:ℕ) =
          C ((-1 : ℚ) ^ (a - (j:ℕ))) := by
        have hh := congrArg C (reflection_sign hn j.isLt.le)
        simpa only [map_mul, map_pow, map_neg, map_one] using hh
      calc
        _ = otherPoleFactors polePoint a i.rev * (C (c i j) *
            (((-1 : Polynomial ℚ)^(a*n) * (-1 : Polynomial ℚ)^(j:ℕ)) * F i.rev^(j:ℕ))) := by ac_rfl
        _ = _ := by rw [he]; ac_rfl
    _ = _ := Equiv.sum_comp (Fin.revPerm (n := n+1)) G

/-- The reflected partial-fraction array is the original one. -/
theorem poleExpansion_reflect {B m a n : ℕ} (hB : 0 < B) (hm : Odd m) (hn : Odd n) {W : Polynomial ℚ}
    (hw : ∀ t : ℚ, W.eval (-2*(n:ℚ)-t) = W.eval t)
    {c : Pole n → Fin a → ℚ} (hc : IsPoleExpansion B m a n W c) :
    ∀ i j, c i.rev j = -((-1 : ℚ)^(a-(j:ℕ)) * c i j) := by
  let T : Polynomial ℚ := C (-2*(n:ℚ)) - X
  let g := T.compRingHom
  let P := weightedNumerator B m a n W
  have hP : g P = -P := by
    apply eq_of_infinite_eval_eq
    apply Set.infinite_univ.mono
    intro t _
    change (P.comp T).eval t = (-P).eval t
    rw [eval_comp, show T.eval t = (-2:ℚ)*(n:ℚ)-t by simp [T]]
    simp only [P, weightedNumerator, eval_mul, eval_C, eval_neg, eval_pow]
    rw [hw, numerator_reflect hB hn, hm.neg_pow]
    ring
  have hd := Expands.reflect hn hc
  change Expands (g P) _ at hd
  rw [hP] at hd
  have hd' : Expands P (fun i j ↦ -((-1 : ℚ)^(a-(j:ℕ)) * c i.rev j)) := by
    simp only [Expands, neg_smul, sum_neg_distrib, mul_neg]
    apply neg_injective
    rw [neg_neg]
    exact hd
  intro i j
  have h := congrFun (congrFun (Expands.unique hc hd') i.rev) j
  simpa only [Fin.rev_rev] using h

theorem sign_rev {n : ℕ} (hn : Odd n) (i : Pole n) :
    (-1 : ℚ)^i.rev.val = -(-1 : ℚ)^i.val := by
  have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  rw [Fin.val_rev, show n + 1 - (i.val + 1) = n - i.val by omega]
  apply mul_right_cancel₀ (pow_ne_zero i.val (show (-1 : ℚ) ≠ 0 by norm_num))
  rw [← pow_add, Nat.sub_add_cancel hi, hn.neg_one_pow, neg_mul, ← pow_add,
    (show Even (i.val+i.val) from ⟨_, rfl⟩).neg_one_pow]

theorem poleExpansion_sum_odd_zero {B m a n : ℕ} (hB : 0 < B) (hm : Odd m)
    (hn : Odd n) {W : Polynomial ℚ} (hw : ∀ t : ℚ, W.eval (-2*(n:ℚ)-t) = W.eval t)
    {c : Pole n → Fin a → ℚ} (hc : IsPoleExpansion B m a n W c) (j : Fin a)
    (hj : Odd (a-j.val)) : ∑ i, (-1 : ℚ)^i.val * c i j = 0 := by
  have he := Equiv.sum_comp (Fin.revPerm (n := n+1)) (fun i ↦ (-1 : ℚ)^i.val * c i j)
  simp only [Fin.revPerm_apply, poleExpansion_reflect hB hm hn hw hc, sign_rev hn, hj.neg_one_pow,
    one_mul, neg_neg, neg_mul, sum_neg_distrib] at he
  linarith

end ShiftedEvenBeta
