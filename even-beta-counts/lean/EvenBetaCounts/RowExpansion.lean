module

public import EvenBetaCounts.Rows

@[expose] public section

namespace EvenBetaCounts

open Polynomial Finset

/-- Reflection of the pole grid reverses the index. -/
theorem polePoint_rev {n : ℕ} (i : Pole n) : polePoint i.rev = -4 * (n : ℚ) - polePoint i := by
  have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  unfold polePoint
  rw [Fin.val_rev, show n + 1 - (i.val + 1) = n - i.val by omega, Nat.cast_sub hi]
  ring

private theorem reflection_sign {n S j : ℕ} (hn : Odd n) (hj : j ≤ S) :
    (-1 : ℚ)^(S*n) * (-1 : ℚ)^j = (-1 : ℚ)^(S-j) := by
  have ha : Even (n+1) := by
    have hh := Nat.odd_iff.mp hn
    rw [Nat.even_iff]
    omega
  have hb : Even (S*n+j+(S-j)) := by
    rw [Nat.add_assoc, Nat.add_sub_of_le hj, ← Nat.mul_succ]
    exact ha.mul_left S
  let a := (-1 : ℚ)^(S*n) * (-1 : ℚ)^j
  let b := (-1 : ℚ)^(S-j)
  have hs : a * b = 1 := by dsimp [a, b]; rw [← pow_add, ← pow_add, hb.neg_one_pow]
  have ht : b * b = 1 := by dsimp [b]; rw [← pow_add]; exact (show Even (S-j+(S-j)) from ⟨_, rfl⟩).neg_one_pow
  change a = b
  calc
    a = a * (b * b) := by rw [ht, mul_one]
    _ = b := by rw [← mul_assoc, hs, one_mul]

/-- The reflected partial-fraction array is the original one. -/
theorem poleExpansion_reflect {B r S n : ℕ} (hn : Odd n) {W : Polynomial ℚ}
    (hw : ∀ t : ℚ, W.eval (-4*(n:ℚ)-t) = -W.eval t)
    {c : Pole n → Fin S → ℚ} (hc : IsPoleExpansion B r S n W c) :
    ∀ i j, c i.rev j = (-1 : ℚ)^(S-(j:ℕ)) * c i j := by
  let T : Polynomial ℚ := C (-4*(n:ℚ)) - X
  let g := T.compRingHom
  let P := weightedNumerator B r S n W
  have hP : g P = P := by
    apply eq_of_infinite_eval_eq
    apply Set.infinite_univ.mono
    intro t _
    change (P.comp T).eval t = P.eval t
    rw [eval_comp, show T.eval t = (-4:ℚ)*(n:ℚ)-t by simp [T]]
    simp only [P, weightedNumerator, eval_mul, eval_C]
    rw [hw, numerator_reflect]
    ring
  have hx (i : Pole n) : g (X - C (polePoint i)) = -(X - C (polePoint i.rev)) := by
    change (X - C (polePoint i)).comp T = _
    rw [sub_comp, X_comp, C_comp, polePoint_rev, map_sub]
    dsimp only [T]
    abel
  have hC (z : ℚ) : g (C z) = C z := C_comp
  let F (i : Pole n) : Polynomial ℚ := X - C (polePoint i)
  let d (i : Pole n) (j : Fin S) := (-1 : ℚ)^(S-(j:ℕ)) * c i.rev j
  have hpow (i : Pole n) (j : ℕ) : g (F i ^ j) = ((-1 : Polynomial ℚ)^j) * F i.rev ^ j := by
    rw [map_pow, show g (F i) = -F i.rev from hx i,
      show -F i.rev = (-1 : Polynomial ℚ) * F i.rev from (neg_one_mul _).symm, mul_pow]
  have H (i : Pole n) : g (otherPoleFactors polePoint S i) =
      (-1 : Polynomial ℚ)^(S*n) * otherPoleFactors polePoint S i.rev := by
    change g (∏ l ∈ univ.erase i, F l ^ S) = _
    simp only [map_prod, hpow, prod_mul_distrib, prod_const, ← pow_mul, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, Nat.add_sub_cancel]
    congr 1
    change (∏ l ∈ univ.erase i, F l.rev ^ S) = ∏ l ∈ univ.erase i.rev, F l ^ S
    apply prod_equiv (Fin.revPerm (n := n+1))
    · intro k
      simp only [mem_erase, mem_univ, and_true, Fin.revPerm_apply]
      exact not_congr (Fin.revPerm (n := n+1)).injective.eq_iff.symm
    · intro k _
      rfl
  have hd : IsPoleExpansion B r S n W d := by
    change P = _ at hc ⊢
    let G (i : Pole n) := otherPoleFactors polePoint S i * ∑ j : Fin S, d i j • F i ^ (j : ℕ)
    change P = ∑ i, G i
    calc
      P = g P := hP.symm
      _ = ∑ i, g (otherPoleFactors polePoint S i * ∑ j : Fin S, c i j • F i ^ (j : ℕ)) := by
        rw [hc, map_sum]
      _ = ∑ i : Pole n, G (Fin.revPerm i) := by
        apply sum_congr rfl
        intro i _
        simp only [G, Fin.revPerm_apply]
        rw [map_mul, map_sum, H, mul_sum, mul_sum]
        apply sum_congr rfl
        intro j _
        simp only [d, Fin.rev_rev, smul_eq_C_mul, map_mul, hC, hpow]
        have he : (-1 : Polynomial ℚ) ^ (S*n) * (-1 : Polynomial ℚ) ^ (j:ℕ) =
            C ((-1 : ℚ) ^ (S - (j:ℕ))) := by
          have hh := congrArg C (reflection_sign hn j.isLt.le)
          simpa only [map_mul, map_pow, map_neg, map_one] using hh
        calc
          _ = otherPoleFactors polePoint S i.rev * (C (c i j) *
              (((-1 : Polynomial ℚ)^(S*n) * (-1 : Polynomial ℚ)^(j:ℕ)) * F i.rev^(j:ℕ))) := by ac_rfl
          _ = _ := by rw [he]; ac_rfl
      _ = _ := Equiv.sum_comp (Fin.revPerm (n := n+1)) G
  intro i j
  have h := congrFun (congrFun (poleExpansion_unique hc hd) i.rev) j
  simpa only [d, Fin.rev_rev] using h

/-- The total coefficient of every odd pole order vanishes. -/
theorem poleExpansion_sum_odd_zero {B r S n : ℕ} (hn : Odd n) {W : Polynomial ℚ}
    (hw : ∀ t : ℚ, W.eval (-4*(n:ℚ)-t) = -W.eval t)
    {c : Pole n → Fin S → ℚ} (hc : IsPoleExpansion B r S n W c) (j : Fin S)
    (hj : Odd (S-(j:ℕ))) : ∑ i, c i j = 0 := by
  have he := Equiv.sum_comp (Fin.revPerm (n := n+1)) (fun i ↦ c i j)
  simp only [Fin.revPerm_apply, poleExpansion_reflect hn hw hc, hj.neg_one_pow, neg_one_mul,
    sum_neg_distrib] at he
  linarith

end EvenBetaCounts
