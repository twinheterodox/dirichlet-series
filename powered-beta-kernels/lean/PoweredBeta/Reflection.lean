module

public import BetaCommon.LocalCoefficients
public import PoweredBeta.Basic

@[expose] public section

namespace PoweredBeta

open Finset BetaCommon Polynomial

abbrev Pole (n : ℕ) := Fin (n+1)

def polePoint {n : ℕ} (i : Pole n) : ℚ := -2 * (i.val : ℚ)

theorem polePoint_injective (n : ℕ) : Function.Injective (polePoint (n := n)) := by
  intro i j h
  apply Fin.ext
  apply Nat.cast_injective (R := ℚ)
  dsimp [polePoint] at h
  linarith

def Expands {a n : ℕ} (P : Polynomial ℚ) (c : Pole n → Fin a → ℚ) : Prop :=
  P = ∑ i, otherPoleFactors polePoint a i * ∑ j, c i j • (X - C (polePoint i)) ^ (j : ℕ)

theorem Expands.unique {a n : ℕ} {W : Polynomial ℚ} {c d : Pole n → Fin a → ℚ}
    (hc : Expands W c) (hd : Expands W d) : c = d := by
  funext i j
  obtain ⟨u, hu, hcj⟩ := local_coeff_of_partial_fractions _ (polePoint_injective n) _ _ hc i
  obtain ⟨v, hv, hdj⟩ := local_coeff_of_partial_fractions _ (polePoint_injective n) _ _ hd i
  have huv : u = v := Units.ext (hu.symm.trans hv)
  subst v
  exact (hcj j).symm.trans (hdj j)

/-- Reflection of the pole grid reverses the index. -/
theorem polePoint_rev {n : ℕ} (i : Pole n) : polePoint i.rev = -2 * (n : ℚ) - polePoint i := by
  have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  unfold polePoint
  rw [Fin.val_rev, show n + 1 - (i.val + 1) = n - i.val by omega, Nat.cast_sub hi]
  ring

theorem Expands.reflect {a n : ℕ} (hn : Even n) {P : Polynomial ℚ}
    {c : Pole n → Fin a → ℚ} (hc : Expands P c) :
    Expands (P.comp (C (-2*(n:ℚ)) - X))
      (fun i j ↦ (-1 : ℚ)^j.val * c i.rev j) := by
  let T : Polynomial ℚ := C (-2*(n:ℚ)) - X
  let g := T.compRingHom
  have hx (i : Pole n) : g (X - C (polePoint i)) = -(X - C (polePoint i.rev)) := by
    change (X - C (polePoint i)).comp T = _
    rw [sub_comp, X_comp, C_comp, polePoint_rev, map_sub]
    dsimp only [T]
    abel
  have hC (z : ℚ) : g (C z) = C z := C_comp
  let F (i : Pole n) : Polynomial ℚ := X - C (polePoint i)
  let d (i : Pole n) (j : Fin a) := (-1 : ℚ)^j.val * c i.rev j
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
          C ((-1 : ℚ) ^ j.val) := by
        rw [(hn.mul_left a).neg_one_pow, one_mul, map_pow, map_neg, map_one]
      calc
        _ = otherPoleFactors polePoint a i.rev * (C (c i j) *
            (((-1 : Polynomial ℚ)^(a*n) * (-1 : Polynomial ℚ)^(j:ℕ)) * F i.rev^(j:ℕ))) := by ac_rfl
        _ = _ := by rw [he]; ac_rfl
    _ = _ := Equiv.sum_comp (Fin.revPerm (n := n+1)) G


/-- With an even number of intervals the pole signs agree at reflected
addresses. The denominator picks up the sign of its nominal order. -/
theorem odd_cancel {a n : ℕ} (hn : Even n) {P : Polynomial ℚ}
    {c : Pole n → Fin a → ℚ} (hc : Expands P c)
    (hP : P.comp (C (-2*(n:ℚ)) - X) = C ((-1 : ℚ)^a) * P)
    (j : Fin a) (hj : Odd (a-j.val)) : ∑ i, (-1 : ℚ)^i.val * c i j = 0 := by
  have hr := Expands.reflect hn hc
  rw [hP] at hr
  have hm : Expands (C ((-1 : ℚ)^a) * P) (fun i j ↦ (-1 : ℚ)^a * c i j) := by
    change P = _ at hc
    unfold Expands
    rw [hc, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_left_comm, mul_sum]
    exact congrArg (fun z ↦ otherPoleFactors polePoint a i * z)
      (sum_congr rfl fun k _ ↦ by rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, mul_assoc])
  have href (i : Pole n) : c i.rev j = -c i j := by
    have he := congrFun (congrFun (Expands.unique hr hm) i) j
    have hp : (-1 : ℚ)^a = (-1 : ℚ)^j.val * (-1) := by
      calc
        _ = (-1 : ℚ)^j.val * (-1)^(a-j.val) := by rw [← pow_add, Nat.add_sub_of_le j.isLt.le]
        _ = _ := by rw [hj.neg_one_pow]
    rw [hp, mul_assoc, neg_one_mul] at he
    exact mul_left_cancel₀ (by simp) he
  have hs (i : Pole n) : (-1 : ℚ)^i.rev.val = (-1 : ℚ)^i.val := by
    have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
    rw [Fin.val_rev, show n + 1 - (i.val + 1) = n - i.val by omega]
    apply mul_right_cancel₀ (pow_ne_zero i.val (show (-1 : ℚ) ≠ 0 by norm_num))
    rw [← pow_add, Nat.sub_add_cancel hi, hn.neg_one_pow, ← pow_add,
      (show Even (i.val+i.val) from ⟨_, rfl⟩).neg_one_pow]
  have he := Equiv.sum_comp (Fin.revPerm (n := n+1)) (fun i ↦ (-1 : ℚ)^i.val * c i j)
  simp only [Fin.revPerm_apply, href, hs, mul_neg, sum_neg_distrib] at he
  linarith

end PoweredBeta
