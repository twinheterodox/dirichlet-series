module

public import ShiftedEvenBeta.Center

@[expose] public section

namespace ShiftedEvenBeta

open Polynomial Finset BetaCommon
noncomputable section

private theorem paired (f : ℕ → ℚ) (n : ℕ) :
    ∑ i ∈ range (2*n), f i = ∑ i ∈ range n, (f (2*i) + f (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ, ih, add_assoc]

/-- Averaging the evaluations at x and −x retains just the even coefficients. -/
theorem midpoint_expansion {P : ℚ[X]} {J : ℕ} (he : mirror P = P)
    (hd : P.natDegree < 2*(J+1)) (t : ℚ) :
    P.eval t = ∑ i ∈ range (J+1), (taylor (-1) P).coeff (2*i) * (t+1)^(2*i) := by
  let Q := taylor (-1) P
  let x := t+1
  have hd' : Q.natDegree < 2*(J+1) := by simpa only [Q, natDegree_taylor] using hd
  have hx : Q.eval x = P.eval t := by dsimp only [Q, x]; rw [taylor_eval]; ring_nf
  have hn : Q.eval (-x) = P.eval t := by
    dsimp only [Q, x]
    rw [taylor_eval, show -(t+1) + -1 = -2-t by ring, ← eval_mirror, he]
  have h (z : ℚ) : Q.eval z = ∑ i ∈ range (2*(J+1)), Q.coeff i * z^i := by
    conv_lhs => rw [Q.as_sum_range_C_mul_X_pow' hd']
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  apply mul_left_cancel₀ (by norm_num : (2 : ℚ) ≠ 0)
  rw [show 2 * P.eval t = Q.eval x + Q.eval (-x) by rw [hx, hn, two_mul]]
  rw [h, h, ← sum_add_distrib, paired, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [(even_two.mul_right i).neg_pow, (show Odd (2*i+1) from ⟨_, rfl⟩).neg_pow]
  dsimp only [Q, x]
  ring

theorem lift_symmetric {P : ℚ[X]} {E : ℕ} (he : mirror P = P) (hd : P.natDegree ≤ E) :
    ∃ D : ℕ, 0 < D ∧ ∃ z : Fin (E/2+1) → ℤ, lifted z 1 = C (D : ℚ) * P := by
  let q (j : Fin (E/2+1)) := (-1:ℚ)^j.val * (taylor (-1) P).coeff (2*j.val)
  obtain ⟨D, hD, z, hz⟩ := exists_commonDenominator q
  have hz' (j : Fin (E/2+1)) : (z j : ℚ) = D * q j := by exact_mod_cast hz j
  refine ⟨D, hD, z, ?_⟩
  apply eq_of_infinite_eval_eq
  apply Set.infinite_univ.mono
  intro t _
  change eval t _ = eval t _
  rw [lifted, eval_map, homogeneousMultiplier_eval, eval_mul, eval_C,
    midpoint_expansion (J := E/2) he (by omega) t, ← Fin.sum_univ_eq_sum_range, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [hz', q, Nat.cast_one, one_pow, mul_one]
  have hs : (-1:ℚ)^j.val * (-1:ℚ)^j.val = 1 := by
    rw [← pow_add, (show Even (j.val+j.val) from ⟨_,rfl⟩).neg_one_pow]
  calc
    _ = D * ((-1:ℚ)^j.val * (-1:ℚ)^j.val) * ((taylor (-1) P).coeff (2*j.val) * (t+1)^(2*j.val)) := by ring
    _ = _ := by rw [hs, mul_one]

end
end ShiftedEvenBeta
