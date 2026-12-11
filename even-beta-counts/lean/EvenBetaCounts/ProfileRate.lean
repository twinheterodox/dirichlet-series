module

public import EvenBetaCounts.Profile

@[expose] public section

namespace EvenBetaCounts

open Real Set

private noncomputable def logRatio (r x : ℝ) : ℝ := r * log (x+r) - (r+4) * log (x+r+4)

private theorem logRatio_antitone {r : ℝ} (hr : 0 < r) :
    AntitoneOn (logRatio r) (Ici 0) := by
  have hd (x : ℝ) (hx : 0 ≤ x) :
      HasDerivAt (logRatio r) (-4*x / ((x+r)*(x+r+4))) x := by
    have h₁ : 0 < x+r := by linarith
    have h₂ : 0 < x+r+4 := by linarith
    have A := (((hasDerivAt_id x).add_const r).log h₁.ne').const_mul r
    have C := ((((hasDerivAt_id x).add_const r).add_const 4).log h₂.ne').const_mul (r+4)
    apply (A.fun_sub C).congr_deriv
    change r*(1/(x+r))-(r+4)*(1/(x+r+4)) = _
    field_simp
    ring
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x ↦ -4*x / ((x+r)*(x+r+4)))
    (convex_Ici _) (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) ?_ ?_
  · intro x hx
    rw [interior_Ici] at hx
    exact (hd x hx.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact div_nonpos_of_nonpos_of_nonneg (by have := mem_Ioi.mp hx; linarith)
      (by have := mem_Ioi.mp hx; positivity)

/-- The two numerical tests give a strict bound for the entire limiting
profile, not just for its value at the supplied upper bound on the maximum. -/
theorem exp_profile_mul_exp_lt_one {B r S : ℕ} {u : ℝ} (hB : 0 < B) (hr : 0 < r)
    (hS : (2*r+4)*totientSum B < S) (hu : 0 < u)
    (hf : saddleTest B r S u < 1) (hU : rateTest B r S u < 1) :
    ∃ G : ℝ, 0 < G ∧ G * exp 1 ^ S < 1 ∧
      ∀ x : ℝ, 0 < x → exp (profile (normalizer B (2*r+4)) (totientSum B) r S x) ≤ G := by
  let K : ℝ := normalizer B (2*r+4)
  let D : ℝ := totientSum B
  let R : ℝ := r
  let N : ℝ := S
  let L : ℝ := 2*R+4
  have hKr : 0 < K := Nat.cast_pos.mpr (normalizer_pos B _)
  have hDr : 0 < D := Nat.cast_pos.mpr (hB.trans_le (self_le_totientSum B))
  have hRr : 0 < R := Nat.cast_pos.mpr hr
  have hNr : 0 < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hS)
  have hLr : 0 < L := by dsimp [L]; positivity
  have hdeg : D * (2*R+4) < N := by
    dsimp only [D, R, N]
    have h := (Nat.cast_lt (α := ℝ)).mpr hS
    push_cast at h
    simpa only [mul_comm] using h
  have hlogf : profileSlope D R N u < 0 := by
    have h := (log_neg_iff (show 0 < saddleTest B r S u by unfold saddleTest; positivity)).mpr hf
    unfold saddleTest at h
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow,
      log_div (by positivity) hu.ne', log_div (by positivity) (by positivity)] at h
    dsimp only [profileSlope, D, R, N]
    push_cast at h
    linarith only [h]
  obtain ⟨x₀, hx₀, hxu, hz, hmax⟩ := profile_maximum (K := K) hDr hRr hdeg hu hlogf
  refine ⟨exp (profile K D R N x₀), exp_pos _, ?_, fun x hx ↦ exp_le_exp.mpr (hmax x hx)⟩
  have hcrit : profile K D R N x₀ =
      log K + D*log (x₀+L)*L + N/4*logRatio R x₀ + N*log 4 := by
    have H := congrArg (fun a : ℝ ↦ a * x₀ / 4) hz
    dsimp only [profileSlope, L] at H
    unfold profile logRatio
    dsimp only [L]
    linarith only [H]
  have hu' : 0 < u + L := by positivity
  have hx' : 0 < x₀ + L := by positivity
  have h₁ := mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left (log_lt_log hx' (by linarith : x₀+L < u+L)) hDr) hLr
  have h₂ := mul_le_mul_of_nonneg_left
    (logRatio_antitone hRr (show (0 : ℝ) ∈ Ici 0 from le_rfl) hx₀.le hx₀.le)
    (show 0 ≤ N/4 by positivity)
  have hlogU : log (rateTest B r S u) =
      4*(log K + D*log (u+L)*L + N/4*logRatio R 0 + N*log 4 + N*log (68/25)) := by
    have hK0 : (normalizer B (2*r+4) : ℝ) ≠ 0 := hKr.ne'
    unfold rateTest
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, log_pow]
    rw [show log ((68/25 : ℝ)*4) = log (68/25) + log 4 by rw [log_mul (by norm_num) (by norm_num)]]
    rw [show log ((r : ℝ)^r / ((r+4 : ℕ) : ℝ)^(r+4)) =
      (r : ℝ)*log r - ((r+4 : ℕ) : ℝ)*log ((r+4 : ℕ) : ℝ) by
        rw [log_div (by positivity) (by positivity), log_pow, log_pow]]
    dsimp only [K, D, R, N, L, logRatio]
    push_cast
    simp only [zero_add]
    rw [add_comm (2 * (r : ℝ) + 4) u]
    ring
  have hneg : log (rateTest B r S u) < 0 :=
    (log_neg_iff (show 0 < rateTest B r S u by unfold rateTest; positivity)).mpr hU
  have hE : 1 < log (68/25 : ℝ) :=
    (lt_log_iff_exp_lt (by norm_num)).mpr (exp_one_lt_d9.trans (by norm_num))
  have h₃ := mul_lt_mul_of_pos_left hE hNr
  have hgoal : profile K D R N x₀ + N < 0 := by
    rw [hcrit]
    linarith only [h₁, h₂, hlogU, hneg, h₃]
  rw [← exp_nat_mul, mul_one, ← exp_add, ← exp_zero]
  exact exp_lt_exp.mpr hgoal

end EvenBetaCounts
