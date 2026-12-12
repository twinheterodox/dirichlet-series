module

public import ShiftedEvenBeta.DerivativeBound
public import Mathlib.NumberTheory.LSeries.WeakPNT

@[expose] public section

namespace ShiftedEvenBeta

open Finset Real BetaCommon Filter
open scoped Topology

noncomputable def logG (B m a : ℕ) (u : ℝ) :=
  log ((normalizer B:ℝ)^m) + 5*((m * oddTotientSum B : ℕ) : ℝ)*log (u+10)
    + a * log (4/27)

theorem log_clearing_limit (s : ℕ) :
    Tendsto (fun n : ℕ ↦ log (clearing s n : ℝ) / n) atTop (𝓝 (s:ℝ)) := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (log 2)
  have hf := (ht.add Nat.tendsto_log_lcmUpto_div_atTop).const_mul (s : ℝ)
  simp only [zero_add, mul_one] at hf
  refine hf.congr (fun n ↦ ?_)
  have h : (0:ℝ) < n.lcmUpto := by exact_mod_cast Nat.lcmUpto_pos n
  unfold clearing
  push_cast
  rw [log_pow, log_mul (by norm_num) h.ne']
  ring

theorem eventual_cleared_bound {s : ℕ} {G : ℝ} (hG : G + (s:ℝ) < 0) (c d : ℝ) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ᶠ n : ℕ in atTop,
      log (clearing s n : ℝ) + (n:ℝ)*G + c*log ((n:ℝ)+1) + d ≤ (n:ℝ)*log q := by
  obtain ⟨A, hA, hA'⟩ := exists_between (show G < -(s:ℝ) by linarith)
  obtain ⟨T, hT, hT'⟩ := exists_between (show (s:ℝ) < -A by linarith)
  refine ⟨exp (T+A), exp_pos _, exp_lt_one_iff.mpr (by linarith), ?_⟩
  filter_upwards [eventual_poly_lt_geometric (c := c) (d := d) hA,
    (log_clearing_limit s).eventually_le_const hT, eventually_gt_atTop (0:ℕ)] with n h₁ h₂ hn
  have hh := (div_le_iff₀ (Nat.cast_pos.mpr hn : (0:ℝ) < n)).mp h₂
  rw [log_exp]
  linarith only [h₁, hh]

private theorem log_error {b n : ℕ} {t : ℝ} (hn : 0 < n) (hb : 0 < b)
    (ht : 1 / (2*(b:ℝ)) ≤ t) :
    log (t+5*n) - log t ≤ log (1+10*(b:ℝ)) + log n := by
  have hbp : (0:ℝ) < b := Nat.cast_pos.mpr hb
  have htp : 0 < t := (one_div_pos.mpr (by positivity)).trans_le ht
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hbt := (div_le_iff₀ (by positivity : (0:ℝ) < 2*b)).mp ht
  rw [← log_div (by positivity) htp.ne', ← log_mul (by positivity) (by positivity)]
  apply log_le_log (by positivity)
  apply (div_le_iff₀ htp).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hbt (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left hn' htp.le]

theorem tail_bound {B m a b J : ℕ} {u e : ℝ} (hm : Odd m) (hB : 0 < B)
    (hdeg : 5 * (m * oddTotientSum B) < a) (hu : 0 < u) (he : Real.exp 1 < e)
    (hf : saddle m B a u < 1) (hU : rate m B a (normalizer B) e u < 1)
    (hb : 0 < b) (hJ : 2*J ≤ weightDegree B m) (z : Fin (J+1) → ℤ) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ c,
      IsPoleExpansion B m a n (lifted z n) c → ∀ y : ℚ, 4 * (n:ℚ) + 1/b ≤ y →
      (clearing (a+m-1) n : ℝ) * |(valueAt m c y : ℝ)| * (y:ℝ)^2 ≤ q^n := by
  let D : ℝ := ↑(m * oddTotientSum B : ℕ)
  let k : ℝ := ↑(m-1 : ℕ)
  let R : ℝ := derivativeSize B m a b J
  let C : ℝ := weightSize z
  have hG : logG B m a u + ((a+m-1:ℕ):ℝ) < 0 := log_rate_bound hm hu he hU
  have hR : 0 < R := by unfold R derivativeSize; positivity
  have hC : 0 < C := Rat.cast_pos.mpr (weightSize_pos z)
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hA : 0 ≤ (a:ℝ) - 5*D := by
    apply sub_nonneg.mpr
    have hh := (Nat.cast_le (α := ℝ)).mpr hdeg.le
    rwa [Nat.cast_mul, Nat.cast_ofNat] at hh
  have hmD := Nat.mul_pos hm.pos (hB.trans_le (count_le_grid B))
  have hE : 2*(J:ℝ)+2 ≤ a := by
    have hd : weightDegree B m ≤ m * oddTotientSum B := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    exact_mod_cast (show 2*J+2 ≤ a by omega)
  obtain ⟨q, hq, hq', hqN⟩ := eventual_cleared_bound hG
    ((a:ℝ) - 5*D + D + k) ((a:ℝ) - 5*D + D*log (1+10*(b:ℝ)) + log C + k*log R)
  refine ⟨q, hq, hq', ?_⟩
  filter_upwards [hqN, eventually_gt_atTop (0:ℕ)] with n hN hn
  intro c hc y hy
  have hbp : (0:ℝ) < b := Nat.cast_pos.mpr hb
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hy₁ : 4 * (n:ℝ) + 1/b ≤ y := by
    simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_div, Rat.cast_natCast, Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr hy
  have hy₀ : 4 * (n:ℝ) < y := by linarith only [hy₁, one_div_pos.mpr hbp]
  have hy' : (1:ℝ) ≤ y := by linarith
  have hyp : (0:ℝ) < y := zero_lt_one.trans_le hy'
  let t : ℝ := (y:ℝ)/2 - 2*n
  have ht : 1/(2*(b:ℝ)) ≤ t := by
    rw [show 1/(2*(b:ℝ)) = (1/b)/2 by ring]
    unfold t
    linarith only [hy₁]
  have ht₀ : 0 < t := (one_div_pos.mpr (by positivity)).trans_le ht
  have hbase : (0:ℝ) < baseValue B m a n y :=
    Rat.cast_pos.mpr (baseValue_pos (by exact_mod_cast hy₀))
  have hδ : (0:ℝ) < clearing (a+m-1) n := Nat.cast_pos.mpr (clearing_pos _ _)
  have hV : |(valueAt m c y : ℝ)| ≤ C * (y:ℝ)^(2*J) * (baseValue B m a n y:ℝ) *
      (R*((n:ℝ)+1))^(m-1) := by
    unfold C R
    exact_mod_cast valueAt_bound hm hb hc hy (by exact_mod_cast hy')
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV hδ.le) (sq_nonneg _))
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_mul hδ.ne' (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) hbase.ne',
    log_mul hC.ne' (by positivity), log_pow, log_pow, log_mul hR.ne' (by positivity),
    log_pow, log_pow, Nat.cast_mul, Nat.cast_ofNat]
  have h := base_log_le (B := B) hn hdeg ht₀ (by unfold t; ring : (y:ℝ) = 2*(t+2*n))
  have h1 := mul_le_mul_of_nonneg_left
    (shiftProfile_bound hm hB hdeg hu hf ((normalizer B:ℝ)^m) (div_pos ht₀ hn₀)) hn₀.le
  have h2 := mul_le_mul_of_nonneg_left (log_error hn hb ht) hD
  have h3 := mul_le_mul_of_nonneg_right hE (log_nonneg hy')
  have h4 := mul_le_mul_of_nonneg_left
    (log_le_log hn₀ (by linarith : (n:ℝ) ≤ n+1)) (add_nonneg hA hD)
  dsimp only [D, k, logG] at hN h2 h4
  dsimp only at h
  linear_combination h + h1 + h2 + h3 + h4 + hN

end ShiftedEvenBeta
