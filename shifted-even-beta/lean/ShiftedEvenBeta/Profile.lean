module

public import ShiftedEvenBeta.Criterion
public import BetaCommon.LogProducts

@[expose] public section

namespace ShiftedEvenBeta

open Real BetaCommon

/-- Here x is the excess above 4n divided by 2n. In these coordinates
both the numerator and denominator products have unit spacing. -/
noncomputable def shiftProfile (K D S x : ℝ) :=
  log K + 5*D*log 2 + D*((x+5)*log (x+5) - x*log x) -
    S*((x+3)*log (x+3) - (x+2)*log (x+2))

theorem shiftProfile_eq (K D S : ℝ) {x : ℝ} (hx : 0 < x) :
    shiftProfile K D S x = profile K (D/4) 8 S (4*x) + 5*D*(log 2 - log 4) := by
  unfold shiftProfile profile
  rw [show 4*x+(2*8+4) = 4*(x+5) by ring, show 4*x+8+4 = 4*(x+3) by ring,
    show 4*x+8 = 4*(x+2) by ring, log_mul (by norm_num : (4:ℝ) ≠ 0) (by positivity),
    log_mul (by norm_num : (4:ℝ) ≠ 0) hx.ne', log_mul (by norm_num : (4:ℝ) ≠ 0) (by positivity),
    log_mul (by norm_num : (4:ℝ) ≠ 0) (by positivity)]
  ring

private theorem ratio_eight : logRatio 8 0 / 4 + log 4 = log (4/27) := by
  unfold logRatio
  norm_num
  rw [log_div (by norm_num) (by norm_num), show (8:ℝ) = 2^3 by norm_num,
    show (12:ℝ) = 2^2*3 by norm_num, show (27:ℝ) = 3^3 by norm_num,
    log_mul (by norm_num) (by norm_num), log_pow, log_pow, log_pow]
  push_cast
  ring

theorem shiftProfile_bound {m B a : ℕ} {u : ℝ}
    (hm : Odd m) (hB : 0 < B) (hdeg : 5 * (m * oddTotientSum B) < a)
    (hu : 0 < u) (hf : saddle m B a u < 1) (K : ℝ)
    {x : ℝ} (hx : 0 < x) :
    shiftProfile K (m * oddTotientSum B : ℕ) a x ≤
      log K + 5*((m * oddTotientSum B : ℕ) : ℝ)*log (u+10) + a * log (4/27) := by
  let D : ℝ := ↑(m * oddTotientSum B : ℕ)
  have hD : 0 < D := Nat.cast_pos.mpr (Nat.mul_pos hm.pos (hB.trans_le (count_le_grid B)))
  have hA : D / 4 * (2 * 8 + 4) < a := by
    have ht : (5:ℝ)*D < a := by unfold D; exact_mod_cast hdeg
    linarith
  have hs : profileSlope (D/4) 8 a (2*u) < 0 := by
    have h := (log_neg_iff (show 0 < saddle m B a u by unfold saddle; positivity)).mpr hf
    rw [saddle, log_mul (by positivity) (by positivity), log_pow, log_pow,
      log_div (by positivity) hu.ne', log_div (by positivity) (by positivity)] at h
    unfold profileSlope
    rw [show 2*u+(2*8+4) = 2*(u+10) by ring, show 2*u+8+4 = 2*(u+6) by ring,
      show 2*u+8 = 2*(u+4) by ring]
    have htwo (t : ℝ) (h : 0 < t) : log (2*t) = log 2 + log t := log_mul (by norm_num) h.ne'
    rw [htwo (u+10) (by positivity), htwo u hu, htwo (u+6) (by positivity), htwo (u+4) (by positivity)]
    dsimp only [D]
    linarith only [h]
  obtain ⟨y, hy, hyu, hz, hmax⟩ := profile_maximum (K := K) (by positivity) (by norm_num)
    hA (by positivity) hs
  have hcrit : profile K (D/4) 8 a y =
      log K + 5*D*log (y+(2*8+4)) + (a:ℝ)/4*logRatio 8 y + (a:ℝ)*log 4 := by
    have H := congrArg (fun t : ℝ ↦ t * y / 4) hz
    unfold profileSlope at H
    unfold profile logRatio
    linarith only [H]
  have h1 := mul_le_mul_of_nonneg_left
    (log_le_log (by positivity : 0 < y + (2*8+4)) (by linarith : y+(2*8+4) ≤ 2*(u+10)))
    (by positivity : 0 ≤ 5*D)
  rw [log_mul (by norm_num) (by positivity)] at h1
  have h2 := mul_le_mul_of_nonneg_left
    (logRatio_antitone (show (0:ℝ) < 8 by norm_num) (show (0:ℝ) ∈ Set.Ici 0 from le_rfl)
      hy.le hy.le) (show (0:ℝ) ≤ (a:ℝ)/4 by positivity)
  have h3 := hmax (4*x) (by positivity)
  rw [hcrit] at h3
  rw [shiftProfile_eq _ _ _ hx, ← ratio_eight, show log 4 = 2 * log 2 by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow, Nat.cast_ofNat]] at *
  dsimp only [D] at h1 h3
  linear_combination h3 + h1 + h2

theorem log_rate_bound {m B a : ℕ} {u e : ℝ}
    (hm : Odd m) (hu : 0 < u) (he : Real.exp 1 < e)
    (hU : rate m B a (normalizer B) e u < 1) :
    log ((normalizer B:ℝ)^m) + 5*((m * oddTotientSum B : ℕ) : ℝ)*log (u+10)
      + a * log (4/27) + ((a + m - 1 : ℕ) : ℝ) < 0 := by
  have he₀ := (exp_pos _).trans he
  have hK := normalizer_pos B
  have hh := (log_neg_iff (show 0 < rate m B a (normalizer B) e u by unfold rate; positivity)).mpr hU
  rw [rate, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow e, log_pow (u+10), log_pow (4*e/27),
    show 4*e/27 = (4/27)*e by ring, log_mul (by norm_num) he₀.ne', Nat.cast_mul, Nat.cast_ofNat] at hh
  have he' := (lt_log_iff_exp_lt he₀).mpr he
  have h1 := mul_le_mul_of_nonneg_left he'.le (Nat.cast_nonneg (α := ℝ) (m-1))
  have h2 := mul_le_mul_of_nonneg_left he'.le (Nat.cast_nonneg (α := ℝ) a)
  rw [show a + m - 1 = a + (m - 1) by have := hm.pos; omega, Nat.cast_add]
  linarith only [hh, h1, h2]

end ShiftedEvenBeta
