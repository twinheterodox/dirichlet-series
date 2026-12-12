module

public import ShiftedEvenBeta.Profile
public import ShiftedEvenBeta.OddGrid

@[expose] public section

namespace ShiftedEvenBeta

open Finset Real BetaCommon Polynomial

noncomputable def baseValue (B m a n : ℕ) (y : ℚ) : ℚ :=
  normalization B m a n * ((numerator B n).eval y)^m / (denominator a n).eval y

theorem num_pos {B n : ℕ} {y : ℚ} (hy : 4 * (n:ℚ) < y) :
    0 < (numerator B n).eval y := by
  simp only [numerator, eval_prod, eval_add, eval_X, eval_C]
  refine prod_pos fun d _ ↦ prod_pos fun v _ ↦ prod_pos fun j _ ↦ ?_
  linarith only [hy, show 0 ≤ 2*(j:ℚ) + (v:ℚ)/d by positivity]

theorem den_pos {a n : ℕ} {y : ℚ} (hy : 0 < y) :
    0 < (denominator a n).eval y := by
  simp only [denominator, eval_prod, eval_pow, eval_add, eval_X, eval_C]
  exact prod_pos fun _ _ ↦ by positivity

theorem normalization_pos (B m a n : ℕ) : 0 < normalization B m a n := by
  have := normalizer_pos B
  unfold normalization
  positivity

theorem baseValue_pos {B m a n : ℕ} {y : ℚ} (hy : 4*(n:ℚ) < y) :
    0 < baseValue B m a n y :=
  div_pos (mul_pos (normalization_pos ..) (pow_pos (num_pos hy) _)) (den_pos (by linarith))

private theorem log_num_le (B n : ℕ) {y : ℚ} {t : ℝ} (ht : 0 < t)
    (hy : (y:ℝ) = 2*(t+2*n)) :
    log (((numerator B n).eval y : ℚ) : ℝ) ≤ (oddTotientSum B:ℝ) *
      (5*n*log 2 + ((t+5*n)*log (t+5*n) - t*log t - 5*n) + (log (t+5*n) - log t)) := by
  let H := 5*n*log 2 + ((t+5*n)*log (t+5*n) - t*log t - 5*n) + (log (t+5*n) - log t)
  let f (d v j : ℕ) := 2 * (t + j + (v:ℝ)/d/2)
  have he : (((numerator B n).eval y : ℚ) : ℝ) =
      ∏ d ∈ denominators B, ∏ v ∈ classes d, ∏ j ∈ range (5*n), f d v j := by
    simp only [numerator, eval_prod, eval_add, eval_X, eval_C, Rat.cast_prod, Rat.cast_mul,
      Rat.cast_div, Rat.cast_add, Rat.cast_sub, Rat.cast_ofNat, Rat.cast_natCast, hy]
    refine prod_congr rfl fun d _ ↦ prod_congr rfl fun v _ ↦ prod_congr rfl fun j _ ↦ ?_
    dsimp [f]
    ring
  have hf (d v j : ℕ) : 0 < f d v j := by unfold f; positivity
  rw [he, log_prod (fun d _ ↦ (prod_pos fun v _ ↦ prod_pos fun j _ ↦ hf d v j).ne')]
  change _ ≤ ((∑ d ∈ denominators B, d.totient : ℕ):ℝ) * H
  rw [Nat.cast_sum, sum_mul]
  apply sum_le_sum
  intro d hd
  have ho := (mem_denominators.mp hd).1
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr ho.pos
  rw [log_prod (fun v _ ↦ (prod_pos fun j _ ↦ hf d v j).ne'),
    ← classes_card ho, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro v hv
  have hv' : (v : ℝ) < 2*d := by exact_mod_cast (mem_classes.mp hv).1
  have hθ : (v:ℝ)/d/2 ≤ 1 := by
    rw [div_le_iff₀ (by norm_num), div_le_iff₀ hd']
    linarith
  have h := (log_grid_bounds ht (by positivity : 0 ≤ (v:ℝ)/d/2) hθ (5*n)).2
  rw [log_prod (fun j _ ↦ (hf d v j).ne')]
  have hlog (j : ℕ) : log (f d v j) = log 2 + log (t+j+(v:ℝ)/d/2) :=
    log_mul (by norm_num) (by positivity)
  simp only [hlog, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  push_cast at h ⊢
  unfold H
  linarith only [h]

private theorem log_den_ge (a n : ℕ) {y : ℚ} {t : ℝ} (ht : 0 < t)
    (hy : (y:ℝ) = 2*(t+2*n)) :
    (a:ℝ) * (log y + n*log 2 +
      ((t+3*n)*log (t+3*n) - (t+2*n)*log (t+2*n) - n)) ≤
        log (((denominator a n).eval y : ℚ) : ℝ) := by
  have hy' : (0:ℝ) < y := by rw [hy]; positivity
  simp only [denominator, eval_prod, eval_pow, eval_add, eval_X, eval_C, Rat.cast_prod,
    Rat.cast_pow, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
  rw [log_prod (fun _ _ ↦ by positivity)]
  simp only [log_pow, ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  let s := t + 2*n
  have hs : 0 < s := by unfold s; positivity
  have hm : MonotoneOn log (Set.Icc s (s+(n:ℝ))) :=
    strictMonoOn_log.monotoneOn.mono (fun _ h ↦ hs.trans_le h.1)
  have h := hm.integral_le_sum
  rw [integral_log] at h
  have he (j : ℕ) : log ((y:ℝ) + 2*↑(j+1)) = log 2 + log (s + ↑(j+1)) := by
    rw [← log_mul (by norm_num) (by positivity), hy]
    unfold s
    ring_nf
  rw [sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, add_zero, he, sum_add_distrib, sum_const, card_range,
    nsmul_eq_mul]
  rw [show t+3*n = s + n by unfold s; ring]
  change log y + n*log 2 + ((s+n)*log (s+n) - s*log s - n) ≤ _
  linarith only [h]

/-- A uniform estimate on the entire positive tail. The initial factor
of the pole product gives the extra power needed for summability. -/
theorem base_log_le {B m a n : ℕ} (hn : 0 < n) (hdeg : 5 * (m * oddTotientSum B) < a)
    {y : ℚ} {t : ℝ} (ht : 0 < t) (hy : (y:ℝ) = 2*(t+2*n)) :
    let D : ℝ := ↑(m * oddTotientSum B : ℕ)
    log (baseValue B m a n y : ℝ) ≤
      n * shiftProfile ((normalizer B:ℝ)^m) D a (t/n) +
        (a - 5*D)*(log n+1) + D*(log (t+5*n) - log t) - a * log y := by
  let D : ℝ := ↑(m * oddTotientSum B : ℕ)
  let x := t/(n:ℝ)
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hx : 0 < x := div_pos ht hn'
  have ht' : t = n*x := by unfold x; field_simp
  have hyq : 4*(n:ℚ) < y := by
    have hh : 4*(n:ℝ) < y := by rw [hy]; linarith
    exact_mod_cast hh
  have hp : (0:ℝ) < (normalization B m a n:ℝ) := by exact_mod_cast normalization_pos B m a n
  have hn₁ : (0:ℝ) < (((numerator B n).eval y : ℚ) : ℝ) := by
    exact_mod_cast num_pos hyq
  have hn₂ : (0:ℝ) < (((denominator a n).eval y : ℚ) : ℝ) := by
    exact_mod_cast den_pos (by linarith : 0 < y)
  have hK := normalizer_pos B
  have hnorm : log (normalization B m a n : ℝ) =
      (a:ℝ)*n*log 2 + n*log ((normalizer B:ℝ)^m) + (a - 5*D)*log (n.factorial:ℝ) := by
    unfold normalization
    push_cast
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_pow, log_pow, log_pow, Nat.cast_sub hdeg.le]
    unfold D
    push_cast
    ring
  have hD : 5*D ≤ a := by
    have hh := Nat.cast_le (α := ℝ) |>.mpr hdeg.le
    rwa [Nat.cast_mul, Nat.cast_ofNat] at hh
  have hfac := Real.sum_log_le (x := (n:ℝ)) (by exact_mod_cast hn)
  rw [Nat.floor_natCast, sum_log_eq_log_factorial] at hfac
  have hfac' := mul_le_mul_of_nonneg_left hfac (sub_nonneg.mpr hD)
  have hh (r : ℝ) (hr : 0 ≤ r) :
      (t+r*n)*log (t+r*n) = n*((x+r)*log (x+r)) + n*(x+r)*log n := by
    rw [show t+r*n = n*(x+r) by rw [ht']; ring, log_mul hn'.ne' (by positivity)]
    ring
  have htlog : t*log t = n*(x*log x) + n*x*log n := by
    simpa using hh 0 le_rfl
  have hnum := mul_le_mul_of_nonneg_left (log_num_le B n ht hy) (Nat.cast_nonneg (α := ℝ) m)
  have hden := log_den_ge a n ht hy
  rw [← mul_assoc, ← Nat.cast_mul, hh 5 (by norm_num), htlog] at hnum
  rw [hh 3 (by norm_num), hh 2 (by norm_num)] at hden
  dsimp only
  rw [baseValue, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, log_div (by positivity) hn₂.ne',
    log_mul hp.ne' (by positivity), log_pow, hnorm]
  unfold shiftProfile
  dsimp only [D, x] at *
  linear_combination hnum + hden + hfac'

end ShiftedEvenBeta
