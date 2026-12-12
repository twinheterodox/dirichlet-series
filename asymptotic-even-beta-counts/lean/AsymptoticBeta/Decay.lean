module

public import AsymptoticBeta.Uniform
public import AsymptoticBeta.Window

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Real

theorem absorb_constants {m n s : ℕ} {L : ℝ} (hs : 0 < s) (hm : m ≤ n*s)
    (hl : 0 ≤ L) (hu : L ≤ n) :
    (m:ℝ)*L*n^2 ≤ exp (4*n*s) := by
  have hn : (n:ℝ) ≤ exp (n*s) :=
    (le_mul_of_one_le_right (by positivity) (show (1:ℝ) ≤ s by exact_mod_cast hs)).trans
      (by linarith [add_one_le_exp ((n:ℝ)*s)])
  have hm' : (m:ℝ) ≤ exp (n*s) :=
    (by exact_mod_cast hm : (m:ℝ) ≤ (n:ℝ)*s).trans
      (by linarith [add_one_le_exp ((n:ℝ)*s)])
  calc
    _ ≤ exp (n*s) * exp (n*s) * exp ((n:ℝ)*s)^2 := by
      have := hu.trans hn
      gcongr
    _ = _ := by rw [sq,← exp_add,← exp_add]; ring_nf

theorem decay {m n s A e : ℕ} {L H C : ℝ}
    (hn : 0 < n) (hs : 0 < s) (ha : 0 < A) (hm : m ≤ n*s)
    (hl : 0 ≤ L) (hu : L ≤ n) (hh : 0 < H) (hc : H < C)
    (he : ((s:ℝ) - H - 2*C)*n ≤ e)
    (hr : log A + 100*s + (s - H - 2*C) * log (H/C) < 0) :
    m * uniform n s A L < (C/H)^e := by
  have hc' := hh.trans hc
  have hd : log (H/C) = -log (C/H) := by rw [← log_inv, inv_div]
  have hp : 0 < log (C/H) := log_pos ((one_lt_div hh).mpr hc)
  calc
    _ = (m*L*n^2) * (A:ℝ)^n * exp (20*n*s) := by unfold uniform;ring
    _ ≤ exp (4*n*s) * (A:ℝ)^n * exp (20*n*s) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (absorb_constants hs hm hl hu) (by positivity)) (by positivity)
    _ < _ := by
      rw [← Real.log_lt_log_iff (by positivity) (by positivity),
        log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
        log_pow,log_exp,log_exp,log_pow]
      rw [hd] at hr
      apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right he hp.le)
      nlinarith [mul_neg_of_pos_of_neg (Nat.cast_pos (α := ℝ) |>.mpr hn) hr]

end AsymptoticBeta
