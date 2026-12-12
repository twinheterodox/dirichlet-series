module

/- Adapted for the fifteen-value parameters from telaviv/beta-irrationality v1.0
   (Apache-2.0). See the attribution and license in krisman-beta/lean. -/
public import BetaIrrational.Size.Discrete

@[expose] public section


namespace BetaIrr.Fifteen.Size

open Real Finset
open BetaIrr.Size (F F_tangent F_scale sum_log_int_le sum_log_half_ge)

/-- Per block: the denominator run is at least its continuum value. -/
lemma block_run_ge (K : ℕ) (hK : 1 ≤ K) (t : ℝ) (ht : 72 * (K : ℝ) + 1 ≤ t) (d : ℕ)
    (hd : d ≤ 48) :
    (96 * (K : ℝ)) * (F (t / (96 * K) + 1 - (d : ℝ) / 96) - F (t / (96 * K) + (d : ℝ) / 96)) +
      (96 * (K : ℝ)) * (1 - 2 * ((d : ℝ) / 96)) * (Real.log (96 * K) - 1) +
      (Real.log t - Real.log 2) ≤
    ∑ k ∈ Icc (d * K) (96 * K - d * K), Real.log (t + (k : ℝ) + 1 / 2) := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hd9 : (d : ℝ) ≤ 48 := by exact_mod_cast hd
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hnpos : (0 : ℝ) < 96 * K := by positivity
  have hle : 2 * d * K ≤ 96 * K := by nlinarith
  have hIcc : 96 * K - d * K = d * K + (96 * K - 2 * d * K) := by
    have h6 : 2 * d * K = 2 * (d * K) := by ring
    rw [h6] at hle
    rw [h6]
    omega
  have hAr : ((d * K : ℕ) : ℝ) = d * K := by push_cast; ring
  have hjr : ((96 * K - 2 * d * K : ℕ) : ℝ) = 96 * K - 2 * d * K := by
    rw [Nat.cast_sub hle]; push_cast; ring
  rw [hIcc]
  have hrun := sum_log_half_ge t (d * K) (96 * K - 2 * d * K) (by rw [hAr]; nlinarith)
  have hAj : ((d * K + (96 * K - 2 * d * K) : ℕ) : ℝ) = 96 * K - d * K := by
    push_cast; rw [hjr]; ring
  rw [hAj, hAr, hjr] at hrun
  -- endpoint shifts
  have hB0 : 0 < t + (96 * K - d * K) := by nlinarith
  have hA0 : 0 < t + d * K - 1 / 2 := by nlinarith
  have s1 := F_tangent (y := t + (96 * K - d * K) + 1 / 2) (y₀ := t + (96 * K - d * K))
    (by linarith) hB0
  have s2 := F_tangent (y := t + d * K) (y₀ := t + d * K - 1 / 2) (by linarith) hA0
  have l1 : Real.log (t / 2) ≤ Real.log (t + (96 * K - d * K)) :=
    Real.log_le_log (by linarith) (by nlinarith)
  have l2 : Real.log (t / 2) ≤ Real.log (t + d * K - 1 / 2) :=
    Real.log_le_log (by linarith) (by nlinarith)
  rw [Real.log_div (by linarith) (by norm_num)] at l1 l2
  -- scaling
  have hx1 : t + (96 * K - d * K) = (96 * K : ℝ) * (t / (96 * K) + 1 - d / 96) := by
    field_simp; ring
  have hx2 : t + d * K = (96 * K : ℝ) * (t / (96 * K) + d / 96) := by
    field_simp
  have hxpos : 0 ≤ t / (96 * K) := div_nonneg (by linarith) hnpos.le
  have f1 := F_scale (n := (96 * K : ℝ)) (y := t / (96 * K) + 1 - d / 96) hnpos (by
    have : (d : ℝ) / 96 ≤ 1 := by linarith
    linarith)
  have f2 := F_scale (n := (96 * K : ℝ)) (y := t / (96 * K) + d / 96) hnpos (by positivity)
  rw [← hx1] at f1
  rw [← hx2] at f2
  have e3 : (t + (96 * K - d * K) + 1 / 2 - (t + (96 * K - d * K))) = 1 / 2 := by ring
  have e4 : (t + d * K - (t + d * K - 1 / 2)) = 1 / 2 := by ring
  rw [e3] at s1
  rw [e4] at s2
  nlinarith

/-- The numerator run `Σ_{l=-(1+r)n-1}^{rn} log(t - l)`. -/
lemma num_run_le (K : ℕ) (hK : 1 ≤ K) (t : ℝ) (ht : 72 * (K : ℝ) + 1 ≤ t) :
    ∑ l ∈ Icc (-(168 * (K : ℤ)) - 1) (72 * (K : ℤ)), Real.log (t - (l : ℝ)) ≤
      (96 * (K : ℝ)) * (F (t / (96 * K) + 7 / 4) - F (t / (96 * K) - 3 / 4)) +
        5 / 2 * (96 * (K : ℝ)) * (Real.log (96 * K) - 1) +
        2 * Real.log (t + 168 * K + 2) := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hnpos : (0 : ℝ) < 96 * K := by positivity
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = 240 * K + 1 := ⟨_, rfl⟩
  have hIcc : (72 * (K : ℤ)) = (-(168 * (K : ℤ)) - 1) + (j : ℤ) := by rw [hj]; push_cast; ring
  rw [hIcc]
  have hjr : (j : ℝ) = 240 * K + 1 := by rw [hj]; push_cast; ring
  have c1 : (((-(168 * (K : ℤ)) - 1 : ℤ)) : ℝ) = -(168 * (K : ℝ)) - 1 := by push_cast; ring
  have c2 : ((((-(168 * (K : ℤ)) - 1) + (j : ℤ) : ℤ)) : ℝ) = 72 * K := by
    push_cast; rw [hjr]; ring
  have hrun := sum_log_int_le t (-(168 * (K : ℤ)) - 1) j (by rw [c2]; linarith)
  rw [c1, c2, hjr] at hrun
  have e1 : t - (-(168 * (K : ℝ)) - 1) + 1 = t + 168 * K + 2 := by ring
  rw [e1] at hrun
  have s1 := F_tangent (y := t + 168 * K) (y₀ := t + 168 * K + 2) (by nlinarith) (by nlinarith)
  have hx1 : t + 168 * K = (96 * K : ℝ) * (t / (96 * K) + 7 / 4) := by field_simp; ring
  have hx2 : t - 72 * K = (96 * K : ℝ) * (t / (96 * K) - 3 / 4) := by field_simp; ring
  have hxr : 3 / 4 ≤ t / (96 * K) := by
    rw [le_div_iff₀ hnpos]; nlinarith
  have f1 := F_scale (n := (96 * K : ℝ)) (y := t / (96 * K) + 7 / 4) hnpos (by linarith)
  have f2 := F_scale (n := (96 * K : ℝ)) (y := t / (96 * K) - 3 / 4) hnpos (by linarith)
  rw [← hx1] at f1
  rw [← hx2] at f2
  have e2 : t + 168 * K - (t + 168 * K + 2) = -2 := by ring
  rw [e2] at s1
  nlinarith

end BetaIrr.Fifteen.Size
