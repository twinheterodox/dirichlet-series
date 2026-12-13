module

/- Adapted from beta-4-22-irrationality, Beta22/Arith/GlobalFinal.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Arith.GlobalSmall

@[expose] public section

namespace Beta38.Arith.GL

open Beta38.Arith Filter Topology BetaIrr.PNT
open scoped Chebyshev

theorem eventually_small_err (z : Fin 17 → ℚ) :
    ∀ᶠ n : ℕ in atTop, 38 * (ψ ((10000 * n : ℕ) : ℝ) - θ ((10000 * n : ℕ) : ℝ)) + cD z ≤ (n : ℝ) / 1000 := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  set C' : ℝ := max C 0 with hC'
  set K : ℝ := 100000 * (C' + 1) with hK
  have hK0 : 0 < K := by positivity
  filter_upwards [eventually_ge_atTop ⌈10000 * K ^ 2 + 2000 * cD z⌉₊, eventually_ge_atTop 1] with n hn hn1
  have hnr : 10000 * K ^ 2 + 2000 * cD z ≤ n := le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hcD := cD_nonneg z
  have hsq : Real.sqrt ((10000 * n : ℕ) : ℝ) ≤ n / K := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    push_cast
    rw [div_pow, le_div_iff₀ (by positivity)]
    have : 10000 * K ^ 2 ≤ n := by linarith
    nlinarith
  have h1 : ψ ((10000 * n : ℕ) : ℝ) - θ ((10000 * n : ℕ) : ℝ) ≤ C' * (n / K) := by
    refine (hC _).trans ?_
    calc C * Real.sqrt ((10000 * n : ℕ) : ℝ) ≤ C' * Real.sqrt ((10000 * n : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
      _ ≤ C' * (n / K) := mul_le_mul_of_nonneg_left hsq (le_max_right _ _)
  have h2 : 38 * (C' * (n / K)) ≤ (n : ℝ) / 2000 := by
    rw [hK]
    have hC0 : 0 ≤ C' := le_max_right _ _
    rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h3 : cD z ≤ (n : ℝ) / 2000 := by
    have : 0 ≤ 10000 * K ^ 2 := by positivity
    linarith
  linarith

set_option maxHeartbeats 400000 in
theorem oddSum_of_lower (hS : SmallPrimeProp) (S : ℤ) (hSv : (-3086000000000000000 : ℤ) ≤ S)
    (hlow : ∀ z, LowerOn z 200000 1000000000 ((S : ℝ) / 20000000000000000)) :
    OddSumProp (-1547 / 10) := by
  intro z
  refine ⟨fun _ => 0, by simp, ?_⟩
  have hch := hlow z
  have hSv' : (-3086000000000000000 : ℝ) ≤ S := by exact_mod_cast hSv
  have hθ := eventually_theta_div_le (X := 1 / 2) (c := 1 + 1 / 10000) (by norm_num) (by norm_num)
  filter_upwards [hch (1 / 100) (by norm_num), hθ, eventually_small_err z,
    eventually_ge_atTop (max 1 (denZ z))] with n hcell hth herr hnD rows cols hdet
  have hn1 : 1 ≤ n := le_of_max_le_left hnD
  have hD : denZ z ≤ 10000 * n := by have := le_of_max_le_right hnD; omega
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  set v : ℕ → ℝ := fun p => (padicValRat p ((ratMat n z).submatrix rows cols).det : ℝ) with hv
  have hc := hcell rows cols hdet
  have hs := small_bound hS z hn1 rows cols hdet
  have hred := sum_ge_primeSum hS z hn1 hD rows cols hdet
  have hadd := primeSum_add v (c := 2) (d := (n : ℝ) * 200000 / 100000) (e := (n : ℝ) * 1000000000 / 100000)
    (by norm_num) (by linarith only [hn0]) (by linarith only [hn0])
  have e2 : (n : ℝ) / (1 / 2) = 2 * n := by ring
  rw [e2] at hth
  have hK : (Kn n : ℝ) ≤ 4700 * n := by
    have : Kn n ≤ 4700 * n := by unfold Kn; omega
    exact_mod_cast this
  have hA0 : 0 ≤ 38 * (θ (2 * (n : ℝ)) + (ψ ((10000 * n : ℕ) : ℝ) - θ ((10000 * n : ℕ) : ℝ))) + cD z := by
    have hp := Chebyshev.theta_le_psi ((10000 * n : ℕ) : ℝ)
    have ht := Chebyshev.theta_nonneg (2 * (n : ℝ))
    have := cD_nonneg z
    linarith only [hp,ht,this]
  have hA : 38 * (θ (2 * (n : ℝ)) + (ψ ((10000 * n : ℕ) : ℝ) - θ ((10000 * n : ℕ) : ℝ))) + cD z ≤
      38 * ((1 + 1 / 10000) * (2 * n)) + (n : ℝ) / 1000 := by linarith only [herr,hth]
  have hKA : (Kn n : ℝ) * (38 * (θ (2 * (n : ℝ)) + (ψ ((10000 * n : ℕ) : ℝ) - θ ((10000 * n : ℕ) : ℝ))) + cD z) ≤
      (4700 * n) * (38 * ((1 + 1 / 10000) * (2 * n)) + (n : ℝ) / 1000) :=
    mul_le_mul hK hA hA0 (by positivity)
  simp only [hv] at hadd hc hs
  push_cast at hc
  simp only [sub_zero]
  have hmain : (1000 * (n : ℝ)) ^ 2 * (-3086000000000000000 / 20000000000000000) ≤
      (1000 * (n : ℝ)) ^ 2 * ((S : ℝ) / 20000000000000000) :=
    mul_le_mul_of_nonneg_left (by linarith only [hSv']) (by positivity)
  refine le_trans ?_ hred
  rw [← hadd]
  refine le_trans ?_ (add_le_add ((neg_le_neg hKA).trans hs) hc)
  linarith only [hmain, sq_nonneg (n : ℝ)]

end Beta38.Arith.GL
