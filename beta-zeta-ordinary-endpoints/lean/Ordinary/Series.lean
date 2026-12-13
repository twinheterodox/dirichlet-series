module

public import Ordinary.Analytic

@[expose] public noncomputable section
namespace Ordinary
open Complex Finset

theorem split_sum {K : Type} [NormedAddCommGroup K] [CompleteSpace K]
    {f : ℕ → K} (hs : Summable f) :
    ∑' j, f j = (∑' j, f (2*j)) + ∑' j, f (2*j+1) := by
  symm
  apply tsum_even_add_odd
  · exact hs.comp_injective (i:=fun j => 2*j) (by intro i j h;dsimp at h;omega)
  · exact hs.comp_injective (i:=fun j => 2*j+1) (by intro i j h;dsimp at h;omega)

theorem beta_series {k : ℕ} (hk : 1 < k) :
    Summable (fun n : ℕ => (-1:ℝ)^n/(2*n+1)^k) := by
  have ho := (Real.summable_one_div_nat_pow.mpr hk).comp_injective
    (i:=fun j => 2*j+1) (by intro i j h;dsimp at h;omega)
  exact .of_norm_bounded ho (fun n => by simp [norm_div,norm_pow,Real.norm_eq_abs,abs_of_pos (show (0:ℝ) < 2*n+1 by positivity)])

theorem zeta_pos {k : ℕ} (hk : 1 < k) : 0 < zeta k := by
  exact (Real.summable_one_div_nat_pow.mpr hk).tsum_pos (fun _ => by positivity) 1 (by simp)

theorem beta_pos {k : ℕ} (hk : 1 < k) : 0 < beta k := by
  let f := fun n : ℕ => (-1:ℝ)^n/(2*n+1)^k
  have hs : Summable f := beta_series hk
  have he := hs.comp_injective (i:=fun j => 2*j) (by intro i j h;dsimp at h;omega)
  have ho := hs.comp_injective (i:=fun j => 2*j+1) (by intro i j h;dsimp at h;omega)
  have h (j : ℕ) : 0 < f (2*j) + f (2*j+1) := by
    unfold f
    rw [pow_succ (-1:ℝ) (2*j),pow_mul]
    push_cast
    simp only [neg_sq,one_pow,one_mul]
    rw [neg_div,← sub_eq_add_neg,sub_pos]
    exact one_div_lt_one_div_of_lt (by positivity)
      (pow_lt_pow_left₀ (by linarith) (by positivity) (by omega))
  change 0 < ∑' j, f j
  rw [split_sum hs]
  have hx := (he.add ho).tsum_pos (fun j => (h j).le) 0 (h 0)
  rw [he.tsum_add ho] at hx
  exact hx

theorem li_minus (n : ℕ) : polylog (n+1) (-1) =
    (2/(2:ℂ)^(n+2)-1) * (zeta (n+2):ℂ) := by
  let k := n+2
  have hs := series_sum (show ‖(-1:ℂ)‖ ≤ 1 by simp) (show 1 < k by unfold k;omega)
  have ht := series_sum (show ‖(1:ℂ)‖ ≤ 1 by simp) (show 1 < k by unfold k;omega)
  have hv : (zeta k : ℂ) = ∑' j : ℕ, (1:ℂ)^j / (j:ℂ)^k := by
    simp [zeta,ofReal_tsum]
  have he : (∑' j : ℕ, (1:ℂ)/(↑(2*j:ℕ):ℂ)^k) = (zeta k : ℂ) / 2^k := by
    rw [hv,← tsum_div_const]
    congr 1;ext1 j;push_cast;rw [one_pow,mul_pow];ring
  rw [polylog]
  change (∑' j : ℕ, (-1:ℂ)^j / (j:ℂ)^k) = (2/(2:ℂ)^k-1) * (zeta k:ℂ)
  rw [split_sum hs]
  rw [split_sum ht] at hv
  simp only [pow_succ (-1:ℂ) (2*_ : ℕ),pow_mul,neg_sq,one_pow,one_mul,neg_div,tsum_neg] at hv ⊢
  rw [he] at hv ⊢
  linear_combination hv

theorem li_i (n : ℕ) : polylog (n+1) I =
    polylog (n+1) (-1) / (2:ℂ)^(n+2) + I * (beta (n+2):ℂ) := by
  have hs := series_sum (show ‖I‖ ≤ 1 by simp) (show 1 < n+2 by omega)
  rw [polylog,split_sum hs,polylog,← tsum_div_const,beta,ofReal_tsum,← tsum_mul_left]
  congr 1
  · congr 1;ext1 j
    rw [pow_mul,I_sq,Nat.cast_mul,Nat.cast_ofNat,mul_pow];ring
  · congr 1;ext1 j
    rw [pow_succ I (2*j),pow_mul,I_sq]
    push_cast;ring

def coeff (k : ℕ) : ℚ := (1 - 1/2^k)*(1 - 2/2^k)

theorem parity (n : ℕ) :
    difference (n+1) = (coeff (n+2):ℂ) * zeta (n+2) + I * beta (n+2) := by
  rw [difference,li_i,li_minus,coeff]
  push_cast;ring

theorem coeff_pos {k : ℕ} (hk : 1 < k) : 0 < coeff k := by
  have hh := pow_lt_pow_right₀ (show (1:ℚ) < 2 by norm_num) hk
  rw [pow_one] at hh
  exact mul_pos (sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith)))
    (sub_pos.mpr ((div_lt_one (by positivity)).mpr hh))

end Ordinary
