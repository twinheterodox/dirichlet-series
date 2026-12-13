module

public import Ordinary.Series

@[expose] public noncomputable section
namespace Ordinary
open Complex Real

theorem first_difference :
    difference 0 = (Real.log 2:ℂ)/2 + (π:ℂ)/4*I := by
  have hn : ‖1-I‖ = Real.sqrt 2 := by
    rw [Complex.norm_def,normSq_apply];norm_num
  have hc : (1:ℝ) / √2 = Real.cos (π/4) := by
    rw [Real.cos_pi_div_four]
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have ha : (1-I).arg = -(π/4) := by
    rw [arg_of_im_neg (by simp),hn,sub_re,one_re,I_re,sub_zero,hc,
      Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  rw [difference,polylog,polylog,show (1:ℂ) - -1 = ↑(2:ℝ) by norm_num,
    ← Complex.ofReal_log (by norm_num)]
  apply Complex.ext <;>
    simp [Complex.log_re,Complex.log_im,hn,ha,Real.log_sqrt];ring

theorem zeta_even {k : ℕ} (hk : 1 < k) (he : Even k) :
    ∃ q : ℚ, zeta k = (q:ℝ)*π^k := by
  obtain ⟨j,rfl⟩ := even_iff_exists_two_mul.mp he
  refine ⟨(-1:ℚ)^(j+1)*2^(2*j-1)*bernoulli (2*j)/(2*j).factorial,?_⟩
  unfold zeta
  rw [(hasSum_zeta_nat (by omega : j ≠ 0)).tsum_eq]
  push_cast
  ring

theorem beta_odd {k : ℕ} (hk : 1 < k) (ho : Odd k) :
    ∃ q : ℚ, beta k = (q:ℝ)*π^k := by
  obtain ⟨j,rfl⟩ := ho
  have h := hasSum_one_div_nat_pow_mul_sin (by omega : j ≠ 0)
    (show (1/4:ℝ) ∈ Set.Icc (0:ℝ) 1 by constructor <;> norm_num)
  have ev (i : ℕ) : Real.sin (2*π*((2*i:ℕ):ℝ)*(1/4)) = 0 := by
    convert Real.sin_nat_mul_pi i using 2;push_cast;ring
  have od (i : ℕ) : Real.sin (2*π*((2*i+1:ℕ):ℝ)*(1/4)) = (-1)^i := by
    rw [show 2*π*((2*i+1:ℕ):ℝ)*(1/4) = π/2 + (i:ℝ)*π by push_cast;ring,
      Real.sin_add_nat_mul_pi,Real.sin_pi_div_two,mul_one]
  have hs := h.tsum_eq
  rw [split_sum h.summable] at hs
  simp only [ev,od,mul_zero,tsum_zero,zero_add,div_mul_eq_mul_div,one_mul] at hs
  have hq := Polynomial.eval_map_apply (p:=Polynomial.bernoulli (2*j+1))
    (algebraMap ℚ ℝ) (1/4)
  simp only [map_div₀,map_one,map_ofNat ] at hq
  rw [hq] at hs
  refine ⟨(-1:ℚ)^(j+1)*2^(2*j+1)/2/(2*j+1).factorial*
    (Polynomial.bernoulli (2*j+1)).eval (1/4),?_⟩
  push_cast at hs ⊢
  unfold beta
  rw [hs, show ∀ q : ℚ, algebraMap ℚ ℝ q = (q:ℝ) from fun q => rfl];ring

end Ordinary
