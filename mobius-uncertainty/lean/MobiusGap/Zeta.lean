module
public import MobiusGap.Weights
@[expose] public section

/-! Squarefree mass from the Euler product and the residue at one. -/
noncomputable section
open Finset Filter Real
open scoped Topology
namespace MobiusGap

def ζr (s : ℝ) := (riemannZeta (s : ℂ)).re

def Z (s : ℝ) := ζr s / ζr (s+s)

variable {s : ℝ}

theorem real_ζ (hs : 1 < s) : (ζr s : ℂ) = riemannZeta (s : ℂ) := by
  apply Complex.ext <;> simp [ζr,riemannZeta_im_eq_zero_of_one_lt hs]

theorem euler (hs : 1 < s) :
    Tendsto (fun N => ∏ p ∈ Nat.primesBelow N, (1 - wt s p)⁻¹) atTop (𝓝 (ζr s)) := by
  rw [← tendsto_ofReal_iff, real_ζ hs]
  simp only [Complex.ofReal_prod,Complex.ofReal_inv,Complex.ofReal_sub,Complex.ofReal_one,
    wt,Complex.ofReal_cpow (Nat.cast_nonneg _),Complex.ofReal_neg,Complex.ofReal_natCast]
  exact riemannZeta_eulerProduct (by simpa using hs)

theorem wt_lt (hs : 1 < s) {p : ℕ} (hp : Nat.Prime p) : wt s p < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)

theorem euler_B (hs : 1 < s) :
    Tendsto (fun N => B s (Nat.primesBelow N)) atTop (𝓝 (Z s)) := by
  have h2 : 1 < s+s := by linarith
  refine ((euler hs).div (euler h2) (riemannZeta_re_pos_of_one_lt h2).ne').congr ?_
  intro N
  rw [Pi.div_apply,B,← prod_div_distrib]
  apply prod_congr rfl
  intro p hp
  have hpos := (Nat.mem_primesBelow.mp hp).2
  have hne := sub_ne_zero.mpr (wt_lt hs hpos).ne'
  have he : wt (s+s) p = wt s p * wt s p := by
    rw [wt,neg_add,Real.rpow_add (by exact_mod_cast hpos.pos)]
    rfl
  rw [he,div_inv_eq_mul,← div_eq_inv_mul,div_eq_iff hne]
  ring

theorem zeta_two : ζr 2 = π^2 / 6 := by
  apply Complex.ofReal_injective
  rw [real_ζ (by norm_num : (1:ℝ) < 2)]
  norm_cast
  simpa using riemannZeta_two

theorem zeta_residue : Tendsto (fun t : ℝ => t * ζr (1+t)) (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun t : ℝ => ((1+t : ℝ) : ℂ)) (𝓝[>] 0) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have l : Tendsto (fun t : ℝ => ((1+t : ℝ) : ℂ)) (𝓝 0) (𝓝 (((1+0:ℝ)) : ℂ)) :=
        (by fun_prop : Continuous (fun t : ℝ => ((1+t : ℝ) : ℂ))).tendsto _
      simpa using l.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      simp [ht'.ne']
  rw [← tendsto_ofReal_iff,Complex.ofReal_one]
  refine (riemannZeta_residue_one.comp h).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  simp only [Function.comp_apply,Complex.ofReal_mul,real_ζ (show 1 < 1+t by linarith)]
  simp

theorem Z_residue : Tendsto (fun t : ℝ => t * Z (1+t)) (𝓝[>] 0) (𝓝 (6/π^2)) := by
  have l : Tendsto (fun t : ℝ => (((1+t)+(1+t) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (2:ℂ)) := by
    have l := (by fun_prop : Continuous (fun t : ℝ => (((1+t)+(1+t) : ℝ) : ℂ))).continuousWithinAt
      (x := 0) (s := Set.Ioi 0)
    norm_num [ContinuousWithinAt] at l
    simpa using l
  have h : Tendsto (fun t : ℝ => ζr ((1+t)+(1+t))) (𝓝[>] 0) (𝓝 (π^2/6)) := by
    rw [← zeta_two,ζr,Complex.ofReal_ofNat]
    exact Complex.continuous_re.continuousAt.tendsto.comp
      ((differentiableAt_riemannZeta (by norm_num : (2:ℂ) ≠ 1)).continuousAt.tendsto.comp l)
  simpa [Z,← mul_div_assoc,one_div,Pi.div_def] using zeta_residue.div h (by positivity)

end MobiusGap
