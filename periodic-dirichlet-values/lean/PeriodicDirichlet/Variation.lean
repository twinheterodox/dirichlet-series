module

public import PeriodicDirichlet.Signs

@[expose] public section
noncomputable section
namespace PeriodicDirichlet
open Polynomial Real Set
variable {D : ℕ} [NeZero D] {f : ZMod D → ℚ}

theorem fixed_sign {g : ℝ → ℝ} (hg : Continuous g) (h : ∀ t, 0 < t → g t ≠ 0)
    {t : ℝ} (ht : 0 < t) : 0 < g 1 * g t := by
  have h1 : (1:ℝ) ∈ Ioi (0:ℝ) := zero_lt_one
  have ht' : t ∈ Ioi (0:ℝ) := ht
  rcases (h 1 h1).lt_or_gt with h₁|h₁ <;> rcases (h t ht).lt_or_gt with h₂|h₂
  · exact mul_pos_of_neg_of_neg h₁ h₂
  · obtain ⟨u,hu,he⟩ := isPreconnected_Ioi.intermediate_value h1 ht' hg.continuousOn
      (show (0:ℝ) ∈ Icc (g 1) (g t) from ⟨h₁.le,h₂.le⟩)
    exact (h u hu he).elim
  · obtain ⟨u,hu,he⟩ := isPreconnected_Ioi.intermediate_value ht' h1 hg.continuousOn
      (show (0:ℝ) ∈ Icc (g t) (g 1) from ⟨h₂.le,h₁.le⟩)
    exact (h u hu he).elim
  · exact mul_pos h₁ h₂

/-- Subtracting a constant value introduces one term of degree D. -/
def levelPoly (f : ZMod D → ℚ) (y : ℝ) := profile f - C y * (1 - X^D)

def levelKernel (f : ZMod D → ℚ) (y t : ℝ) :=
  (levelPoly f y).eval (exp (-t)) * exp (-t) / (1 - exp (-t)^D)

theorem level_ne (hf : f ≠ 0) (y : ℝ) : levelPoly f y ≠ 0 := by
  by_cases h : y = 0
  · simpa [levelPoly,h] using profile_ne hf
  intro he
  have h0 := congrArg (fun p : ℝ[X] ↦ p.coeff D) he
  have hn := NeZero.ne D
  simp [levelPoly,coeff_C_mul,coeff_one,coeff_X_pow,hn,profile_coeff] at h0
  exact h h0

theorem level_degree (f : ZMod D → ℚ) (y : ℝ) : (levelPoly f y).natDegree ≤ D := by
  unfold levelPoly
  refine natDegree_sub_le .. |>.trans (max_le (profile_degree f).le ?_)
  exact (natDegree_C_mul_le _ _).trans ((natDegree_sub_le ..).trans (max_le (by simp) (by simp)))

theorem level_eq (f : ZMod D → ℚ) (y : ℝ) {t : ℝ} (ht : 0 < t) :
    levelKernel f y t = generating f t - y * exp (-t) := by
  have hd : 0 < 1-exp (-t)^D := sub_pos.mpr
    (pow_lt_one₀ (exp_pos _).le (exp_lt_one_iff.mpr (by linarith)) (NeZero.ne D))
  simp only [levelKernel,levelPoly,generating,eval_sub,eval_mul,eval_C,eval_one,eval_pow,eval_X]
  field_simp

theorem witness (hf : f ≠ 0) (y : ℝ) (S : Finset ℕ)
    (hS : (levelPoly f y).natDegree < S.card) :
    ∃ (p : ℝ[X]) (c : ℝ), p ≠ 0 ∧ p.support ⊆ S ∧ c ≠ 0 ∧
      ∀ t, 0 < t → 0 ≤ c * (p.eval t * levelKernel f y t) := by
  let s := (levelPoly f y).roots.filter (fun x ↦ x ∈ Ioo (0:ℝ) 1)
  have hs : ∀ a ∈ s, a ∈ Ioo (0:ℝ) 1 := fun a ha ↦ (Multiset.mem_filter.mp ha).2
  have hc : s.card < S.card :=
    lt_of_le_of_lt (Multiset.card_le_card (Multiset.filter_le _ _))
      (lt_of_le_of_lt (levelPoly f y).card_roots' hS)
  obtain ⟨p,B,hp,hsup,he,hB⟩ := test_poly s hs S hc
  obtain ⟨A,hA,hA'⟩ := remove_zeros _ (level_ne hf y) (fun x ↦ x ∈ Ioo (0:ℝ) 1)
  change levelPoly f y = zerosPoly s * A at hA
  let g (t : ℝ) := A.eval (exp (-t)) * B.eval t
  have hm {t : ℝ} (ht : 0 < t) : exp (-t) ∈ Ioo (0:ℝ) 1 :=
    ⟨exp_pos _,exp_lt_one_iff.mpr (neg_neg_of_pos ht)⟩
  have hg (t : ℝ) (ht : 0 < t) : g t ≠ 0 := mul_ne_zero (hA' _ (hm ht)) (hB t ht)
  refine ⟨p,g 1 * (-1)^s.card,hp,hsup,mul_ne_zero (hg 1 zero_lt_one) (by simp),?_⟩
  intro t ht
  have hh := fixed_sign (g := g) (by unfold g;fun_prop) hg ht
  have hd : 0 < 1 - exp (-t)^D := sub_pos.mpr (pow_lt_one₀ (hm ht).1.le (hm ht).2 (NeZero.ne D))
  have hw := mul_nonneg (mul_nonneg hh.le (paired_factor s hs t))
    (div_nonneg (hm ht).1.le hd.le)
  rw [levelKernel,he,hA,eval_mul,eval_mul]
  unfold g at hw ⊢
  convert hw using 1
  ring

end PeriodicDirichlet
