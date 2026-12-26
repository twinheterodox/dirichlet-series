module
public import MobiusGap.Construction
@[expose] public section

noncomputable section
open Finset Filter Real
open scoped Topology
namespace MobiusGap

/-! Main exponent and leading constant criteria. Only the existence
directions use the multiplicative set mean value theorem. -/

theorem exponentCriterion (hm : MultiplicativeMean) (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    (∃ (f g : ℕ → ℂ) (a : ℕ), Pair f g ∧ First a g ∧ Big f α ∧ Big g β) ↔ α+β ≤ 1 := by
  constructor
  · rintro ⟨f,g,a,h,ha,hf,hg⟩
    exact h.threshold ha hα hβ hf hg
  intro hl
  obtain ⟨f,g,h,ha,hf,hg⟩ := achieve_exponents hm hα hβ hl
  exact ⟨f,g,1,h,ha,hf,hg⟩

theorem endpointObstruction (f g : ℕ → ℂ) (a : ℕ) (α β : ℝ)
    (h : Pair f g) (ha : First a g) (hα : 0 < α) (hβ : 0 < β) (hab : α+β=1) :
    ¬ (Small f α ∧ Big g β) ∧ ¬ (Big f α ∧ Small g β) := by
  exact h.endpoints ha hα hβ hab

theorem commonExponent (hm : MultiplicativeMean) (δ : ℝ) (hδ : 0 < δ) :
    (∃ (f g : ℕ → ℂ) (a : ℕ), Pair f g ∧ First a g ∧ Big f δ ∧ Big g δ) ↔ δ ≤ 1/2 := by
  rw [exponentCriterion hm δ δ hδ hδ]
  constructor <;> intro h <;> linarith

theorem strictObstruction (f g : ℕ → ℂ) (a : ℕ) (α β U V : ℝ)
    (h : Pair f g) (ha : First a g) (hα : 0 < α) (hβ : 0 < β) (hab : α+β=1)
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hf : Upper f α U) (hg : Upper g β V) :
    6 * sin (π * α) / (π^3 * (a:ℝ)^2) < U * V := by
  exact h.necessary ha hα hβ hab hu hv hf hg

theorem constantCriterion (hm : MultiplicativeMean) (a : ℕ) (α β U V : ℝ)
    (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β) (hab : α+β=1) (hu : 0 < U) (hv : 0 < V) :
    (∃ f g, Pair f g ∧ First a g ∧ First a f ∧ Bound f α U ∧ Bound g β V) ↔
      6 * sin (π * α) / (π^3 * (a:ℝ)^2) < U * V := by
  constructor
  · rintro ⟨f,g,h,hg,_,hf',hg'⟩
    exact h.necessary hg hα hβ hab hu.le hv.le hf'.upper hg'.upper
  intro h
  obtain ⟨f,g,h,hg,_,hf',hg'⟩ := achieve hm ha hα hβ hab hu h
  exact ⟨f,g,h,hg,h.first hg,hf',hg'⟩

theorem commonConstant (hm : MultiplicativeMean) (C : ℝ) (hc : 0 < C) :
    (∃ f g, Pair f g ∧ g 1 ≠ 0 ∧ Bound f (1/2) C ∧ Bound g (1/2) C) ↔
      √(6/π^3) < C := by
  have he : K 1 (1/2) = 6/π^3 := by
    rw [K,show π * (1/2) = π/2 by ring,sin_pi_div_two]
    norm_num
  rw [Real.sqrt_lt (by positivity) hc.le,← he,sq]
  have h₀ : (0:ℝ) < 1/2 := by norm_num
  have h₁ : (1:ℝ)/2 + 1/2 = 1 := by norm_num
  constructor
  · rintro ⟨f,g,h,hg,hf',hg'⟩
    exact h.necessary ⟨one_pos,hg,by intros; omega⟩ h₀ h₀ h₁ hc.le hc.le hf'.upper hg'.upper
  intro h
  obtain ⟨f,g,h,hg,_,hf',hg'⟩ := achieve hm one_pos h₀ h₀ h₁ hc h
  exact ⟨f,g,h,hg.2.1,hf',hg'⟩

end MobiusGap
