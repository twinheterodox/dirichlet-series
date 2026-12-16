module

public import Ordinary.Inputs
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section
noncomputable section
namespace Ordinary
open Complex

theorem endpoints : endpointRatio = 1+I := by
  unfold endpointRatio
  have hn : 1-I ≠ 0 := by
    intro hz
    have := congrArg Complex.re hz
    norm_num at this
  apply (div_eq_iff hn).mpr
  linear_combination I_sq

theorem gaussian_obstruction (s : ℕ) (x y : ℚ) :
    ((x:ℂ)+y*I)^(2^(s+1):ℕ) ≠ (1+I)^(2^s:ℕ) := by
  intro he
  have hh := congrArg normSq he
  have hxy : normSq ((x:ℂ)+y*I) = ((x*x+y*y:ℚ):ℝ) := by
    simp [normSq_apply]
  rw [map_pow,map_pow,hxy,show normSq (1+I) = 2 by norm_num [normSq_apply]] at hh
  have hq : (x*x+y*y)^(2^(s+1):ℕ) = (2:ℚ)^(2^s:ℕ) := by exact_mod_cast hh
  have hv := congrArg (padicValRat 2) hq
  rw [padicValRat.pow,padicValRat.pow,show padicValRat 2 2 = 1 by
      simpa using padicValRat.self (by decide : 1 < 2),mul_one] at hv
  push_cast at hv
  rw [pow_succ,mul_assoc] at hv
  have hb := mul_left_cancel₀ (show (2:ℤ)^s ≠ 0 by positivity)
    (hv.trans (mul_one _).symm)
  omega

theorem clear_denom (z : Dyadic) : ∃ s : ℕ, ‖(2:Dyadic)^s*z‖ ≤ 1 := by
  by_cases hz : z=0
  · exact ⟨0,by simp [hz]⟩
  have h : ‖(2:Dyadic)‖ < 1 := by simpa using Padic.norm_p_lt_one (p:=2)
  obtain ⟨s,hs⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (norm_pos_iff.mpr hz)) h
  refine ⟨s,?_⟩
  rw [norm_mul,norm_pow]
  rw [← one_div] at hs
  exact ((lt_div_iff₀ (norm_pos_iff.mpr hz)).mp hs).le

def SplitsAt {N : ℕ} (H : GroupData N) (i : Fin N) :=
  ∃ s : Dyadic × Dyadic, s.1=1 ∧ ∀ t v, H t v → action t v i s = s

variable {N : ℕ} {H : GroupData N}

theorem no_section (h : Kummer H) (hj : Injectivity H (fun i ↦ difference i.val))
    (i : Fin N) : ¬SplitsAt H i := by
  rintro ⟨z,hz,hs⟩
  by_cases h₀ : i.val=0
  · obtain ⟨s,hh⟩ := clear_denom z.2
    have he (t v) (hv : H t v) : (2:Dyadic)^s*v i = 2^s*z.2-t*(2^s*z.2) := by
      have ha := congrArg Prod.snd (hs t v hv)
      simp only [action,hz,eigen,h₀,zero_add,pow_one,mul_one] at ha
      linear_combination (2:Dyadic)^s*ha
    obtain ⟨x,y,heq⟩ := h i h₀ s _ hh he (s+1)
    rw [endpoints] at heq
    exact gaussian_obstruction s x y heq
  obtain ⟨⟨a,b⟩,he⟩ := hj i (Nat.pos_of_ne_zero h₀) z hz hs
  simp only [comparePair,Prod.mk.injEq] at he
  apply nonsplit i.val (-b)
  push_cast
  rw [he.1,one_mul] at he
  linear_combination he.2

end Ordinary
