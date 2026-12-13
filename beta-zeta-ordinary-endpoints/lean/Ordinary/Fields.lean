module

public import Ordinary.Euler
public import Mathlib.Analysis.Complex.IsIntegral
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

@[expose] public noncomputable section
namespace Ordinary
open Complex Real

abbrev AlgC := ↥(algebraicClosure ℚ ℂ)

abbrev values (k : ℕ) : ℂ := entry k

theorem rat_mem (E : IntermediateField AlgC ℂ) (q : ℚ) : (q:ℂ) ∈ E := by
  simp

theorem mul_left (E : IntermediateField AlgC ℂ) {a b : ℂ} (ha : a ∈ E) (h : a ≠ 0) :
    a*b ∈ E ↔ b ∈ E := by
  refine ⟨fun hx => ?_,E.mul_mem ha⟩
  simpa [← mul_assoc,h] using E.mul_mem (E.inv_mem ha) hx

theorem imaginary_mem (E : IntermediateField AlgC ℂ) : I ∈ E := by
  have h : I ∈ algebraicClosure ℚ ℂ := mem_algebraicClosure_iff.mpr (isIntegral_I ℚ).isAlgebraic
  exact E.algebraMap_mem ⟨I,h⟩

theorem tau_mem (E : IntermediateField AlgC ℂ) (hp : (π:ℂ) ∈ E) : tau ∈ E :=
  E.mul_mem (E.mul_mem (by norm_num) hp) (imaginary_mem E)

theorem even_component (E : IntermediateField AlgC ℂ) (hp : (π:ℂ) ∈ E)
    {k : ℕ} (hk : 1 < k) (he : Even k) : (zeta k:ℂ) ∈ E := by
  obtain ⟨q,hq⟩ := zeta_even hk he
  rw [hq,ofReal_mul,ofReal_ratCast,ofReal_pow]
  exact E.mul_mem (rat_mem E q) (E.pow_mem hp k)

theorem odd_component (E : IntermediateField AlgC ℂ) (hp : (π:ℂ) ∈ E)
    {k : ℕ} (hk : 1 < k) (ho : Odd k) : (beta k:ℂ) ∈ E := by
  obtain ⟨q,hq⟩ := beta_odd hk ho
  rw [hq,ofReal_mul,ofReal_ratCast,ofReal_pow]
  exact E.mul_mem (rat_mem E q) (E.pow_mem hp k)

theorem difference_mem (E : IntermediateField AlgC ℂ) (hp : (π:ℂ) ∈ E) (n : ℕ)
    (hu : values (n+1) ∈ E) : difference n ∈ E := by
  cases n with
  | zero =>
    rw [first_difference]
    exact E.add_mem (E.div_mem hu (by norm_num)) (E.mul_mem (E.div_mem hp (by norm_num))
      (imaginary_mem E))
  | succ n =>
    rw [parity]
    simp only [values,entry] at hu
    by_cases he : Even (n+2)
    · rw [ite_eq_left he] at hu
      exact E.add_mem (E.mul_mem (rat_mem E _) (even_component E hp (by omega) he))
        (E.mul_mem (imaginary_mem E) hu)
    rw [ite_eq_right he] at hu
    exact E.add_mem (E.mul_mem (rat_mem E _) hu)
      (E.mul_mem (imaginary_mem E) (odd_component E hp (by omega) (Nat.not_even_iff_odd.mp he)))

theorem entry_mem (E : IntermediateField AlgC ℂ) (hp : (π:ℂ) ∈ E) (n : ℕ)
    (hd : difference n ∈ E) : values (n+1) ∈ E := by
  cases n with
  | zero =>
    rw [first_difference] at hd
    have h := E.mul_mem (E.sub_mem hd
      (E.mul_mem (E.div_mem hp (by norm_num : (4:ℂ) ∈ E)) (imaginary_mem E)))
      (by norm_num : (2:ℂ) ∈ E)
    rw [add_sub_cancel_right,div_mul_cancel₀ _ (by norm_num)] at h
    exact h
  | succ n =>
    rw [parity] at hd
    simp only [values,entry]
    by_cases he : Even (n+2)
    · rw [ite_eq_left he]
      have h := E.sub_mem hd (E.mul_mem (rat_mem E (coeff (n+2)))
        (even_component E hp (by omega) he))
      rw [add_sub_cancel_left] at h
      exact (mul_left E (imaginary_mem E) I_ne_zero).mp h
    rw [ite_eq_right he]
    have h := E.sub_mem hd (E.mul_mem (imaginary_mem E)
      (odd_component E hp (by omega) (Nat.not_even_iff_odd.mp he)))
    rw [add_sub_cancel_right] at h
    have hc : (coeff (n+2):ℂ) ≠ 0 := by
      exact_mod_cast (coeff_pos (by omega : 1 < n+2)).ne'
    exact (mul_left E (rat_mem E _) hc).mp h

theorem even_tate (j : ℕ) :
    tau ^ (2*j) = ((↑((-(2*π)^2)^j : ℝ)):ℂ) := by
  rw [pow_mul, tau, mul_pow, I_sq]
  simp

theorem nonsplit (n : ℕ) (q : ℚ) : difference n ≠ (q:ℂ) * tau^(n+1) := by
  intro heq
  cases n with
  | zero =>
    rw [first_difference] at heq
    have h := congrArg re heq
    rw [Complex.add_re,Complex.div_ofNat_re,ofReal_re] at h
    simp [tau,mul_re,mul_im] at h
    have := Real.log_pos (by norm_num : (1:ℝ) < 2)
    linarith
  | succ n =>
    rw [parity] at heq
    have hk : 1 < n+2 := by omega
    rcases Nat.even_or_odd (n+2) with ⟨j,hj⟩ | ⟨j,hj⟩
    · have h := congrArg im heq
      have ht : tau^(n+2) = _ := (congrArg (tau ^ ·) (show n+2=2*j by omega)).trans
        (even_tate j)
      change _ = im ((q:ℂ)*tau^(n+2)) at h
      simp [-ofReal_pow,ht,mul_im] at h
      exact (beta_pos hk).ne' h
    · have h := congrArg re heq
      have ht : tau^(n+2) = _ := (congrArg (tau ^ ·) hj).trans
        ((pow_succ tau (2*j)).trans (congrArg (· * tau) (even_tate j)))
      change _ = re ((q:ℂ)*tau^(n+2)) at h
      rw [ht] at h
      simp [-ofReal_pow,mul_re,mul_im,tau] at h
      exact h.elim (coeff_pos hk).ne' (zeta_pos hk).ne'

end Ordinary
