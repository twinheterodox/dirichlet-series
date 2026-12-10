module

public import EvenBeta.LaurentAnalytic
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-! Laurent convergence for all the partial-fraction derivatives. -/

namespace EvenBeta

private theorem derivative_laurentEntry (ν i j p : ℕ) :
    (laurentEntry (ν + p) (i + p) j : ℤ) * ((i + 1).ascFactorial p : ℤ) =
      (laurentEntry ν i j : ℤ) * ((ν + 1).ascFactorial p : ℤ) := by
  by_cases hi : i ≤ ν
  · have hc := Nat.choose_mul (n := ν + p) (k := i + p) (s := p) (by omega)
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel] at hc
    have hc' : (((ν + p).choose (i + p) : ℕ) : ℤ) * ((i + p).choose p : ℤ) =
        ((ν + p).choose p : ℤ) * (ν.choose i : ℤ) := by exact_mod_cast hc
    simp only [laurentEntry, ite_eq_left hi, ite_eq_left (Nat.add_le_add_right hi _),
      show ν + p - (i + p) = ν - i by omega, Nat.ascFactorial_eq_factorial_mul_choose,
      Nat.cast_mul]
    linear_combination
      ((-(j : ℤ)) ^ (ν - i) * (p.factorial : ℤ)) * hc'
  · simp [laurentEntry, hi]

/-- The differentiated partial fractions evaluated on the real line. -/
noncomputable def differentiatedRational {a n : ℕ}
    (c : Fin a × Fin (n + 1) → ℤ) (p : ℕ) (t : ℝ) : ℝ :=
  ∑ ij, (-1 : ℝ) ^ p * ((ij.1.val + 1).ascFactorial p : ℝ) * (c ij : ℝ) /
    (t + ij.2.val) ^ (ij.1.val + p + 1)

private theorem hasSum_derivativeLaurent_entry (i j p : ℕ)
    {t : ℂ} (ht : (j : ℝ) < ‖t‖) :
    HasSum (fun ν : ℕ ↦ (-1 : ℂ) ^ p * ((ν + 1).ascFactorial p : ℂ) *
      (laurentEntry ν i j : ℂ) / t ^ (ν + p + 1))
      ((-1 : ℂ) ^ p * ((i + 1).ascFactorial p : ℂ) / (t + j) ^ (i + p + 1)) := by
  let f (ν : ℕ) := (-1 : ℂ) ^ p * ((i + 1).ascFactorial p : ℂ) *
    ((laurentEntry ν (i + p) j : ℂ) / t ^ (ν + 1))
  have hf : HasSum f ((-1 : ℂ) ^ p * ((i + 1).ascFactorial p : ℂ) / (t + j) ^ (i + p + 1)) := by
    simpa [f, div_eq_mul_inv] using
      (hasSum_laurentEntry_at_inv ht (i + p)).mul_left
        ((-1 : ℂ) ^ p * ((i + 1).ascFactorial p : ℂ))
  have hprefix : (∑ ν ∈ Finset.range p, f ν) = 0 := by
    apply Finset.sum_eq_zero
    intro ν hν
    have hν' : ¬i + p ≤ ν := by have := Finset.mem_range.mp hν; omega
    simp [f, laurentEntry, hν']
  have hs := (hasSum_nat_add_iff (f := f) p).mpr (by simpa [hprefix] using hf)
  convert hs using 1
  funext ν
  have he : (laurentEntry (ν + p) (i + p) j : ℂ) * ((i + 1).ascFactorial p : ℂ) =
      (laurentEntry ν i j : ℂ) * ((ν + 1).ascFactorial p : ℂ) := by
    exact_mod_cast derivative_laurentEntry ν i j p
  dsimp only [f]
  linear_combination (-((-1 : ℂ) ^ p) / t ^ (ν + p + 1)) * he

/-- Differentiating all partial fractions replaces the Laurent coefficient
by its rising factorial multiple in the shifted Laurent expansion. -/
theorem hasSum_differentiatedRational {a n : ℕ}
    (c : Fin a × Fin (n + 1) → ℤ) (p : ℕ) {t : ℝ} (ht : (n : ℝ) < |t|) :
    HasSum (fun ν : ℕ ↦ (-1 : ℝ) ^ p * ((ν + 1).ascFactorial p : ℝ) *
      (laurentCoeff c ν : ℝ) / t ^ (ν + p + 1))
      (differentiatedRational c p t) := by
  have h (ij : Fin a × Fin (n + 1)) :
      HasSum (fun ν : ℕ ↦ (-1 : ℝ) ^ p * ((ν + 1).ascFactorial p : ℝ) *
        ((laurentEntry ν ij.1 ij.2 : ℝ) * (c ij : ℝ)) / t ^ (ν + p + 1))
        ((-1 : ℝ) ^ p * ((ij.1.val + 1).ascFactorial p : ℝ) * (c ij : ℝ) /
          (t + ij.2.val) ^ (ij.1.val + p + 1)) := by
    have hj : (ij.2.val : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ ij.2.isLt
    have hnorm : (ij.2.val : ℝ) < ‖(t : ℂ)‖ := by simpa using hj.trans_lt ht
    apply Complex.hasSum_ofReal.mp
    push_cast
    convert (hasSum_derivativeLaurent_entry ij.1.val ij.2.val p hnorm).mul_right (c ij : ℂ) using 1
    · funext ν
      ring
    · ring
  simpa only [differentiatedRational, laurentCoeff, Int.cast_sum, Int.cast_mul,
    Finset.mul_sum, Finset.sum_div] using hasSum_sum (s := Finset.univ) (fun ij _ ↦ h ij)

end EvenBeta
