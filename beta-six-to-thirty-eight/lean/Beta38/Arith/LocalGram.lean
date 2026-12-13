module

/- Adapted from beta-4-22-irrationality, Beta22/Arith/LocalGram.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Arith.LocalWeights

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Beta38.Arith.LO

open Polynomial Finset

variable {p : ℕ} [Fact p.Prime]

def IntPoly (p : ℕ) (P : ℚ[X]) : Prop := ∀ k, PadicLower p 0 (P.coeff k)

theorem IntPoly.mul {P Q : ℚ[X]} (hP : IntPoly p P) (hQ : IntPoly p Q) : IntPoly p (P * Q) := by
  intro k
  rw [coeff_mul]
  apply padicLower_sum
  intro x _
  simpa using (hP x.1).mul (hQ x.2)

theorem IntPoly.one : IntPoly p (1 : ℚ[X]) := by
  intro k
  rw [coeff_one]
  split_ifs
  · exact PadicLower.one
  · exact PadicLower.zero _

theorem IntPoly.prod {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) (hf : ∀ i ∈ s, IntPoly p (f i)) :
    IntPoly p (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IntPoly.one
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact (hf i (by simp)).mul (ih (fun j hj => hf j (by simp [hj])))

theorem IntPoly.X_add_C {q : ℚ} (hq : PadicLower p 0 q) : IntPoly p (X + C q) := by
  intro k
  rw [coeff_add, coeff_X, coeff_C]
  split_ifs with h1 h2 h2
  · subst h1; simp at h2
  · simpa using PadicLower.one (p := p)
  · simpa using hq
  · simpa using PadicLower.zero (p := p) 0

theorem PadicLower.int_div_four (hp2 : p ≠ 2) (x : ℤ) : PadicLower p 0 ((x : ℚ) / 4) := by
  by_cases hx : x = 0
  · subst hx; simpa using PadicLower.zero (p := p) 0
  right
  have h4 : padicValRat p (4 : ℚ) = 0 := by
    rw [show (4 : ℚ) = 2 ^ 2 by norm_num, padicValRat.pow, val_two hp2]; simp
  rw [padicValRat.div (by exact_mod_cast hx) (by norm_num), h4, sub_zero]
  exact valRat_int_nonneg x

theorem Bp_taylor (r : ℚ) (i : ℕ) : (Bp i).taylor r = ∏ a ∈ range i, (X + C (r - ((a : ℚ) + 1 / 2) ^ 2)) := by
  rw [taylor_apply, Bp, Polynomial.prod_comp]
  apply prod_congr rfl
  intro a _
  rw [sub_comp, X_comp, C_comp, C_sub]
  ring

theorem Bp_taylor_int (hp2 : p ≠ 2) (ρ : ℤ) (i k : ℕ) :
    PadicLower p 0 (((Bp i).taylor ((ρ : ℚ) ^ 2)).coeff k) := by
  rw [Bp_taylor]
  apply IntPoly.prod
  intro a _
  apply IntPoly.X_add_C
  have e : (ρ : ℚ) ^ 2 - ((a : ℚ) + 1 / 2) ^ 2 = ((4 * ρ ^ 2 - (2 * a + 1) ^ 2 : ℤ) : ℚ) / 4 := by
    push_cast; ring
  rw [e]
  exact PadicLower.int_div_four hp2 _

theorem Bp_natDegree (i : ℕ) : (Bp i).natDegree = i := by
  unfold Bp
  rw [natDegree_prod_of_monic _ _ (fun a _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one]

theorem taylor_expand (P : ℚ[X]) (r : ℚ) (N : ℕ) (hP : P.natDegree < N) :
    P = ∑ k : Fin N, C ((P.taylor r).coeff k) * (X - C r) ^ (k : ℕ) := by
  conv_lhs => rw [← sum_taylor_eq P r]
  rw [Polynomial.sum_over_range' _ (fun n => by simp) N (by rwa [natDegree_taylor])]
  rw [Fin.sum_univ_eq_sum_range (fun k => C ((P.taylor r).coeff k) * (X - C r) ^ k) N]

theorem linear_C_mul (Φ : ℚ[X] →ₗ[ℚ] ℚ) (a : ℚ) (f : ℚ[X]) : Φ (C a * f) = a * Φ f := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

theorem gram_eq (Φ : ℚ[X] →ₗ[ℚ] ℚ) (r : ℚ) (N m : ℕ) (F G : Fin m → ℕ) (hF : ∀ i, F i < N)
    (hG : ∀ j, G j < N) :
    polynomialGram Φ (fun i => Bp (F i)) (fun j => Bp (G j)) =
      (Matrix.of fun i (k : Fin N) => ((Bp (F i)).taylor r).coeff k) *
        (Matrix.of fun (k k' : Fin N) => Φ ((X - C r) ^ (k : ℕ) * (X - C r) ^ (k' : ℕ))) *
        (Matrix.of fun (k : Fin N) j => ((Bp (G j)).taylor r).coeff k) := by
  ext i j
  simp only [polynomialGram, Matrix.mul_apply, Matrix.of_apply]
  have hPi := taylor_expand (Bp (F i)) r N (by rw [Bp_natDegree]; exact hF i)
  have hQj := taylor_expand (Bp (G j)) r N (by rw [Bp_natDegree]; exact hG j)
  conv_lhs => rw [hPi, hQj]
  rw [Finset.sum_mul, map_sum]
  simp_rw [Finset.mul_sum, map_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro k' _
  rw [Finset.sum_mul]
  apply sum_congr rfl
  intro k _
  have e : C (((Bp (F i)).taylor r).coeff k) * (X - C r) ^ (k : ℕ) *
      (C (((Bp (G j)).taylor r).coeff k') * (X - C r) ^ (k' : ℕ)) =
      C (((Bp (F i)).taylor r).coeff k * ((Bp (G j)).taylor r).coeff k') *
        ((X - C r) ^ (k : ℕ) * (X - C r) ^ (k' : ℕ)) := by
    rw [C_mul]; ring
  rw [e, linear_C_mul]
  ring

theorem gram_minor_lower (Φ : ℚ[X] →ₗ[ℚ] ℚ) (r : ℚ) (N m : ℕ) (F G : Fin m → ℕ) (hF : ∀ i, F i < N)
    (hG : ∀ j, G j < N) (α : ℤ)
    (hint : ∀ i k, PadicLower p 0 (((Bp i).taylor r).coeff k))
    (hent : ∀ K : ℕ, PadicLower p (α + K) (Φ ((X - C r) ^ K))) :
    PadicLower p ((m : ℤ) ^ 2 + (α - 1) * m)
      (polynomialGram Φ (fun i => Bp (F i)) (fun j => Bp (G j))).det := by
  rw [gram_eq Φ r N m F G hF hG]
  apply padicLower_det_integral_change
  · intro rows cols
    by_cases hinj : Function.Injective rows ∧ Function.Injective cols
    · have h := padicLower_det_distinct_indices (p := p)
        ((Matrix.of fun (k k' : Fin N) => Φ ((X - C r) ^ (k : ℕ) * (X - C r) ^ (k' : ℕ))).submatrix rows cols)
        (fun i => (rows i : ℕ)) (fun j => (cols j : ℕ))
        (fun a b hab => hinj.1 (Fin.ext hab)) (fun a b hab => hinj.2 (Fin.ext hab)) α
        (fun i j => by
          simp only [Matrix.submatrix_apply, Matrix.of_apply]
          rw [← pow_add]
          have := hent ((rows i : ℕ) + (cols j : ℕ))
          refine this.mono (le_of_eq ?_)
          push_cast; ring)
      exact h
    · rw [submatrix_det_zero_of_not_injective _ rows cols (by tauto)]
      exact PadicLower.zero _
  · intro i k; simpa using hint (F i) k
  · intro k j; simpa using hint (G j) k

end Beta38.Arith.LO
