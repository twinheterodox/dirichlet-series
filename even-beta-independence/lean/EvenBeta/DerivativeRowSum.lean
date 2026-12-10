module

public import EvenBeta.RowTaylor
public import EvenBeta.QuadraticLocal

@[expose] public section

/-! Reindex the shifted derivative row by the original pole order.
This identity applies to both the analytic and formal solutions. -/

namespace EvenBeta

open scoped Polynomial

theorem sum_derivativeRow_eq_pole_sum {a n h : ℕ} {R : Type*} [CommRing R]
    (f : ℤ[X] →+* R) (c : Fin a × Fin (n + 1) → ℤ) (M : ℕ) {p : ℕ} (hp : p ≤ h)
    (g : ℕ → R) :
    (∑ i : Fin (a + h + 1), f (derivativeRow c M p i) * g i.val) =
      ∑ j : Fin a, f (Polynomial.C ((-1 : ℤ) ^ p * ((j.val + 1).ascFactorial p : ℤ)) *
        Polynomial.X ^ M * polePolynomial c j) * g (j.val + p + 1) := by
  classical
  let J (j : Fin a) : Fin (a + h + 1) := ⟨j.val + p + 1, by have := j.isLt; omega⟩
  have hJ : Function.Injective J := fun i j hij ↦ Fin.ext (by
    have he := congrArg Fin.val hij
    change i.val + p + 1 = j.val + p + 1 at he
    omega)
  let s := Finset.univ.image J
  have hs : s ⊆ (Finset.univ : Finset (Fin (a + h + 1))) := Finset.subset_univ _
  have heg : (∑ i : Fin (a + h + 1), f (derivativeRow c M p i) * g i.val) =
      ∑ i ∈ s, f (derivativeRow c M p i) * g i.val := by
    symm
    apply Finset.sum_subset hs
    intro i _ hi
    have hib : ¬(p < i.val ∧ i.val ≤ p + a) := by
      intro hv
      let j : Fin a := ⟨i.val - p - 1, by omega⟩
      have hj : J j = i := by
        apply Fin.ext
        change i.val - p - 1 + p + 1 = i.val
        omega
      exact hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
    simp [derivativeRow, hib]
  rw [heg, Finset.sum_image (fun _ _ _ _ h ↦ hJ h)]
  apply Finset.sum_congr rfl
  intro j _
  have hj : p < (J j).val ∧ (J j).val ≤ p + a := by
    change p < j.val + p + 1 ∧ j.val + p + 1 ≤ p + a
    have := j.isLt
    omega
  have hp' : (J j).val - p = j.val + 1 := by dsimp [J]; omega
  rw [derivativeRow, dite_eq_left hj]
  have hj' : (⟨(J j).val - p - 1, by have := j.isLt; omega⟩ : Fin a) = j := by
    apply Fin.ext
    change (J j).val - p - 1 = j.val
    omega
  rw [hj', hp']

theorem formalRowValue_eq_pole_sum {a n h : ℕ}
    (c : Fin a × Fin (n + 1) → ℤ) (M : ℕ) {p : ℕ} (hp : p ≤ h)
    (x : Fin (a + h + 1) → ℚ) :
    formalRowValue c M p x =
      ∑ j : Fin a, PowerSeries.C (((-1 : ℚ) ^ p * ((j.val + 1).ascFactorial p : ℚ))) *
        (1 * PowerSeries.X - 1) ^ M *
        seriesAt (-1 : ℚ) ((polePolynomial c j).map (Int.castRingHom ℚ)) *
        solutionWithInitial x (j.val + p + 1) := by
  let f : ℤ[X] →+* PowerSeries ℚ := (seriesAt (-1 : ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))
  have hf (p : ℤ[X]) :
      f p = (((p.comp (Polynomial.X - 1)).map (Int.castRingHom ℚ) : ℚ[X]) : PowerSeries ℚ) := by
    simp [f, seriesAt_apply, Polynomial.taylor_apply, Polynomial.map_comp, sub_eq_add_neg]
  have he := sum_derivativeRow_eq_pole_sum f c M hp (solutionWithInitial x)
  calc
    _ = _ := by simpa only [formalRowValue, ← hf] using he
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      change seriesAt (-1 : ℚ) ((Polynomial.C ((-1 : ℤ) ^ p *
        ((j.val + 1).ascFactorial p : ℤ)) * Polynomial.X ^ M * polePolynomial c j).map
          (Int.castRingHom ℚ)) * solutionWithInitial x (j.val + p + 1) = _
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
        map_mul, map_pow, seriesAt_C, seriesAt_X_eq_localW, localW, one_mul]
      simp only [map_neg, map_one, map_natCast, sub_eq_add_neg]

end EvenBeta
