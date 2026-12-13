module

/- Adapted from beta-4-22-irrationality, Beta22/Ident/Map.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Ident.Test

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Beta38.Ident

open Polynomial

section Map

variable {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L]

theorem map_two' (f : K →+* L) : f 2 = 2 := map_ofNat f 2

theorem halfPt_map (f : K →+* L) (c : ℤ) : f (halfPt c) = halfPt c := by
  simp [halfPt, map_two']

theorem partialBeta_map (f : K →+* L) (k s : ℕ) : f (partialBeta k s) = partialBeta k s := by
  simp [partialBeta, map_two']

theorem Dpoly_map (f : K →+* L) (b : ℕ) : (Dpoly (K := K) b).map f = Dpoly b := by
  simp [Dpoly, Polynomial.map_prod]

theorem Dhpoly_map (f : K →+* L) (a : ℕ) : (Dhpoly (K := K) a).map f = Dhpoly a := by
  simp [Dhpoly, Polynomial.map_prod, map_two']

theorem numPoly_map (f : K →+* L) (n : ℕ) : (numPoly (K := K) n).map f = numPoly n := by
  simp [numPoly, Dpoly_map]

theorem denPoly_map (f : K →+* L) (n : ℕ) : (denPoly (K := K) n).map f = denPoly n := by
  simp [denPoly, Polynomial.map_prod, Dhpoly_map]

theorem basisE_map' (f : K →+* L) (i : ℕ) : (basisE (K := K) i).map f = basisE i := by
  simp [basisE, Polynomial.map_prod, map_two']

theorem testRat_map (f : K →+* L) (n : ℕ) (P : K[X]) :
    ratMap f (testRat n P) = testRat n (P.map f) := by
  rw [testRat_fraction, testRat_fraction, ratMap_fraction]
  simp [Polynomial.map_mul, Polynomial.map_comp, numPoly_map, denPoly_map]

theorem coeffAt_testRat_map (f : K →+* L) (n : ℕ) (P : K[X]) (c j : ℤ) :
    coeffAt (halfPt c) j (testRat n (P.map f)) = f (coeffAt (halfPt c) j (testRat n P)) := by
  rw [← testRat_map, ← coeffAt_map, halfPt_map]

theorem rPart_map' (f : K →+* L) (n : ℕ) (P : K[X]) : rPart n (P.map f) = f (rPart n P) := by
  simp only [rPart, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, smul_eq_mul, map_neg, map_sum, map_mul, map_pow, map_neg, map_one,
    map_natCast, map_ofNat, partialBeta_map, coeffAt_testRat_map]

theorem cPart_map' (f : K →+* L) (n j : ℕ) (P : K[X]) : cPart n j (P.map f) = f (cPart n j P) := by
  simp only [cPart, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, smul_eq_mul, map_sum, map_mul, map_pow, map_neg, map_one,
    map_natCast, map_ofNat, coeffAt_testRat_map]

end Map

theorem map_prop : MapProp :=
  ⟨fun n P => rPart_map' _ n P, fun n j P => cPart_map' _ n j P, fun i => basisE_map' _ i⟩

theorem basisE_natDegree_le {K : Type*} [Field K] (i : ℕ) : (basisE (K := K) i).natDegree ≤ i := by
  unfold basisE
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_prod_of_monic _ _ (fun a _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  exact le_refl _

end Beta38.Ident
