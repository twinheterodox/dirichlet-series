module

/- Adapted from beta-4-22-irrationality, Beta22/Defs.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Mathlib
public import BetaIrrational.Defs
public import Beta38.Statement

@[expose] public section

noncomputable section

namespace Beta38

open Polynomial
open scoped LaurentSeries PowerSeries RatFunc

def profileA : Fin 34 → ℕ :=
  ![557, 557, 557, 557, 557, 557, 557, 556, 556, 556, 556, 556, 556, 556, 555, 555, 554, 550, 545, 538, 531, 524, 518, 512, 508, 504, 499, 495, 489, 481, 472, 462, 453, 443]

def bN (n : ℕ) : ℕ := 1000 * n

def aN (n : ℕ) (i : Fin 34) : ℕ := profileA i * n

def Nn (n : ℕ) : ℕ := 4700 * n

def Kn (n : ℕ) : ℕ := 4700 * n - 10

def normConst (n : ℕ) : ℚ :=
  (∏ i, ((2 * aN n i).factorial : ℚ)) / ((2 * bN n + 1).factorial : ℚ) ^ 5

section Poly

variable {K : Type*} [Field K]

def Dpoly (b : ℕ) : K[X] := ∏ j ∈ Finset.Icc (-(b : ℤ)) b, (X + C (j : K))

def Dhpoly (a : ℕ) : K[X] := ∏ j ∈ Finset.range a, (X ^ 2 - C (((j : K) + 1 / 2) ^ 2))

def numPoly (n : ℕ) : K[X] := Dpoly (bN n) ^ 5

def denPoly (n : ℕ) : K[X] := ∏ i, Dhpoly (aN n i)

def basisE (i : ℕ) : K[X] :=
  C (1 / ((2 * i).factorial : K)) * ∏ a ∈ Finset.range i, (X - C (((a : K) + 1 / 2) ^ 2))

end Poly

def testFn (n : ℕ) (P : ℝ[X]) (x : ℝ) : ℝ :=
  (normConst n : ℝ) * ((numPoly n : ℝ[X]).eval x / (denPoly n : ℝ[X]).eval x) * P.eval (x ^ 2)

def F (n : ℕ) (P : ℝ[X]) : ℝ :=
  ∑' r : ℕ, (-1 : ℝ) ^ (r + bN n + 1) *
    (iteratedDeriv 4 (testFn n P) ((r + bN n + 1 : ℕ) : ℝ) / 24)

def Hmat (n : ℕ) : Matrix (Fin (Nn n)) (Fin (Nn n)) ℝ :=
  fun i j => F n (basisE i.val * basisE j.val)

section Laurent

variable {K : Type*} [Field K] [CharZero K]

def ratShift (a : K) : RatFunc K →ₐ[K] RatFunc K :=
  RatFunc.mapAlgHom (Polynomial.taylorAlgHom a)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (Polynomial.taylor_injective a))

omit [CharZero K] in
theorem ratShift_fraction (a : K) (p q : K[X]) :
    ratShift a (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) =
      algebraMap K[X] (RatFunc K) (p.taylor a) / algebraMap K[X] (RatFunc K) (q.taylor a) :=
  RatFunc.map_apply_div (Polynomial.taylorAlgHom a)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (Polynomial.taylor_injective a)) p q

omit [CharZero K] in
theorem ratShift_polynomial (a : K) (p : K[X]) :
    ratShift a (algebraMap K[X] (RatFunc K) p) = algebraMap K[X] (RatFunc K) (p.taylor a) := by
  simpa using ratShift_fraction a p 1

def laurentAt (a : K) : RatFunc K →+* K⸨X⸩ :=
  (algebraMap (RatFunc K) K⸨X⸩).comp (ratShift a).toRingHom

theorem laurentAt_C (a c : K) : laurentAt a (RatFunc.C c) = HahnSeries.C c := by
  change algebraMap (RatFunc K) K⸨X⸩ (ratShift a (algebraMap K[X] (RatFunc K) (C c))) = _
  rw [ratShift_polynomial, Polynomial.taylor_C]
  rw [← IsScalarTower.algebraMap_apply K[X] (RatFunc K) K⸨X⸩]
  simp

def coeffAt (a : K) (j : ℤ) : RatFunc K →ₗ[K] K where
  toFun f := (laurentAt a f).coeff j
  map_add' f g := by simp
  map_smul' c f := by
    change (laurentAt a (c • f)).coeff j = c * (laurentAt a f).coeff j
    rw [RatFunc.smul_eq_C_mul, map_mul, laurentAt_C]
    simp

def testRat (n : ℕ) : K[X] →ₗ[K] RatFunc K where
  toFun P := RatFunc.C (normConst n : K) *
    (algebraMap K[X] (RatFunc K) (numPoly n * P.comp (X ^ 2)) /
      algebraMap K[X] (RatFunc K) (denPoly n))
  map_add' P Q := by
    simp only [Polynomial.add_comp, mul_add, map_add, add_div]
  map_smul' c P := by
    rw [RingHom.id_apply, RatFunc.smul_eq_C_mul, Polynomial.smul_comp, mul_smul_comm,
      Polynomial.smul_eq_C_mul, map_mul, RatFunc.algebraMap_C]
    ring

def halfPt (c : ℤ) : K := (c : K) + 1 / 2

def partialBeta (k s : ℕ) : K := ∑ l ∈ Finset.range k, (-1 : K) ^ l / (2 * (l : K) + 1) ^ s

def cPart (n j : ℕ) : K[X] →ₗ[K] K :=
  ∑ c ∈ Finset.Ico (-(bN n : ℤ)) (bN n),
    ((-1 : K) ^ (c.natAbs + 1) * 2 ^ (2 * j) * ((2 * j - 1).choose 4 : K)) •
      (coeffAt (halfPt c) (-((2 * j - 4 : ℕ) : ℤ))).comp (testRat n)

def rPart (n : ℕ) : K[X] →ₗ[K] K :=
  -∑ c ∈ Finset.Ico (-(bN n : ℤ)) (bN n), ∑ l ∈ Finset.Icc 1 34,
    ((-1 : K) ^ (c.natAbs + 1) * 2 ^ (l + 4) * ((l + 3).choose 4 : K) *
        partialBeta ((bN n : ℤ) - c).toNat (l + 4)) •
      (coeffAt (halfPt c) (-(l : ℤ))).comp (testRat n)

end Laurent

end Beta38
