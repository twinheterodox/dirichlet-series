module

/- Adapted from beta-4-22-irrationality, Beta22/Rank/IndepOutline.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Rank.Interfaces

@[expose] public section

noncomputable section

namespace Beta38.Rank.IN

open Polynomial Beta38

section Defs

variable {K : Type*} [Field K] [CharZero K]

def numG (b j : ℕ) : K[X] := Dpoly b ^ (5 - j) * Dpoly (b + 1) ^ j

def denG (a : Fin 34 → ℕ) : K[X] := ∏ i, Dhpoly (a i)

def testG (b j : ℕ) (a : Fin 34 → ℕ) : K[X] →ₗ[K] RatFunc K where
  toFun P := algebraMap K[X] (RatFunc K) (numG b j * P.comp (X ^ 2)) /
    algebraMap K[X] (RatFunc K) (denG a)
  map_add' P Q := by
    simp only [Polynomial.add_comp, mul_add, map_add, add_div]
  map_smul' c P := by
    rw [RingHom.id_apply, RatFunc.smul_eq_C_mul, Polynomial.smul_comp, mul_smul_comm,
      Polynomial.smul_eq_C_mul, map_mul, RatFunc.algebraMap_C]
    ring

def cObs (b k : ℕ) : RatFunc K →ₗ[K] K :=
  ∑ c ∈ Finset.Ico (-(b : ℤ)) b,
    ((-1 : K) ^ (c.natAbs + 1) * 2 ^ (2 * k) * ((2 * k - 1).choose 4 : K)) •
      coeffAt (halfPt c) (-((2 * k - 4 : ℕ) : ℤ))

def rObs (b : ℕ) : RatFunc K →ₗ[K] K :=
  -∑ c ∈ Finset.Ico (-(b : ℤ)) b, ∑ l ∈ Finset.Icc 1 34,
    ((-1 : K) ^ (c.natAbs + 1) * 2 ^ (l + 4) * ((l + 3).choose 4 : K) *
        partialBeta ((b : ℤ) - c).toNat (l + 4)) •
      coeffAt (halfPt c) (-(l : ℤ))

def obsFam (b : ℕ) : Fin 18 → RatFunc K →ₗ[K] K :=
  Fin.cons (rObs b) (fun i : Fin 17 => cObs b (i.val + 3))

def BG (b j : ℕ) (a : Fin 34 → ℕ) : K[X] :=
  X * (X + 1) * (X + C (2 * (b : K) + 2)) ^ (5 - j) * (X + C (2 * (b : K) + 4)) ^ j *
    ∏ i, (X - C (2 * (a i : K) - 1))

def relG (b j : ℕ) (a : Fin 34 → ℕ) : K[X] := (pearsonOp (BG b j a) 1).comp (C 4 * X)

def momVec (b j : ℕ) (a : Fin 34 → ℕ) : Fin 18 → Fin 20 → K :=
  fun i => initialMoments ((obsFam b i).comp (testG b j a))

def Admissible (b j : ℕ) (a : Fin 34 → ℕ) : Prop :=
  j ≤ 5 ∧ (∀ i, 1 ≤ a i ∧ a i ≤ b) ∧ 5 * b + j + 23 ≤ ∑ i, a i

end Defs

def PearsonGenProp : Prop :=
  ∀ (b j : ℕ) (a : Fin 34 → ℕ), Admissible b j a →
    ∀ i : Fin 18, (obsFam (K := ℝ) b i) (testG b j a (relG b j a)) = 0

def StepAProp : Prop :=
  ∀ (b : ℕ) (a : Fin 34 → ℕ) (i : Fin 34), Admissible b 0 a → a i < b →
    (LinearIndependent ℝ (momVec (K := ℝ) b 0 (Function.update a i (a i + 1))) ↔
      LinearIndependent ℝ (momVec (K := ℝ) b 0 a))

def StepBProp : Prop :=
  ∀ (b j : ℕ) (a : Fin 34 → ℕ), j < 5 → Admissible b (j + 1) a →
    (LinearIndependent ℝ (momVec (K := ℝ) b (j + 1) a) ↔ LinearIndependent ℝ (momVec (K := ℝ) b j a))

def WindowProp : Prop :=
  ∀ (b : ℕ) (a : Fin 34 → ℕ), Admissible b 5 a → momVec (K := ℝ) b 5 a = momVec (b + 1) 0 a

def SeedProp : Prop := LinearIndependent ℝ (momVec (K := ℝ) 1 0 (fun _ => 1))

def FamilyIndepProp : Prop :=
  ∀ (b : ℕ) (a : Fin 34 → ℕ), 1 ≤ b → Admissible b 0 a → LinearIndependent ℝ (momVec (K := ℝ) b 0 a)

def TargetLinkProp : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ i k, pieceVectors n i k =
    (normConst n : ℝ) * 4 ^ k.val * momVec (K := ℝ) (bN n) 0 (aN n) i k

end Beta38.Rank.IN
