module

/- Adapted from beta-4-22-irrationality, Beta22/Rank/Interfaces.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Defs

@[expose] public section

noncomputable section

namespace Beta38.Rank

open Polynomial

section Generic

variable {K : Type*} [Field K]

def oddCompress : K[X] →ₗ[K] K[X] where
  toFun f := Polynomial.contract 2 f.divX
  map_add' f g := by
    ext j
    simp [Polynomial.coeff_contract, Polynomial.coeff_divX]
  map_smul' a f := by
    ext j
    simp [Polynomial.coeff_contract, Polynomial.coeff_divX]

def pearsonOp (B : K[X]) : K[X] →ₗ[K] K[X] where
  toFun q := (2 : K) • oddCompress (B * q.comp ((X + 1) ^ 2))
  map_add' f g := by simp [Polynomial.add_comp, mul_add, smul_add]
  map_smul' a f := by
    simp only [Polynomial.smul_comp, mul_smul_comm, map_smul, smul_smul, RingHom.id_apply]
    rw [mul_comm]

def IsFinitePearson (B : K[X]) (U : K[X] →ₗ[K] K) : Prop :=
  (∃ p : K[X], p ≠ 0 ∧ ∀ f : K[X], U (p * f) = 0) ∧
  (∀ f : K[X], U (f.comp (-X)) = -U f) ∧
  ∀ q : K[X], U (B * q.comp ((X + 1) ^ 2)) = 0

def momentHankel (L : K[X] →ₗ[K] K) (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
  fun i j => L (X ^ (i.val + j.val))

def initialMoments (L : K[X] →ₗ[K] K) : Fin 20 → K :=
  fun j => L (X ^ j.val)

def liftedInitialMoments (U : K[X] →ₗ[K] K) : Fin 20 → K :=
  fun j => U (X * expand K 2 (X ^ j.val))

def Bpoly (n : ℕ) : K[X] :=
  X * (X + 1) * (X + C (2 * (bN n : K) + 2)) ^ 5 * ∏ i, (X - C (2 * (aN n i : K) - 1))

def physL (L : K[X] →ₗ[K] K) : K[X] →ₗ[K] K where
  toFun q := L (q.comp (C 4 * X))
  map_add' p q := by simp [Polynomial.add_comp]
  map_smul' c p := by simp [Polynomial.smul_comp]

end Generic

def GenericRankProp : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (L : K[X] →ₗ[K] K) (B : K[X]) (m : ℕ),
    B.natDegree ≤ 41 →
    (∀ j : ℕ, j + 20 ≤ 2 * m → L (pearsonOp B (X ^ j)) = 0) →
    (∀ U : K[X] →ₗ[K] K, IsFinitePearson B U → liftedInitialMoments U ≠ initialMoments L) →
    m + 1 - 10 ≤ (momentHankel L m).rank

def GramRankProp : Prop :=
  ∀ (L : ℝ[X] →ₗ[ℝ] ℝ) (N : ℕ),
    (Matrix.of fun i j : Fin (N + 1) => L (basisE i.val * basisE j.val)).rank =
      (momentHankel (physL L) N).rank

def MinorSelectProp : Prop :=
  ∀ (N k : ℕ) (A : Matrix (Fin N) (Fin N) ℝ), k ≤ A.rank →
    ∃ rows cols : Fin k ↪ Fin N, (A.submatrix rows cols).det ≠ 0

def PearsonRelProp : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ j : ℕ, j + 20 ≤ 2 * Nn n →
    physL (rPart n : ℝ[X] →ₗ[ℝ] ℝ) (pearsonOp (Bpoly n) (X ^ j)) = 0 ∧
    ∀ k ∈ Finset.Icc 3 19, physL (cPart n k : ℝ[X] →ₗ[ℝ] ℝ) (pearsonOp (Bpoly n) (X ^ j)) = 0

def ClassifyProp : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ U : ℝ[X] →ₗ[ℝ] ℝ, IsFinitePearson (Bpoly n) U →
    ∃ γ : Fin 17 → ℝ, liftedInitialMoments U =
      ∑ i, γ i • initialMoments (physL (cPart n (i.val + 3) : ℝ[X] →ₗ[ℝ] ℝ))

def pieceVectors (n : ℕ) : Fin 18 → Fin 20 → ℝ :=
  Fin.cons (initialMoments (physL (rPart n : ℝ[X] →ₗ[ℝ] ℝ)))
    (fun i : Fin 17 => initialMoments (physL (cPart n (i.val + 3) : ℝ[X] →ₗ[ℝ] ℝ)))

def IndepProp : Prop :=
  ∀ n : ℕ, 1 ≤ n → LinearIndependent ℝ (pieceVectors n)

end Beta38.Rank
