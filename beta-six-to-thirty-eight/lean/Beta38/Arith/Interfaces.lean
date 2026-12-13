module

/- Adapted from beta-4-22-irrationality, Beta22/Arith/Interfaces.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Interfaces
public import Beta38.Analytic.Interfaces

@[expose] public section

noncomputable section

namespace Beta38.Arith

open Filter Topology Polynomial

def ratMat (n : ℕ) (z : Fin 17 → ℚ) : Matrix (Fin (Nn n)) (Fin (Nn n)) ℚ :=
  fun i j => rPart n (basisE i.val * basisE j.val) +
    ∑ k : Fin 17, z k * cPart n (k.val + 3) (basisE i.val * basisE j.val)

def RatIdentProp : Prop :=
  ∀ z : Fin 17 → ℚ, (∀ k : Fin 17, BetaIrr.dirichletBeta (2 * (k.val + 3)) = z k) →
    ∀ n : ℕ, 1 ≤ n → Hmat n = (ratMat n z).map (fun q : ℚ => (q : ℝ))

def TwoAdicProp : Prop :=
  ∀ z : Fin 17 → ℚ, ∃ E : ℕ → ℝ, Tendsto (fun n : ℕ => E n / (n : ℝ) ^ 2) atTop (𝓝 0) ∧
    ∀ n : ℕ, 1 ≤ n → ∀ rows cols : Fin (Kn n) ↪ Fin (Nn n),
      ((ratMat n z).submatrix rows cols).det ≠ 0 →
        -(20 * Analytic.Cc) * (1000 * (n : ℝ)) ^ 2 - E n ≤
          (padicValRat 2 ((ratMat n z).submatrix rows cols).det : ℝ)

def Zc (p n r : ℕ) : ℕ :=
  ((Finset.Icc (-(bN n : ℤ)) (bN n)).filter (fun m : ℤ => m ≡ (r : ℤ) [ZMOD p])).card

def poleCount (p a r : ℕ) : ℕ :=
  ((Finset.Ico (-(a : ℤ)) a).filter (fun c : ℤ => 2 * c + 1 ≡ 2 * (r : ℤ) [ZMOD p])).card

def Pc (p n r : ℕ) : ℕ := ∑ i, poleCount p (aN n i) r

def nodes (p n r : ℕ) : ℕ := poleCount p (aN n 0) r

def nuP (p n : ℕ) : ℤ := (∑ i, ((2 * aN n i / p : ℕ) : ℤ)) - 5 * ((2 * bN n + 1) / p : ℕ)

def lamC (p n r : ℕ) : ℤ := nuP p n + 5 * (Zc p n r : ℤ) - (Pc p n r : ℤ)

def gCost (p n r : ℕ) (m : ℕ) : ℤ :=
  if nodes p n r ≤ 1 then max ((m : ℤ) ^ 2 + lamC p n r * m) (nuP p n * m)
  else (m : ℤ) ^ 2 + (lamC p n r - 5) * m

def Hdual (p n r : ℕ) (T : ℤ) : ℤ :=
  (Finset.range (Pc p n r + 1)).sup' Finset.nonempty_range_add_one (fun m => T * m - gCost p n r m)

def factCharge (p n : ℕ) (rows cols : Fin (Kn n) ↪ Fin (Nn n)) : ℕ :=
  (∑ k, multiplicity p (2 * (rows k).val).factorial) + ∑ k, multiplicity p (2 * (cols k).val).factorial

def denZ (z : Fin 17 → ℚ) : ℕ := ∏ k, (z k).den

def LocalProp : Prop :=
  ∀ (z : Fin 17 → ℚ) (ε : ℝ), 0 < ε → ∃ (C₀ : ℤ → ℝ) (N₀ : ℕ), ∀ n : ℕ, N₀ ≤ n →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ε * (1000 * (n : ℝ)) < p → ∀ (T : ℤ) (rows cols : Fin (Kn n) ↪ Fin (Nn n)),
      ((ratMat n z).submatrix rows cols).det ≠ 0 →
        (T : ℝ) * (Kn n : ℝ) - (∑ r ∈ Finset.Icc 1 ((p - 1) / 2), (Hdual p n r T : ℝ)) -
            (factCharge p n rows cols : ℝ) - C₀ T ≤
          (padicValRat p ((ratMat n z).submatrix rows cols).det : ℝ)

def SmallPrimeProp : Prop :=
  ∀ (z : Fin 17 → ℚ) (n : ℕ), 1 ≤ n → ∀ p : ℕ, p.Prime → p ≠ 2 →
    ∀ rows cols : Fin (Kn n) ↪ Fin (Nn n), ((ratMat n z).submatrix rows cols).det ≠ 0 →
      -((Kn n : ℤ) * (38 * (Nat.log p (10000 * n) : ℤ) + multiplicity p (denZ z))) ≤
        padicValRat p ((ratMat n z).submatrix rows cols).det

def OddSumProp (Q : ℝ) : Prop :=
  ∀ z : Fin 17 → ℚ, ∃ E : ℕ → ℝ, Tendsto (fun n : ℕ => E n / (n : ℝ) ^ 2) atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop, ∀ rows cols : Fin (Kn n) ↪ Fin (Nn n),
      ((ratMat n z).submatrix rows cols).det ≠ 0 →
        (1000 * (n : ℝ)) ^ 2 * Q - E n ≤
          ∑ p ∈ (((ratMat n z).submatrix rows cols).det.num.natAbs *
              ((ratMat n z).submatrix rows cols).det.den).primeFactors.filter (· ≠ 2),
            (padicValRat p ((ratMat n z).submatrix rows cols).det : ℝ) * Real.log p

end Beta38.Arith
