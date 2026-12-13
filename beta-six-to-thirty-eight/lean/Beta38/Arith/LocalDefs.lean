module

/- Adapted from beta-4-22-irrationality, Beta22/Arith/LocalDefs.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Arith.LocalChart

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Beta38.Arith.LO

open Polynomial Finset

def Bp (i : ℕ) : ℚ[X] := ∏ a ∈ range i, (X - C (((a : ℚ) + 1 / 2) ^ 2))

abbrev win (n : ℕ) : Finset ℤ := Ico (-(bN n : ℤ)) (bN n)

abbrev blk (n : ℕ) (i : Fin 34) : Finset ℤ := Ico (-(aN n i : ℤ)) (aN n i)

abbrev kap (n : ℕ) (P : ℚ[X]) (c : ℤ) (l : ℕ) : ℚ := coeffAt (halfPt c) (-(l : ℤ)) (testRat n P)

def gam (z : Fin 17 → ℚ) (l : ℕ) : ℚ :=
  if h : l % 2 = 0 ∧ 2 ≤ l ∧ l ≤ 34 then z ⟨l / 2 - 1, by omega⟩ else 0

def W0 (n : ℕ) (z : Fin 17 → ℚ) (c : ℤ) (l : ℕ) : ℚ :=
  (-1 : ℚ) ^ (c.natAbs + 1) * 2 ^ (l + 4) * (gam z l - partialBeta ((bN n : ℤ) - c).toNat (l + 4))

def Lam (n : ℕ) (z : Fin 17 → ℚ) (P : ℚ[X]) : ℚ :=
  ∑ c ∈ win n, ∑ l ∈ Icc 1 34, ((l + 3).choose 4 : ℚ) * kap n P c l * W0 n z c l

def res (p : ℕ) (c : ℤ) : ℕ := ((2 * c + 1) * (((p + 1) / 2 : ℕ) : ℤ) % (p : ℤ)).toNat

def key (p : ℕ) (c : ℤ) : ℕ := min (res p c) (p - res p c)

def good (p n : ℕ) (c : ℤ) : Prop := key p c ≠ 0 ∧ nodes p n (key p c) ≤ 1

def swapSet (p n : ℕ) : Finset ℤ :=
  @Finset.filter _ (fun m => ∃ c ∈ Ico (-(aN n 0 : ℤ)) (aN n 0),
    c < m ∧ (p : ℤ) ∣ 2 * m - (2 * c + 1) ∧ good p n c) (Classical.decPred _) (Icc (-(bN n : ℤ)) (bN n))

def W (p n : ℕ) (z : Fin 17 → ℚ) (c : ℤ) (l : ℕ) : ℚ :=
  W0 n z c l + ∑ m ∈ swapSet p n, (-1 : ℚ) ^ m.natAbs / ((m : ℚ) - halfPt c) ^ (l + 4)

def classSet (p n ρ : ℕ) : Finset ℤ := (win n).filter (fun c => key p c = ρ)

def PhiL (p n : ℕ) (z : Fin 17 → ℚ) (ρ : ℕ) : ℚ[X] →ₗ[ℚ] ℚ :=
  ∑ c ∈ classSet p n ρ, ∑ l ∈ Icc 1 34,
    (((l + 3).choose 4 : ℚ) * W p n z c l) • (coeffAt (halfPt c) (-(l : ℤ))).comp (testRat n)

def Ann (p n ρ : ℕ) : ℚ[X] :=
  ∏ i, ∏ c ∈ (blk n i).filter (fun c => (p : ℤ) ∣ 2 * c + 1 - 2 * (ρ : ℤ)), (X - C (halfPt c ^ 2))

def H0 (p n : ℕ) (T : ℤ) : ℤ :=
  (range (Pc p n 0 + 1)).sup' nonempty_range_add_one (fun m => T * m - (lamC p n 0 - 4) * m)

def Zcnt (p n : ℕ) (c : ℤ) : ℕ := ((Icc (-(bN n : ℤ)) (bN n)).filter (fun j => (p : ℤ) ∣ 2 * c + 1 + 2 * j)).card

def Pcnt (p n : ℕ) (c : ℤ) : ℕ := ∑ i, ((blk n i).filter (fun c' => (p : ℤ) ∣ c' - c)).card

end Beta38.Arith.LO
