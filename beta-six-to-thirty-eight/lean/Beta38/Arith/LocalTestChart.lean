module

/- Adapted from beta-4-22-irrationality, Beta22/Arith/LocalTestChart.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Arith.LocalClassSum
public import Beta38.Arith.LocalCount

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Beta38.Arith.LO

open Polynomial Finset

variable {p : ℕ} [Fact p.Prime]

theorem val_two (hp2 : p ≠ 2) : padicValRat p (2 : ℚ) = 0 := by
  have h : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).mp h)
  have : padicValRat p ((2 : ℕ) : ℚ) = 0 := by
    rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd h]; rfl
  simpa using this

theorem val_half_int (hp2 : p ≠ 2) (x : ℤ) (hx : x ≠ 0) :
    padicValRat p ((x : ℚ) / 2) = padicValRat p (x : ℚ) := by
  rw [padicValRat.div (by exact_mod_cast hx) two_ne_zero, val_two hp2, sub_zero]

theorem halfPt_add_int (c j : ℤ) : halfPt c + (j : ℚ) = ((2 * c + 1 + 2 * j : ℤ) : ℚ) / 2 := by
  simp only [halfPt]; push_cast; ring

theorem halfPt_sub_halfPt (c c' : ℤ) : halfPt c - halfPt c' = ((c : ℚ) - c') := by
  simp only [halfPt]; ring

theorem valRat_int_nonneg (x : ℤ) : 0 ≤ padicValRat p (x : ℚ) := by
  rw [padicValRat.of_int]; exact Int.natCast_nonneg _

theorem one_le_valRat_of_dvd {x : ℤ} (hx : x ≠ 0) (h : (p : ℤ) ∣ x) : 1 ≤ padicValRat p (x : ℚ) := by
  rw [padicValRat.of_int]
  have := (padicValInt_dvd_iff 1 x).mp (by simpa using h)
  rcases this with h | h
  · exact absurd h hx
  · exact_mod_cast h

theorem valRat_eq_zero_of_not_dvd {x : ℤ} (h : ¬ (p : ℤ) ∣ x) : padicValRat p (x : ℚ) = 0 := by
  rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd h]; rfl

theorem testRat_slower (n : ℕ) (c : ℤ) (B w : ℤ) (wz wp : ℤ → ℤ) (P : ℚ[X])
    (hz : ∀ j ∈ Icc (-(bN n : ℤ)) (bN n), wz j ≤ B ∧ wz j ≤ padicValRat p (halfPt c + (j : ℚ)))
    (hpc : B ≤ wp c)
    (hpo : ∀ i, ∀ c' ∈ blk n i, c' ≠ c →
      padicValRat p ((c : ℚ) - c') ≤ B ∧ padicValRat p ((c : ℚ) - c') ≤ wp c')
    (hP : SLower p (halfPt c) B w (algebraMap ℚ[X] (RatFunc ℚ) (P.comp (X ^ 2)))) :
    SLower p (halfPt c) B (padicValRat p (normConst n : ℚ) + 5 * ∑ j ∈ Icc (-(bN n : ℤ)) (bN n), wz j + w -
      ∑ i, ∑ c' ∈ blk n i, wp c') (testRat n P) := by
  rw [testRat_factor]
  have hN : SLower p (halfPt c) B (padicValRat p (normConst n : ℚ)) (RatFunc.C (normConst n : ℚ)) :=
    SLower.const (Or.inr le_rfl)
  have hnum : SLower p (halfPt c) B (∑ j ∈ Icc (-(bN n : ℤ)) (bN n), wz j)
      (∏ j ∈ Icc (-(bN n : ℤ)) (bN n), algebraMap ℚ[X] (RatFunc ℚ) (X + C (j : ℚ))) := by
    apply SLower.prod
    intro j hj
    rw [X_add_C_eq]
    apply SLower.linear _ _ _ _ _ (hz j hj).1
    right
    have : halfPt c - (((-j : ℤ)) : ℚ) = halfPt c + (j : ℚ) := by push_cast; ring
    rw [this]; exact (hz j hj).2
  have hden : SLower p (halfPt c) B (-∑ i, ∑ c' ∈ blk n i, wp c')
      (∏ i, ∏ c' ∈ Ico (-(aN n i : ℤ)) (aN n i), (algebraMap ℚ[X] (RatFunc ℚ) (X - C (halfPt c')))⁻¹) := by
    rw [← Finset.sum_neg_distrib]
    apply SLower.prod
    intro i _
    rw [← Finset.sum_neg_distrib]
    apply SLower.prod
    intro c' hc'
    by_cases hcc : c' = c
    · subst hcc
      exact (SLower.inv_self _ B).mono (by omega)
    · have hne : halfPt c' ≠ (halfPt c : ℚ) := fun h => hcc (halfPt_injective h)
      have h := SLower.inv_linear (p := p) (halfPt c) (halfPt c') hne B
        (by rw [halfPt_sub_halfPt]; exact (hpo i c' hc' hcc).1)
      rw [halfPt_sub_halfPt] at h
      exact h.mono (by have := (hpo i c' hc' hcc).2; omega)
  have h := ((hN.mul (hnum.pow 5)).mul hP).mul hden
  convert h using 1
  push_cast; ring

theorem SLower.ptProd_halfPt (c B : ℤ) (S : Finset ℤ) (u : ℤ → ℤ)
    (hu : ∀ x ∈ S, u x ≤ B ∧ (x = c ∨ u x ≤ padicValRat p ((c : ℚ) - x))) :
    SLower p (halfPt c) B (∑ x ∈ S, u x) (algebraMap ℚ[X] (RatFunc ℚ) (ptProd S halfPt)) := by
  unfold ptProd
  rw [map_prod]
  apply SLower.prod
  intro x hx
  apply SLower.linear _ _ _ _ _ (hu x hx).1
  rw [halfPt_sub_halfPt]
  rcases (hu x hx).2 with h | h
  · left; subst h; ring
  · right; exact h

theorem Bp_comp (i : ℕ) : (Bp i).comp (X ^ 2) = ptProd (Ico (-(i : ℤ)) i) halfPt := by
  rw [← Dhpoly_eq_ptProd]
  simp only [Bp, Dhpoly, Polynomial.prod_comp, sub_comp, X_comp, C_comp]

theorem slower_Bp (c B : ℤ) (hB : 0 ≤ B) (i : ℕ) :
    SLower p (halfPt c) B 0 (algebraMap ℚ[X] (RatFunc ℚ) ((Bp i).comp (X ^ 2))) := by
  rw [Bp_comp]
  have h := SLower.ptProd_halfPt (p := p) c B (Ico (-(i : ℤ)) i) (fun _ => 0) (fun x _ => ⟨hB, by
    right
    have := valRat_int_nonneg (p := p) (c - x)
    push_cast at this
    exact this⟩)
  simpa using h

theorem slower_BpBp (c B : ℤ) (hB : 0 ≤ B) (i j : ℕ) :
    SLower p (halfPt c) B 0 (algebraMap ℚ[X] (RatFunc ℚ) ((Bp i * Bp j).comp (X ^ 2))) := by
  rw [mul_comp, map_mul]
  simpa using (slower_Bp (p := p) c B hB i).mul (slower_Bp c B hB j)

theorem SLower.linear_half (hp2 : p ≠ 2) (c : ℤ) (t : ℚ) (x : ℤ) (hx : halfPt c - t = (x : ℚ) / 2)
    (hx0 : x ≠ 0) (B : ℤ) (w : ℕ) (hw : w ≤ 1) (hdvd : w = 1 → (p : ℤ) ∣ x) (hB : (w : ℤ) ≤ B) :
    SLower p (halfPt c) B w (algebraMap ℚ[X] (RatFunc ℚ) (X - C t)) := by
  apply SLower.linear _ _ _ _ _ hB
  right
  rw [hx, val_half_int hp2 x hx0]
  rcases Nat.lt_or_ge w 1 with h | h
  · have : w = 0 := by omega
    subst this; simp
  · have : w = 1 := by omega
    subst this
    simpa using one_le_valRat_of_dvd hx0 (hdvd rfl)

theorem Q_comp (r : ℚ) (k : ℕ) :
    ((X - C (r ^ 2)) ^ k).comp (X ^ 2) = ((X - C r) * (X - C (-r))) ^ k := by
  rw [pow_comp, sub_comp, X_comp, C_comp]
  congr 1
  simp only [C_neg, C_pow]
  ring

theorem SLower.Q_chart (hp2 : p ≠ 2) (c ρ : ℤ) (k : ℕ)
    (h : (p : ℤ) ∣ 2 * c + 1 - 2 * ρ ∨ (p : ℤ) ∣ 2 * c + 1 + 2 * ρ) :
    SLower p (halfPt c) 1 k (algebraMap ℚ[X] (RatFunc ℚ) (((X - C ((ρ : ℚ) ^ 2)) ^ k).comp (X ^ 2))) := by
  rw [Q_comp, map_pow, map_mul]
  have e1 : halfPt c - (ρ : ℚ) = ((2 * c + 1 - 2 * ρ : ℤ) : ℚ) / 2 := by simp only [halfPt]; push_cast; ring
  have e2 : halfPt c - (-(ρ : ℚ)) = ((2 * c + 1 + 2 * ρ : ℤ) : ℚ) / 2 := by simp only [halfPt]; push_cast; ring
  have n1 : (2 * c + 1 - 2 * ρ : ℤ) ≠ 0 := by omega
  have n2 : (2 * c + 1 + 2 * ρ : ℤ) ≠ 0 := by omega
  have hprod : SLower p (halfPt c) 1 1
      (algebraMap ℚ[X] (RatFunc ℚ) (X - C (ρ : ℚ)) * algebraMap ℚ[X] (RatFunc ℚ) (X - C (-(ρ : ℚ)))) := by
    rcases h with h | h
    · have h1 := SLower.linear_half (p := p) hp2 c _ _ e1 n1 1 1 le_rfl (fun _ => h) (by norm_num)
      have h2 := SLower.linear_half (p := p) hp2 c _ _ e2 n2 1 0 (by norm_num) (by simp) (by norm_num)
      simpa using h1.mul h2
    · have h1 := SLower.linear_half (p := p) hp2 c _ _ e1 n1 1 0 (by norm_num) (by simp) (by norm_num)
      have h2 := SLower.linear_half (p := p) hp2 c _ _ e2 n2 1 1 le_rfl (fun _ => h) (by norm_num)
      simpa using h1.mul h2
  simpa using hprod.pow k

theorem padicValNat_finprod {ι : Type*} (s : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
    multiplicity p (∏ i ∈ s, f i) = ∑ i ∈ s, multiplicity p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, Nat.multiplicity_mul (hf i (mem_insert_self _ _))
      (prod_ne_zero_iff.mpr (fun j hj => hf j (mem_insert_of_mem hj))),
      ih (fun j hj => hf j (mem_insert_of_mem hj))]

theorem val_normConst (n : ℕ) :
    padicValRat p (normConst n) = (∑ i, (multiplicity p (2 * aN n i).factorial : ℤ)) -
      5 * (multiplicity p (2 * bN n + 1).factorial : ℤ) := by
  unfold normConst
  have h1 : (∏ i, ((2 * aN n i).factorial : ℚ)) = ((∏ i, (2 * aN n i).factorial : ℕ) : ℚ) := by push_cast; rfl
  rw [h1, padicValRat.div (by positivity) (by positivity), padicValRat.pow,
    padicValRat.of_nat, padicValRat.of_nat,
    padicValNat_finprod _ _ (fun i _ => Nat.factorial_ne_zero _)]
  push_cast; ring

theorem val_factorial_large (N : ℕ) (hN : N < p ^ 2) : (multiplicity p N.factorial : ℤ) = ((N / p : ℕ) : ℤ) := by
  rw [legendre N 1 hN]
  simp

theorem val_normConst_large (n : ℕ) (hp : 2 * bN n + 1 < p ^ 2) : padicValRat p (normConst n) = nuP p n := by
  rw [val_normConst, nuP, val_factorial_large _ hp]
  have hs : ∀ i, (multiplicity p (2 * aN n i).factorial : ℤ) = ((2 * aN n i / p : ℕ) : ℤ) := by
    intro i
    apply val_factorial_large
    have := aN_le_bN n i
    omega
  simp only [hs]

end Beta38.Arith.LO
