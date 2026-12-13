module

/- Adapted from beta-4-22-irrationality, Beta22/Rank/IndepSeedTest.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Rank.IndepObs

@[expose] public section

noncomputable section

namespace Beta38.Rank.IN

open Polynomial Beta38

variable {K : Type*} [Field K] [CharZero K]

set_option linter.unusedSectionVars false

abbrev one34 : Fin 34 → ℕ := fun _ => 1

def Fseed (sp : ℕ → K) : RatFunc K :=
  ∑ l ∈ Finset.range 34, (sp l • pole (halfPt 0 : K) (l + 1) +
    ((-1 : K) ^ l * sp l) • pole (halfPt (-1) : K) (l + 1))

def RHSpoly (sp : ℕ → K) : K[X] :=
  ∑ l ∈ Finset.range 34, (C (sp l) * (X - C (1 / 2 : K)) ^ (33 - l) * (X + C (1 / 2 : K)) ^ 34 +
    C ((-1 : K) ^ l * sp l) * (X + C (1 / 2 : K)) ^ (33 - l) * (X - C (1 / 2 : K)) ^ 34)

theorem denG_one : denG (K := K) one34 = (X - C (1 / 2 : K)) ^ 34 * (X + C (1 / 2 : K)) ^ 34 := by
  show ∏ _i : Fin 34, Dhpoly (K := K) 1 = _
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Dhpoly, ← mul_pow]
  congr 1
  simp only [Finset.range_one, Finset.prod_singleton, Nat.cast_zero, zero_add]
  rw [show (X ^ 2 - C ((1 / 2 : K) ^ 2) : K[X]) = (X - C (1 / 2)) * (X + C (1 / 2)) by
    rw [map_pow]; ring]

theorem numG_one : numG (K := K) 1 0 = (X * (X ^ 2 - 1)) ^ 5 := by
  rw [numG, pow_zero, mul_one, Nat.sub_zero, Dpoly]
  have e : Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) = {-1, 0, 1} := by decide
  rw [e]
  simp
  ring

theorem rf_add (p q : K[X]) : rf (p + q) = rf p + rf q := map_add _ _ _
theorem rf_mul (p q : K[X]) : rf (p * q) = rf p * rf q := map_mul _ _ _
theorem rf_pow (p : K[X]) (n : ℕ) : rf (p ^ n) = rf p ^ n := map_pow _ _ _
theorem rf_sum (s : Finset ℕ) (f : ℕ → K[X]) : rf (∑ i ∈ s, f i) = ∑ i ∈ s, rf (f i) := map_sum _ _ _
theorem rf_C (x : K) : rf (C x) = RatFunc.C x := RatFunc.algebraMap_C x

theorem Fseed_eq (sp : ℕ → K) :
    Fseed sp = rf (RHSpoly sp) / rf ((X - C (1 / 2 : K)) ^ 34 * (X + C (1 / 2 : K)) ^ 34) := by
  have hα : rf (X - C (1 / 2 : K)) ≠ 0 := RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero _)
  have hβ : rf (X + C (1 / 2 : K)) ≠ 0 := RatFunc.algebraMap_ne_zero (X_add_C_ne_zero _)
  rw [Fseed, RHSpoly, rf_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro l hl
  have hl' : l < 34 := Finset.mem_range.mp hl
  have h0 : (halfPt 0 : K) = 1 / 2 := by simp [halfPt]
  have h1 : (halfPt (-1) : K) = -(1 / 2) := by simp [halfPt]; norm_num
  have hP0 : pole (halfPt 0 : K) (l + 1) = (rf (X - C (1 / 2 : K)))⁻¹ ^ (l + 1) := by
    rw [h0]; rfl
  have hP1 : pole (halfPt (-1) : K) (l + 1) = (rf (X + C (1 / 2 : K)))⁻¹ ^ (l + 1) := by
    rw [h1, pole, map_neg, sub_neg_eq_add]
  rw [hP0, hP1]
  set α := rf (X - C (1 / 2 : K)) with hαd
  set β := rf (X + C (1 / 2 : K)) with hβd
  rw [rf_add, rf_mul, rf_mul, rf_mul, rf_mul, rf_mul]
  simp only [rf_pow, rf_C, RatFunc.smul_eq_C_mul, ← hαd, ← hβd]
  rw [show (34 : ℕ) = (33 - l) + (l + 1) by omega]
  rw [inv_pow, inv_pow]
  field_simp
  ring

theorem testG_seed (P : K[X]) (sp : ℕ → K)
    (h : ∀ x : K, x ^ 5 * (x ^ 2 - 1) ^ 5 * P.eval (x ^ 2) =
      ∑ l ∈ Finset.range 34, (sp l * (x - 1 / 2) ^ (33 - l) * (x + 1 / 2) ^ 34 +
        (-1) ^ l * sp l * (x + 1 / 2) ^ (33 - l) * (x - 1 / 2) ^ 34)) :
    testG 1 0 one34 P = Fseed sp := by
  rw [Fseed_eq]
  change rf (numG 1 0 * P.comp (X ^ 2)) / rf (denG one34) = _
  rw [denG_one]
  congr 2
  apply Polynomial.funext
  intro x
  rw [numG_one, RHSpoly]
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_one, eval_comp, eval_finsetSum, eval_add,
    eval_C]
  rw [← h x]
  ring

def wRc (l : ℕ) : K :=
  2 ^ (l + 5) * ((l + 4).choose 4 : K) * (1 - (-1) ^ l * (1 - 1 / 3 ^ (l + 5)))

theorem rObs_Fseed (sp : ℕ → K) : rObs 1 (Fseed sp) = ∑ l ∈ Finset.range 34, sp l * wRc l := by
  rw [Fseed, map_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have hl' : l < 34 := Finset.mem_range.mp hl
  rw [map_add, map_smul, map_smul, rObs_pole 1 0 (l + 1) (by omega) (by omega),
    rObs_pole 1 (-1) (l + 1) (by omega) (by omega)]
  rw [ite_eq_left (by decide), ite_eq_left (by decide)]
  simp only [tR, wRc, smul_eq_mul]
  have e1 : (((1 : ℕ) : ℤ) - 0).toNat = 1 := by decide
  have e2 : (((1 : ℕ) : ℤ) - (-1)).toNat = 2 := by decide
  rw [e1, e2]
  simp only [partialBeta, Finset.sum_range_succ, Finset.sum_range_zero, Nat.add_assoc, Nat.reduceAdd]
  push_cast
  simp
  field_simp
  ring

theorem cObs_Fseed (sp : ℕ → K) (m : ℕ) (hm : 3 ≤ m) (hm' : m ≤ 19) :
    cObs 1 m (Fseed sp) = -2 * (2 ^ (2 * m) * ((2 * m - 1).choose 4 : K)) * sp (2 * m - 5) := by
  rw [Fseed, map_sum]
  rw [Finset.sum_eq_single (2 * m - 5)]
  · rw [map_add, map_smul, map_smul, cObs_pole 1 m hm, cObs_pole 1 m hm]
    rw [ite_eq_left ⟨by decide, by omega⟩, ite_eq_left ⟨by decide, by omega⟩]
    have hodd : (-1 : K) ^ (2 * m - 5) = -1 := by
      rw [show 2 * m - 5 = 2 * (m - 3) + 1 by omega, pow_succ, pow_mul]; simp
    simp only [sC, smul_eq_mul, hodd]
    simp
    ring
  · intro l _ hl
    rw [map_add, map_smul, map_smul, cObs_pole 1 m hm, cObs_pole 1 m hm]
    have : ¬ (l + 1 = 2 * m - 4) := by omega
    simp [this]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

def spOf (v : Fin 34 → K) (l : ℕ) : K := if h : l < 34 then v ⟨l, h⟩ else 0

theorem sum_spOf (v : Fin 34 → K) (g : ℕ → K → K) :
    ∑ l ∈ Finset.range 34, g l (spOf v l) = ∑ i : Fin 34, g i.val (v i) := by
  rw [← Fin.sum_univ_eq_sum_range (fun l => g l (spOf v l)) 34]
  apply Finset.sum_congr rfl
  intro i _
  simp [spOf, i.isLt]

end Beta38.Rank.IN
