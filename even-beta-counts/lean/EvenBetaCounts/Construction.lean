module

public import EvenBetaCounts.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.NumberTheory.Chebyshev

@[expose] public section

namespace EvenBetaCounts

open Polynomial
open scoped BigOperators

/-- The integer class is treated separately: it includes both endpoints. -/
def nonintegralClasses (d : ℕ) : Finset ℕ :=
  (Finset.Ico 1 d).filter (fun a ↦ a.Coprime d)

theorem nonintegralClasses_card {d : ℕ} (hd : 1 < d) :
    (nonintegralClasses d).card = d.totient := by
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext a
  simp only [nonintegralClasses, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, ha⟩, hc⟩
    exact ⟨ha, hc.symm⟩
  · rintro ⟨ha, hc⟩
    refine ⟨⟨?_, ha⟩, hc.symm⟩
    by_contra h
    have : a = 0 := by omega
    subst a
    simp [hd.ne'] at hc

noncomputable def numerator (B r n : ℕ) : Polynomial ℚ :=
  (∏ j ∈ Finset.range ((2 * r + 4) * n + 1), (X + C ((j : ℚ) - (r * n : ℕ)))) *
    ∏ d ∈ Finset.Icc 2 B, ∏ a ∈ nonintegralClasses d,
      ∏ j ∈ Finset.range ((2 * r + 4) * n),
        (X + C ((j : ℚ) + (a : ℚ) / d - (r * n : ℕ)))

noncomputable def denominator (S n : ℕ) : Polynomial ℚ :=
  ∏ h ∈ Finset.range (n + 1), (X + C (4 * (h : ℚ))) ^ S

def classNormalizer (L d : ℕ) : ℕ := d ^ L *
  ∏ p ∈ d.primeFactors, p ^ ((L + (p - 2)) / (p - 1))

def normalizer (B L : ℕ) : ℕ := ∏ d ∈ Finset.Icc 1 B, classNormalizer L d ^ d.totient

def normalization (B r S n : ℕ) : ℚ :=
  4 ^ (S * n) * (normalizer B (2 * r + 4) : ℚ) ^ n *
    (Nat.factorial (n + 1) : ℚ) ^ S / (Nat.factorial n : ℚ) ^ (totientSum B * (2 * r + 4))

noncomputable def baseFunction (B r S n : ℕ) (t : ℚ) : ℚ :=
  normalization B r S n * (numerator B r n).eval t / (denominator S n).eval t

theorem classNormalizer_pos (L : ℕ) {d : ℕ} (hd : 0 < d) : 0 < classNormalizer L d := by
  apply Nat.mul_pos (pow_pos hd _)
  exact Finset.prod_pos (fun p hp ↦ pow_pos (Nat.mem_primeFactors.mp hp).1.pos _)

theorem classNormalizer_le (L : ℕ) {d : ℕ} (hd : 0 < d) :
    classNormalizer L d ≤ d ^ (2 * L) := by
  have hprod : (∏ p ∈ d.primeFactors, p ^ ((L + (p - 2)) / (p - 1))) ≤ d ^ L := by
    calc
      _ ≤ ∏ p ∈ d.primeFactors, p ^ L := by
        apply Finset.prod_le_prod
        intro p hp
        have h := (Nat.mem_primeFactors.mp hp).1.two_le
        apply pow_le_pow_right₀ (by omega)
        apply Nat.le_of_lt_succ
        apply (Nat.div_lt_iff_lt_mul (by omega)).2
        change L + (p - 2) < (L + 1) * (p - 1)
        rw [Nat.add_mul, one_mul]
        have hL : L ≤ L * (p - 1) := by
          simpa only [mul_one] using Nat.mul_le_mul_left L (show 1 ≤ p - 1 by omega)
        omega
      _ = (∏ p ∈ d.primeFactors, p) ^ L := Finset.prod_pow ..
      _ ≤ d ^ L := Nat.pow_le_pow_left (Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d)) _
  rw [show 2 * L = L + L by omega, pow_add]
  exact Nat.mul_le_mul_left _ hprod

theorem normalizer_pos (B L : ℕ) : 0 < normalizer B L := by
  exact Finset.prod_pos fun d hd ↦ pow_pos (classNormalizer_pos L (Finset.mem_Icc.mp hd).1) _

theorem normalizer_le (B L : ℕ) : normalizer B L ≤ B ^ (2 * L * totientSum B) := by
  unfold normalizer totientSum
  rw [Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod
  intro d hd
  have ⟨h1, h2⟩ := Finset.mem_Icc.mp hd
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  exact (classNormalizer_le L h1).trans (Nat.pow_le_pow_left h2 _)

/-- A grid point is a zero whenever the reflected interval contains it.
The fraction is reduced only after division with remainder. -/
theorem numerator_eval_grid {B r n b j : ℕ} (hb : 0 < b) (hbB : b ≤ B)
    (hj : j ≤ (2 * r + 4) * n * b) :
    (numerator B r n).eval ((r * n : ℕ) - (j : ℚ) / b) = 0 := by
  let t : ℚ := (r * n : ℕ) - (j : ℚ) / b
  let l := (2 * r + 4) * n
  let k := j / b
  let v := j % b
  have hkv : k * b + v = j := by simpa [k, v, mul_comm] using Nat.div_add_mod j b
  have hvb : v < b := Nat.mod_lt _ hb
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have he : (j : ℚ) / b = (k : ℚ) + (v : ℚ) / b := by
    apply (div_eq_iff hbq).2
    have H : (k : ℚ) * (b : ℚ) + (v : ℚ) = j := by exact_mod_cast hkv
    rw [add_mul, div_mul_cancel₀ _ hbq, H]
  change (evalRingHom t) (numerator B r n) = 0
  simp only [numerator, map_mul, map_prod, coe_evalRingHom, eval_add, eval_X, eval_C]
  have hkl : k ≤ l := by
    change j / b ≤ l
    exact (Nat.div_le_div_right hj).trans_eq (Nat.mul_div_cancel l hb)
  by_cases hv : v = 0
  · apply mul_eq_zero.mpr
    left
    apply Finset.prod_eq_zero (i := k) (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hkl))
    simp only [hv, Nat.cast_zero, zero_div, add_zero] at he
    dsimp only [t]
    rw [he]
    ring
  · have hlow : k < l := by
      by_contra hl
      have hm := Nat.mul_le_mul_right b (show l ≤ k by omega)
      change j ≤ l * b at hj
      omega
    let g := v.gcd b
    let a := v / g
    let d := b / g
    have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hb
    have ha : 0 < a := Nat.div_gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hv)
    have hvg : a * g = v := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have hbg : d * g = b := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
    have had : a < d := by
      by_contra h
      have := Nat.mul_le_mul_right g (show d ≤ a by omega)
      omega
    have hdb : d ≤ b := Nat.div_le_self _ _
    have hc : a.Coprime d := Nat.coprime_div_gcd_div_gcd hg
    have hdiv : (v : ℚ) / (b : ℚ) = (a : ℚ) / (d : ℚ) := by
      rw [← hvg, ← hbg, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (by exact_mod_cast hg.ne')]
    apply mul_eq_zero.mpr
    right
    apply Finset.prod_eq_zero (i := d) (Finset.mem_Icc.mpr ⟨by omega, hdb.trans hbB⟩)
    apply Finset.prod_eq_zero (i := a)
      (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ha, had⟩, hc⟩)
    apply Finset.prod_eq_zero (i := k) (Finset.mem_range.mpr hlow)
    dsimp only [t]
    rw [he, hdiv]
    ring

end EvenBetaCounts
