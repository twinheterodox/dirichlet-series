module

public import PoweredBeta.Progression

@[expose] public section

namespace PoweredBeta

open Finset PowerSeries BetaCommon
noncomputable section
variable {p : ℕ} [Fact p.Prime]

/-- Removing k factors of p leaves a p-integral series with a unit constant. -/
def Regular (p : ℕ) [Fact p.Prime] (k : ℕ) (A : PowerSeries ℚ) : Prop :=
  ∃ U, Integral p U ∧ localNorm p (coeff 0 U) = 1 ∧ A = C ((p:ℚ)^k) * U

namespace Regular
variable {A B : PowerSeries ℚ} {k l : ℕ}

theorem one : Regular p 0 1 := ⟨1, Integral.one, by simp, by simp⟩

theorem mul (ha : Regular p k A) (hb : Regular p l B) :
    Regular p (k+l) (A*B) := by
  obtain ⟨a,ha,ha',rfl⟩ := ha
  obtain ⟨b,hb,hb',rfl⟩ := hb
  refine ⟨a*b, ha.mul hb, ?_, by rw [pow_add, map_mul]; ring⟩
  rw [coeff_zero_eq_constantCoeff_apply, map_mul, ← coeff_zero_eq_constantCoeff_apply,
    ← coeff_zero_eq_constantCoeff_apply, localNorm_mul, ha', hb', one_mul]

theorem pow (ha : Regular p k A) (s : ℕ) : Regular p (k*s) (A^s) := by
  induction s with
  | zero => rw [pow_zero, mul_zero]; exact one
  | succ s ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul ha

theorem prod {ι : Type*} (t : Finset ι) (f : ι → PowerSeries ℚ) (e : ι → ℕ)
    (h : ∀ i ∈ t, Regular p (e i) (f i)) :
    Regular p (∑ i ∈ t, e i) (∏ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [prod_empty, sum_empty]; exact one
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj ↦ h j (mem_insert_of_mem hj))

theorem difference (hp : 2 < p) {i j : ℕ} (hi : i < p*p) (hj : j < p*p) (hne : j ≠ i) :
    Regular p (if i % p = j % p then 1 else 0) (lin p (2*((j:ℤ)-i))) := by
  have hu : localNorm p (2:ℚ) = 1 := localNorm_two hp
  split
  · next h =>
    obtain ⟨k,hk⟩ := Nat.modEq_iff_dvd.mp (show i ≡ j [MOD p] from h)
    have h0 : 0 < k.natAbs := by
      by_contra! he
      have hk' : k = 0 := by omega
      rw [hk',mul_zero] at hk
      omega
    have hlt : k.natAbs < p := by
      apply (Nat.mul_lt_mul_left (Fact.out : p.Prime).pos).mp
      rw [← Int.natAbs_natCast p, ← Int.natAbs_mul, ← hk, Int.natAbs_natCast]
      omega
    have hu' : localNorm p (k:ℚ) = 1 := by
      have hx := localNorm_small h0 hlt
      rcases le_or_gt 0 k with h|h
      · rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg h] at hx
        exact hx
      · rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_neg h] at hx
        simpa [localNorm] using hx
    have ht : localNorm p (2*(k:ℚ)) = 1 := by rw [localNorm_mul, hu, hu', one_mul]
    refine ⟨C (2*(k:ℚ)) + C (1:ℚ) * X, Integral.linear ht.le (by simp), ?_, ?_⟩
    · simpa [coeff_zero_eq_constantCoeff_apply] using ht
    · rw [lin, hk]
      simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, pow_one, map_mul, map_one]
      ring
  · next h =>
    have hn : ¬ (p:ℤ) ∣ (j:ℤ) - i := mt Nat.modEq_iff_dvd.mpr h
    have ht : localNorm p (((j:ℤ)-i:ℤ):ℚ) = 1 := by
      rw [localNorm, Rat.cast_intCast, Padic.norm_intCast_eq_one_iff,
        Int.isCoprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast]
      exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
        (fun hd ↦ hn (by simpa using Int.natCast_dvd_natCast.mpr hd))).symm
    refine ⟨_, lin_integral _, ?_, by rw [pow_zero,map_one,one_mul]⟩
    simp only [lin, coeff_zero_eq_constantCoeff_apply, map_add, constantCoeff_C, map_mul,
      constantCoeff_X, mul_zero, add_zero, Int.cast_mul, Int.cast_ofNat, localNorm_mul, hu, ht,
      one_mul]
end Regular

omit [Fact p.Prime] in
theorem local_pole {n : ℕ} (p i : ℕ) (j : Pole n) :
    localMap p i (Polynomial.X - Polynomial.C (polePoint j)) =
      lin p (2*((j.val:ℤ)-i)) := by
  rw [localMap, RingHom.comp_apply, atPoint_linear, map_add, rescale_X, rescale_constant,
    lin, add_comm]
  congr 2
  unfold polePoint
  push_cast
  ring

theorem count_nonselected {N : ℕ} (i : Pole (N*p)) (hi : ¬ p ∣ i.val) :
    (∑ j ∈ (univ : Finset (Pole (N*p))).erase i,
      if i.val % p = j.val % p then 1 else 0) ≤ N-1 := by
  have hp := (Fact.out : p.Prime).pos
  have hlt (k : Pole (N*p)) (h : i.val % p = k.val % p) : k.val / p < N := by
    rw [Nat.div_lt_iff_lt_mul hp]
    have hle := Nat.le_of_lt_succ k.isLt
    refine lt_of_le_of_ne hle fun he ↦ hi ?_
    rw [Nat.dvd_iff_mod_eq_zero, h, he, Nat.mul_mod_left]
  have inj (x y : Pole (N*p)) (h : x.val % p = y.val % p) (he : x.val/p = y.val/p) : x = y := by
    apply Fin.ext
    exact (Nat.mod_add_div x.val p).symm.trans (by rw [h, he, Nat.mod_add_div])
  rw [sum_boole, Nat.cast_id]
  rw [show N - 1 = ((range N).erase (i.val / p)).card by rw [card_erase_of_mem (mem_range.mpr (hlt i rfl)), card_range]]
  apply card_le_card_of_injOn (fun k ↦ k.val / p)
  · intro k hk
    obtain ⟨hki,hk⟩ := mem_filter.mp hk
    exact mem_erase.mpr ⟨fun he ↦ (mem_erase.mp hki).1 (inj k i hk.symm he), mem_range.mpr (hlt k hk)⟩
  · intro x hx y hy he
    exact inj x y ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2) he

theorem denominator_regular {N : ℕ} (hp : 2 < p) (hN : N < p) (i : Pole (N*p))
    (hi : ¬ p ∣ i.val) (S : ℕ) :
    ∃ k ≤ (N-1)*S, Regular p k (localMap p i.val (otherPoleFactors polePoint S i)) := by
  have hlt (x : Pole (N*p)) := lt_of_le_of_lt (Nat.le_of_lt_succ x.isLt)
    (Nat.mul_lt_mul_of_pos_right hN (Fact.out : p.Prime).pos)
  let e (j : Pole (N*p)) := if i.val%p = j.val%p then 1 else 0
  refine ⟨(∑ j ∈ univ.erase i, e j)*S, Nat.mul_le_mul_right S (count_nonselected i hi), ?_⟩
  rw [otherPoleFactors, map_prod, sum_mul]
  apply Regular.prod
  intro j hj
  rw [poleFactor, map_pow, local_pole]
  exact (Regular.difference hp (hlt i) (hlt j)
    (fun he ↦ (mem_erase.mp hj).1 (Fin.ext he))).pow S


end
end PoweredBeta
