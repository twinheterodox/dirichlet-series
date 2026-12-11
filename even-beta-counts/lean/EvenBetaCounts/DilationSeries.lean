module

public import EvenBetaCounts.CoefficientIntegrality

@[expose] public section

namespace EvenBetaCounts

open PowerSeries Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime]

def localNorm (p : ℕ) [Fact p.Prime] (a : ℚ) : ℝ := ‖(a : ℚ_[p])‖

@[simp] theorem localNorm_zero : localNorm p 0 = 0 := by simp [localNorm]
@[simp] theorem localNorm_one : localNorm p 1 = 1 := by simp [localNorm]
theorem localNorm_nonneg (a : ℚ) : 0 ≤ localNorm p a := norm_nonneg _
theorem localNorm_mul (a b : ℚ) : localNorm p (a*b) = localNorm p a * localNorm p b := by
  simp [localNorm]
theorem localNorm_div (a b : ℚ) : localNorm p (a/b) = localNorm p a / localNorm p b := by
  simp [localNorm]
theorem localNorm_pow (a : ℚ) (n : ℕ) : localNorm p (a^n) = localNorm p a ^ n := by
  simp [localNorm]
theorem localNorm_add (a b : ℚ) :
    localNorm p (a+b) ≤ max (localNorm p a) (localNorm p b) := by
  unfold localNorm
  rw [Rat.cast_add]
  exact Padic.nonarchimedean _ _

theorem localNorm_sum_lt_one {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, localNorm p (f i) < 1) : localNorm p (∑ i ∈ s, f i) < 1 := by
  unfold localNorm
  rw [Rat.cast_sum]
  exact padic_norm_sum_lt_one s _ h

theorem localNorm_int (z : ℤ) : localNorm p z ≤ 1 := by
  simpa only [localNorm, Rat.cast_intCast] using Padic.norm_int_le_one (p := p) z

theorem localNorm_nat (n : ℕ) : localNorm p n ≤ 1 := by
  simpa using localNorm_int (p := p) (n : ℤ)

theorem localNorm_nat_unit {n : ℕ} (hn : ¬ p ∣ n) : localNorm p n = 1 := by
  rw [localNorm, Rat.cast_natCast, Padic.norm_natCast_eq_one_iff]
  exact (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hn

theorem localNorm_small {n : ℕ} (hn : 0 < n) (hlt : n < p) : localNorm p n = 1 :=
  localNorm_nat_unit fun h ↦ hn.ne' (Nat.eq_zero_of_dvd_of_lt h hlt)

theorem localNorm_self : localNorm p p < 1 := by
  rw [localNorm, Rat.cast_natCast]
  exact Padic.norm_p_lt_one

theorem localNorm_mul_lt {a b : ℚ} (ha : localNorm p a < 1) (hb : localNorm p b ≤ 1) :
    localNorm p (a*b) < 1 := by
  rw [localNorm_mul]
  exact (mul_le_of_le_one_right (localNorm_nonneg _) hb).trans_lt ha

theorem localNorm_unit_add {a b : ℚ} (ha : localNorm p a = 1) (hb : localNorm p b < 1) :
    localNorm p (a+b) = 1 := by
  refine le_antisymm ((localNorm_add _ _).trans (max_le ha.le hb.le)) ?_
  by_contra! h
  have hh := (localNorm_add (p := p) (a+b) (-b)).trans_lt
    (max_lt h (show localNorm p (-b) < 1 by simpa [localNorm] using hb))
  rw [add_neg_cancel_right, ha] at hh
  exact lt_irrefl _ hh

theorem rescale_constant (a b : ℚ) : rescale a (C b) = C b := by
  ext n
  by_cases h : n = 0 <;> simp [coeff_rescale, coeff_C, h]

/-- A rational series whose reduction is a nonzero constant. -/
structure UnitReduction (p : ℕ) [Fact p.Prime] (U : PowerSeries ℚ) : Prop where
  unit : localNorm p (coeff 0 U) = 1
  small : ∀ n, 0 < n → localNorm p (coeff n U) < 1

namespace UnitReduction

variable {U V : PowerSeries ℚ}

theorem bound (h : UnitReduction p U) (n : ℕ) : localNorm p (coeff n U) ≤ 1 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact h.unit.le
  · exact (h.small n hn).le

theorem constant {a : ℚ} (h : localNorm p a = 1) : UnitReduction p (C a) := by
  constructor
  · simpa [coeff_C] using h
  · intro n hn
    simp [coeff_C, hn.ne']

theorem one : UnitReduction p 1 := by simpa using constant (localNorm_one (p := p))

theorem linear {a b : ℚ} (ha : localNorm p a = 1) (hb : localNorm p b < 1) :
    UnitReduction p (C a + C b * X) := by
  constructor
  · simpa [coeff_C_mul, coeff_C, coeff_X] using ha
  · intro n hn
    by_cases h : n = 1
    · simpa [h, coeff_C_mul, coeff_C, coeff_X] using hb
    · simp [coeff_C_mul, coeff_C, coeff_X, h, hn.ne']

theorem mul (h : UnitReduction p U) (h' : UnitReduction p V) : UnitReduction p (U*V) := by
  constructor
  · rw [coeff_mul]
    simp only [Nat.antidiagonal_zero, sum_singleton, localNorm_mul, h.unit, h'.unit, one_mul]
  · intro n hn
    rw [coeff_mul]
    apply localNorm_sum_lt_one
    intro k hk
    have he := mem_antidiagonal.mp hk
    by_cases hk' : 0 < k.1
    · exact localNorm_mul_lt (h.small _ hk') (h'.bound _)
    · rw [mul_comm]
      exact localNorm_mul_lt (h'.small _ (by omega)) (h.bound _)

theorem pow (h : UnitReduction p U) (n : ℕ) : UnitReduction p (U^n) := by
  induction n with
  | zero => simpa using (one (p := p))
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem prod {ι : Type*} (s : Finset ι) {f : ι → PowerSeries ℚ}
    (h : ∀ i ∈ s, UnitReduction p (f i)) : UnitReduction p (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact one
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact (h _ (mem_insert_self _ _)).mul (ih fun j hj ↦ h j (mem_insert_of_mem hj))

end UnitReduction

theorem UnitReduction.tail {U : PowerSeries ℚ} (h : UnitReduction p U)
    (A : PowerSeries ℚ) (n : ℕ) (hA : ∀ k, k < n → localNorm p (coeff k A) ≤ 1) :
    localNorm p (coeff n (A * U) - coeff n A * coeff 0 U) < 1 := by
  let s := antidiagonal n
  have hm : (n,0) ∈ s := mem_antidiagonal.mpr (Nat.add_zero n)
  rw [coeff_mul, ← sum_erase_eq_sub (f := fun k : ℕ × ℕ ↦ coeff k.1 A * coeff k.2 U) hm]
  apply localNorm_sum_lt_one
  intro k hk
  obtain ⟨hne, he⟩ := mem_erase.mp hk
  have hs := mem_antidiagonal.mp he
  have hn : k.2 ≠ 0 := by
    intro hz
    exact hne (Prod.ext (by simp [hz] at hs; exact hs) hz)
  rw [mul_comm]
  exact localNorm_mul_lt (h.small _ (by omega)) (hA _ (by omega))

theorem UnitReduction.quotient {U V A B : PowerSeries ℚ}
    (hU : UnitReduction p U) (hV : UnitReduction p V) (he : A * U = B * V)
    {S : ℕ} (hB : ∀ k, k < S → localNorm p (coeff k B) ≤ 1) :
    ∀ n, n < S →
      localNorm p (coeff n A) ≤ 1 ∧
      localNorm p (coeff n A - (coeff 0 V / coeff 0 U) * coeff n B) < 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have ha := hU.tail A n (fun k hk ↦ (ih k hk (hk.trans hn)).1)
    have hb := hV.tail B n (fun k hk ↦ hB k (hk.trans hn))
    have hut : coeff 0 U ≠ 0 := by
      intro hz
      have hh := hU.unit
      simp [hz] at hh
    rw [he] at ha
    have hd := (localNorm_add (p := p) _ _).trans_lt (max_lt hb
      (show localNorm p (-(coeff n (B*V) - coeff n A * coeff 0 U)) < 1 by
        simpa only [localNorm, Rat.cast_neg, norm_neg] using ha))
    have hdiff : localNorm p (coeff n A - (coeff 0 V / coeff 0 U) * coeff n B) < 1 := by
      rw [show coeff n A - coeff 0 V / coeff 0 U * coeff n B =
        (coeff n (B*V) - coeff n B * coeff 0 V +
          -(coeff n (B*V) - coeff n A * coeff 0 U)) / coeff 0 U by field_simp; ring,
        localNorm_div, hU.unit, div_one]
      exact hd
    refine ⟨?_, hdiff⟩
    have hmain : localNorm p (coeff 0 V / coeff 0 U * coeff n B) ≤ 1 := by
      rw [localNorm_mul, localNorm_div, hU.unit, hV.unit, div_one, one_mul]
      exact hB n hn
    simpa only [sub_add_cancel] using
      ((localNorm_add _ _).trans (max_le hdiff.le hmain))

end

end EvenBetaCounts
