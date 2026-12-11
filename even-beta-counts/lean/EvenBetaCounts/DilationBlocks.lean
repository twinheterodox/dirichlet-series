module

public import EvenBetaCounts.DilationSeries
public import EvenBetaCounts.DilationUnits
public import Mathlib.Data.Nat.Prime.Factorial

@[expose] public section

namespace EvenBetaCounts

open PowerSeries Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime]

/-- Equality up to a factor that reduces to a nonzero scalar. -/
def UnitMultiple (p : ℕ) [Fact p.Prime] (F G : PowerSeries ℚ) : Prop :=
  ∃ V : PowerSeries ℚ, UnitReduction p V ∧ F = G * V

namespace UnitMultiple

theorem refl (F : PowerSeries ℚ) : UnitMultiple p F F :=
  ⟨1, UnitReduction.one, (mul_one F).symm⟩

theorem mul {F G A B : PowerSeries ℚ} (h : UnitMultiple p F G) (h' : UnitMultiple p A B) :
    UnitMultiple p (F*A) (G*B) := by
  obtain ⟨U, hu, rfl⟩ := h
  obtain ⟨V, hv, rfl⟩ := h'
  exact ⟨U*V, hu.mul hv, by ring⟩

theorem prod {ι : Type*} (s : Finset ι) {f g : ι → PowerSeries ℚ}
    (h : ∀ i ∈ s, UnitMultiple p (f i) (g i)) :
    UnitMultiple p (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, prod_empty]; exact refl _
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact (h _ (mem_insert_self _ _)).mul (ih fun j hj ↦ h j (mem_insert_of_mem hj))

end UnitMultiple

theorem localNorm_diff_unit {m j : ℕ} (hm : m < p) (hj : j < p) (hne : j ≠ m) :
    localNorm p ((j : ℚ) - m) = 1 := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [← neg_sub, ← Nat.cast_sub h.le]
    simpa only [localNorm, Rat.cast_neg, norm_neg] using
      localNorm_small (p := p) (Nat.sub_pos_of_lt h) (by omega)
  · rw [← Nat.cast_sub h.le]
    exact localNorm_small (Nat.sub_pos_of_lt h) (by omega)

private theorem split_dilation_product (f : ℕ → PowerSeries ℚ) (L p : ℕ) :
    ∏ j ∈ range (L*p), f j = ∏ i ∈ range L, ∏ j ∈ range p, f (i*p+j) := by
  induction L with
  | zero => simp
  | succ L ih => rw [Nat.succ_mul, prod_range_add, prod_range_succ, ih]

private theorem dilation_class_shift {d a : ℕ} (hd : 0 < d) (ha : a ≤ d)
    (hmod : p ≡ 1 [MOD d]) :
    ∃ m : ℕ, m < p ∧ (m : ℚ) + (a : ℚ)/d = (p : ℚ)*((a : ℚ)/d) := by
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨u, hu⟩ := (Nat.modEq_iff_dvd' hp).mp hmod.symm
  have hq : (p : ℚ) = (d : ℚ)*u+1 := by
    exact_mod_cast (show p = d*u+1 by omega)
  refine ⟨a*u, (Nat.mul_le_mul_right u ha).trans_lt (by omega), ?_⟩
  rw [hq, Nat.cast_mul]
  field_simp

def classSeries (r n d a j : ℕ) : PowerSeries ℚ :=
  X + C ((j : ℚ) + (a : ℚ)/d - (r*n : ℕ))

private theorem dilation_class_chunk (r i : ℕ) {d a : ℕ}
    (hd : 0 < d) (hdp : d < p) (ha : a ≤ d) (hmod : p ≡ 1 [MOD d]) :
    UnitMultiple p (∏ j ∈ range p, rescale (p : ℚ) (classSeries r p d a (i*p+j)))
      (C (p : ℚ) * classSeries r 1 d a i) := by
  obtain ⟨m, hm, he⟩ := dilation_class_shift hd ha hmod
  let f (j : ℕ) := rescale (p : ℚ) (classSeries r p d a (i*p+j))
  have hf (j : ℕ) : f j = C ((j : ℚ) - m + (p : ℚ)*((i : ℚ) + (a : ℚ)/d - r)) +
      C (p : ℚ)*X := by
    simp only [f, classSeries, map_add, rescale_X, rescale_constant]
    rw [add_comm, ← map_add]
    congr 1
    apply congrArg (C (R := ℚ))
    push_cast
    linear_combination (norm := ring) he
  have hsel : f m = C (p : ℚ) * classSeries r 1 d a i := by
    rw [hf]
    simp only [sub_self, zero_add, map_mul, classSeries, Nat.mul_one, mul_add]
    rw [add_comm]
  refine ⟨∏ j ∈ (range p).erase m, f j, UnitReduction.prod _ ?_, ?_⟩
  · intro j hj
    obtain ⟨hne, hlt⟩ := mem_erase.mp hj
    rw [hf]
    refine UnitReduction.linear (localNorm_unit_add
      (localNorm_diff_unit hm (mem_range.mp hlt) hne) (localNorm_mul_lt localNorm_self ?_))
      localNorm_self
    rw [sub_eq_add_neg]
    refine (localNorm_add _ _).trans (max_le ((localNorm_add _ _).trans
      (max_le (localNorm_nat i) ?_)) ?_)
    · rw [localNorm_div, localNorm_small hd hdp, div_one]
      exact localNorm_nat _
    · simpa only [localNorm, Rat.cast_neg, norm_neg] using localNorm_nat (p := p) r
  · rw [← hsel]
    exact (mul_prod_erase _ f (mem_range.mpr hm)).symm

theorem dilation_gridBlock (r : ℕ) {d a : ℕ} (hd : 0 < d) (hdp : d < p)
    (ha : a ≤ d) (hmod : p ≡ 1 [MOD d]) :
    UnitMultiple p (rescale (p : ℚ) (poleTaylor 0 (gridBlock r p d a)))
      (C ((p : ℚ)^(2*r+4)) * poleTaylor 0 (gridBlock r 1 d a)) := by
  have h := UnitMultiple.prod (range (2*r+4)) (fun i _ ↦
    dilation_class_chunk r i hd hdp ha hmod)
  rw [gridBlock, map_prod, map_prod, split_dilation_product, gridBlock, map_prod]
  rw [prod_mul_distrib, prod_const, card_range] at h
  simpa only [poleTaylor_linear, zero_add, Nat.mul_one, classSeries, map_pow] using h

theorem localNorm_factorial_unit :
    localNorm p ((p.factorial : ℚ) / p) = 1 := by
  have hp := (Fact.out : p.Prime).pos
  have he : (p.factorial : ℚ) / p = ((p-1).factorial : ℚ) := by
    have hh : p.factorial = p * (p-1).factorial := by
      conv_lhs => rw [← Nat.sub_add_cancel hp, Nat.factorial_succ, Nat.sub_add_cancel hp]
    rw [hh, Nat.cast_mul, mul_div_cancel_left₀ _ (by positivity)]
  rw [he]
  exact localNorm_nat_unit ((Fact.out : p.Prime).coprime_iff_not_dvd.mp
    ((Fact.out : p.Prime).coprime_factorial_of_lt (by omega)))

private theorem classNormalizer_unit {d : ℕ} (hd : 0 < d) (hdp : d < p) (L : ℕ) :
    localNorm p (classNormalizer L d) = 1 := by
  have hp : p.Prime := Fact.out
  apply localNorm_nat_unit
  rw [← ZMod.natCast_eq_zero_iff, classNormalizer, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod]
  apply mul_ne_zero
  · apply pow_ne_zero
    exact fun bad ↦ hd.ne' (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp bad) hdp)
  · apply prod_ne_zero_iff.mpr
    intro q hq
    obtain ⟨hq₁, hqd, _⟩ := Nat.mem_primeFactors.mp hq
    rw [Nat.cast_pow]
    apply pow_ne_zero
    exact fun bad ↦ hq₁.ne_zero (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp bad)
      ((Nat.le_of_dvd hd hqd).trans_lt hdp))

theorem dilation_blockFactor (L : ℕ) {d : ℕ} (hd : 0 < d) (hdp : d < p) :
    UnitMultiple p (C (blockFactor L p d) * C ((p : ℚ)^L)) (C (blockFactor L 1 d)) := by
  let a := (classNormalizer L d : ℚ)
  have hu : localNorm p a = 1 := classNormalizer_unit hd hdp L
  have hn : a ≠ 0 := by intro he; simp [he] at hu
  refine ⟨C ((a^p / ((p.factorial : ℚ) / p)^L) / a), UnitReduction.constant ?_, ?_⟩
  · rw [localNorm_div, localNorm_div, localNorm_pow, localNorm_pow,
      localNorm_factorial_unit, hu, one_pow, one_pow, div_one, div_one]
  · rw [← map_mul, ← map_mul]
    congr 1
    simp only [blockFactor, Nat.factorial_one, Nat.cast_one, one_pow, pow_one, div_one]
    change a^p / (p.factorial : ℚ)^L * (p : ℚ)^L = a * _
    rw [mul_div_cancel₀ _ hn, div_pow, div_div_eq_mul_div]
    ring

theorem dilation_scaled_block (r : ℕ) {d a : ℕ} (hd : 0 < d) (hdp : d < p)
    (ha : a ≤ d) (hmod : p ≡ 1 [MOD d]) :
    UnitMultiple p
      (rescale (p : ℚ) (poleTaylor 0 (Polynomial.C (blockFactor (2*r+4) p d) * gridBlock r p d a)))
      (poleTaylor 0 (Polynomial.C (blockFactor (2*r+4) 1 d) * gridBlock r 1 d a)) := by
  obtain ⟨V, hv, he⟩ := dilation_gridBlock r hd hdp ha hmod
  obtain ⟨U, hu, he'⟩ := dilation_blockFactor (2*r+4) hd hdp
  refine ⟨U*V, hu.mul hv, ?_⟩
  rw [map_mul, map_mul, map_mul, poleTaylor_C, poleTaylor_C, rescale_constant,
    he, ← mul_assoc, ← mul_assoc, he']
  ring

theorem dilation_scaledNumerator {B : ℕ} (hB : 0 < B) (r : ℕ) (hpB : B < p)
    (hmod : p ≡ 1 [MOD 4 * B.factorial]) :
    UnitMultiple p (rescale (p : ℚ) (poleTaylor 0 (scaledNumerator B r p)))
      (C (p : ℚ) * poleTaylor 0 (scaledNumerator B r 1)) := by
  have hmod' (d : ℕ) (hd : 0 < d) (hdB : d ≤ B) : p ≡ 1 [MOD d] :=
    hmod.of_dvd (dvd_mul_of_dvd_right (Nat.dvd_factorial hd hdB) _)
  have hextra : rescale (p : ℚ) (poleTaylor 0 (Polynomial.X + Polynomial.C (-(r*p : ℕ) : ℚ))) =
      C (p : ℚ) * poleTaylor 0 (Polynomial.X + Polynomial.C (-(r*1 : ℕ) : ℚ)) := by
    rw [poleTaylor_linear, poleTaylor_linear, zero_add, zero_add, map_add, rescale_X, rescale_constant,
      Nat.mul_one, Nat.cast_mul, mul_add, ← map_mul, mul_neg, mul_comm (p : ℚ)]
  rw [scaledNumerator_factor hB, scaledNumerator_factor hB]
  simp only [map_mul, map_prod, hextra]
  conv_rhs => rw [← mul_assoc, ← mul_assoc]
  refine UnitMultiple.mul (UnitMultiple.mul (UnitMultiple.refl _) ?_) ?_
  · simpa only [map_mul] using dilation_scaled_block r (a := 1) one_pos
      (show 1 < p by omega) le_rfl (hmod' 1 one_pos hB)
  · refine UnitMultiple.prod _ fun d hd ↦ UnitMultiple.prod _ fun a ha ↦ ?_
    have hd₀ : 0 < d := (show 0 < 2 by decide).trans_le (mem_Icc.mp hd).1
    have hdB := (mem_Icc.mp hd).2
    have had := (mem_Ico.mp (mem_filter.mp ha).1).2
    simpa only [map_mul] using dilation_scaled_block r hd₀ (hdB.trans_lt hpB) had.le
      (hmod' d hd₀ hdB)

end

end EvenBetaCounts
