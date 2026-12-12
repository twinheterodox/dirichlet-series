module

public import ShiftedEvenBeta.Normalizer
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.RingDivision

@[expose] public section

namespace ShiftedEvenBeta

open Polynomial Finset

def denominators (B : ℕ) : Finset ℕ := (Icc 1 (2 * B - 1)).filter Odd

theorem mem_denominators {B d : ℕ} :
    d ∈ denominators B ↔ Odd d ∧ d ≤ 2 * B - 1 := by
  simp only [denominators, mem_filter, mem_Icc]
  exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨h.1.pos, h.2⟩, h.1⟩⟩

/-- Reduced odd numerators, including the class 1 modulo 2. -/
def classes (d : ℕ) := (range (2*d)).filter (Nat.Coprime (2*d))

theorem mem_classes {d v : ℕ} :
    v ∈ classes d ↔ v < 2*d ∧ Odd v ∧ d.Coprime v := by
  simp only [classes, mem_filter, mem_range, Nat.coprime_mul_iff_left, Nat.coprime_two_left]

theorem classes_card {d : ℕ} (hd : Odd d) : (classes d).card = d.totient :=
  Nat.totient_two_mul_of_odd hd

theorem totientSum_odd {B : ℕ} (hB : 0 < B) : Odd (oddTotientSum B) := by
  have h1 : 1 ∈ denominators B := mem_denominators.mpr ⟨odd_one, by omega⟩
  change Odd (∑ d ∈ denominators B, d.totient)
  rw [← sum_erase_add _ _ h1, Nat.totient_one]
  apply Even.add_odd _ odd_one
  apply even_sum
  intro d hd
  obtain ⟨hne, hmem⟩ := mem_erase.mp hd
  have ho := Nat.odd_iff.mp (mem_denominators.mp hmem).1
  exact Nat.totient_even (by omega)

theorem classes_reflect {d v : ℕ} (hv : v ∈ classes d) : 2*d - v ∈ classes d := by
  have hpos := (mem_classes.mp hv).2.1.pos
  simp only [classes, mem_filter, mem_range] at *
  exact ⟨by omega, (Nat.coprime_self_sub_right hv.1.le).mpr hv.2⟩

theorem prod_classes_reflect {α : Type*} [CommMonoid α] (d : ℕ) (f : ℕ → α) :
    (∏ v ∈ classes d, f (2*d-v)) = ∏ v ∈ classes d, f v := by
  refine prod_nbij' (fun v ↦ 2*d-v) (fun v ↦ 2*d-v) (fun _ ↦ classes_reflect)
    (fun _ ↦ classes_reflect) ?_ ?_ (fun _ _ ↦ rfl)
  all_goals exact fun _ hv ↦ Nat.sub_sub_self (mem_classes.mp hv).1.le

/-- Reducing an odd grid point modulo 2 and then cancelling the gcd
preserves oddness of the numerator and the denominator. -/
theorem reduce_grid {B b j l : ℕ} (hb : Odd b) (hbB : b ≤ 2*B-1)
    (hj : Odd j) (hlt : j < l * (2*b)) :
    ∃ d ∈ denominators B, ∃ v ∈ classes d, ∃ k ∈ range l,
      (j : ℚ) / b = 2 * (k : ℚ) + (v : ℚ) / d := by
  let k := j / (2*b)
  let w := j % (2*b)
  have hb0 := hb.pos
  have hw : w < 2*b := Nat.mod_lt _ (by omega)
  have hkw : 2 * (k*b) + w = j := by
    rw [mul_left_comm, mul_comm k]
    exact Nat.div_add_mod _ _
  have hwo : Odd w := by rw [Nat.odd_iff] at hj ⊢; omega
  let g := w.gcd b
  let v := w / g
  let d := b / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hb0
  have hvg : v * g = w := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hdg : d * g = b := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hd : Odd d := (Nat.odd_mul.mp (hdg.symm ▸ hb : Odd (d*g))).1
  have hv : Odd v := (Nat.odd_mul.mp (hvg.symm ▸ hwo : Odd (v*g))).1
  have hvd : v < 2*d := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le g)
    rwa [hvg, mul_assoc, hdg]
  refine ⟨d, mem_denominators.mpr ⟨hd, (Nat.div_le_self b g).trans hbB⟩, v,
    mem_classes.mpr ⟨hvd, hv, (Nat.coprime_div_gcd_div_gcd hg).symm⟩, k,
    mem_range.mpr ((Nat.div_lt_iff_lt_mul (by omega : 0 < 2*b)).mpr hlt), ?_⟩
  have he : (w : ℚ) / b = (v : ℚ) / d := by
    rw [← hvg, ← hdg, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (by exact_mod_cast hg.ne')]
  rw [← he]
  apply (div_eq_iff (by exact_mod_cast hb0.ne' : (b : ℚ) ≠ 0)).mpr
  rw [add_mul, div_mul_cancel₀ _ (by exact_mod_cast hb0.ne'), mul_assoc]
  exact_mod_cast hkw.symm

noncomputable def numerator (B n : ℕ) : Polynomial ℚ :=
  ∏ d ∈ denominators B, ∏ v ∈ classes d, ∏ j ∈ range (5 * n),
    (X + C (2 * (j : ℚ) + (v : ℚ) / d - 4 * n))

noncomputable def denominator (a n : ℕ) : Polynomial ℚ :=
  ∏ h ∈ range (n + 1), (X + C (2 * (h : ℚ))) ^ a

def normalization (B m a n : ℕ) : ℚ :=
  2 ^ (a * n) * (normalizer B : ℚ) ^ (m * n) *
    (Nat.factorial n : ℚ) ^ (a - 5 * (m * oddTotientSum B))

theorem numerator_eval_grid {B n b j : ℕ} (hb : Odd b) (hbB : b ≤ 2*B-1)
    (hj : Odd j) (hlt : j < 5*n*(2*b)) :
    (numerator B n).eval (4 * n - (j : ℚ) / b) = 0 := by
  obtain ⟨d, hd, v, hv, k, hk, he⟩ := reduce_grid hb hbB hj hlt
  simp only [numerator, eval_prod, eval_add, eval_X, eval_C]
  apply prod_eq_zero (i := d) hd
  apply prod_eq_zero (i := v) hv
  apply prod_eq_zero (i := k) hk
  rw [he]
  ring

theorem numerator_monic (B n : ℕ) : (numerator B n).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ monic_prod_of_monic _ _ fun _ _ ↦
    monic_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _

theorem numerator_natDegree (B n : ℕ) :
    (numerator B n).natDegree = oddTotientSum B * (5*n) := by
  unfold numerator
  rw [natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_prod_of_monic _ _
    (fun _ _ ↦ monic_prod_of_monic _ _ (fun _ _ ↦ monic_X_add_C _)))]
  unfold oddTotientSum
  rw [sum_mul]
  apply sum_congr rfl
  intro d hd
  rw [natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_prod_of_monic _ _ (fun _ _ ↦ monic_X_add_C _))]
  simp_rw [natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_add_C _), natDegree_X_add_C]
  simp only [sum_const, Nat.nsmul_eq_mul, card_range, mul_one,
    classes_card (mem_denominators.mp hd).1]

end ShiftedEvenBeta
