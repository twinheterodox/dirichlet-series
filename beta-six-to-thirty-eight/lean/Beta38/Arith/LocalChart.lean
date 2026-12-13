module

/- Adapted from beta-4-22-irrationality, Beta22/Arith/LocalChart.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Arith.LocalLaurent
public import Beta38.Arith.LocalPadic

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Beta38.Arith.LO

open Polynomial
open scoped LaurentSeries PowerSeries RatFunc

variable {p : ℕ} [Fact p.Prime]

def SLower (p : ℕ) (a : ℚ) (B w : ℤ) (f : RatFunc ℚ) : Prop :=
  ∀ j : ℤ, PadicLower p (w - B * j) (coeffAt a j f)

theorem coeffAt_mul_eq (a : ℚ) (j : ℤ) (f g : RatFunc ℚ) :
    coeffAt a j (f * g) = ∑ ij ∈ Finset.antidiagonal (laurentAt a f).isPWO_support
      (laurentAt a g).isPWO_support j, coeffAt a ij.1 f * coeffAt a ij.2 g := by
  change (laurentAt a (f * g)).coeff j = _
  rw [map_mul, HahnSeries.coeff_mul]
  rfl

theorem SLower.mul {a : ℚ} {B w v : ℤ} {f g : RatFunc ℚ}
    (hf : SLower p a B w f) (hg : SLower p a B v g) : SLower p a B (w + v) (f * g) := by
  intro j
  rw [coeffAt_mul_eq]
  apply padicLower_sum
  intro ij hij
  have he : ij.1 + ij.2 = j := (Finset.mem_antidiagonal.mp hij).2.2
  convert (hf ij.1).mul (hg ij.2) using 1
  rw [← he]; ring

theorem SLower.mono {a : ℚ} {B w v : ℤ} {f : RatFunc ℚ} (hf : SLower p a B w f) (hv : v ≤ w) :
    SLower p a B v f :=
  fun j => (hf j).mono (by omega)

theorem coeffAt_C (a q : ℚ) (j : ℤ) : coeffAt a j (RatFunc.C q) = if j = 0 then q else 0 := by
  change (laurentAt a (RatFunc.C q)).coeff j = _
  rw [laurentAt_C, HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs <;> rfl

theorem SLower.const {a q : ℚ} {B w : ℤ} (hq : PadicLower p w q) : SLower p a B w (RatFunc.C q) := by
  intro j
  rw [coeffAt_C]
  split_ifs with hj
  · subst hj; simpa using hq
  · exact PadicLower.zero _

theorem SLower.one (a : ℚ) (B : ℤ) : SLower p a B 0 1 := by
  simpa using SLower.const (p := p) (a := a) (B := B) (PadicLower.one (p := p))

theorem SLower.pow {a : ℚ} {B w : ℤ} {f : RatFunc ℚ} (hf : SLower p a B w f) (m : ℕ) :
    SLower p a B ((m : ℤ) * w) (f ^ m) := by
  induction m with
  | zero => simpa using SLower.one (p := p) a B
  | succ m ih => simpa [pow_succ, add_mul] using ih.mul hf

theorem SLower.prod {ι : Type*} (s : Finset ι) {a : ℚ} {B : ℤ} (w : ι → ℤ) (f : ι → RatFunc ℚ)
    (hf : ∀ i ∈ s, SLower p a B (w i) (f i)) : SLower p a B (∑ i ∈ s, w i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SLower.one (p := p) a B
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (hf i (by simp)).mul (ih (fun j hj => hf j (by simp [hj])))

theorem coeffAt_linear (a t : ℚ) (j : ℤ) :
    coeffAt a j (algebraMap ℚ[X] (RatFunc ℚ) (X - C t)) =
      if j = 0 then a - t else if j = 1 then 1 else 0 := by
  rcases lt_or_ge j 0 with hj | hj
  · rw [coeffAt_polynomial_neg _ _ _ hj, ite_eq_right (by omega), ite_eq_right (by omega)]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k := ⟨j.toNat, by omega⟩
    rw [coeffAt_polynomial_nat]
    simp only [map_sub, Polynomial.taylor_X, Polynomial.taylor_C, Polynomial.coeff_sub,
      Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
    rcases Nat.lt_trichotomy k 1 with hk | hk | hk
    · have : k = 0 := by omega
      subst this; simp
    · subst hk; simp
    · simp [show k ≠ 0 by omega, show k ≠ 1 by omega, show (1 : ℕ) ≠ k by omega]

theorem SLower.linear (a t : ℚ) (B w : ℤ) (h0 : a - t = 0 ∨ w ≤ padicValRat p (a - t)) (h1 : w ≤ B) :
    SLower p a B w (algebraMap ℚ[X] (RatFunc ℚ) (X - C t)) := by
  intro j
  rw [coeffAt_linear]
  split_ifs with hj0 hj1
  · subst hj0; simpa [PadicLower] using h0
  · subst hj1; right; simp; omega
  · exact PadicLower.zero _

theorem SLower.inv_linear (a t : ℚ) (hat : t ≠ a) (B : ℤ) (hB : padicValRat p (a - t) ≤ B) :
    SLower p a B (-padicValRat p (a - t)) (algebraMap ℚ[X] (RatFunc ℚ) (X - C t))⁻¹ := by
  have hpole : (algebraMap ℚ[X] (RatFunc ℚ) (X - C t))⁻¹ = ratPole t 1 := by simp [ratPole]
  rw [hpole]
  intro j
  rcases lt_or_ge j 0 with hj | hj
  · rw [coeffAt_pole_other_neg t a 1 hat.symm _ hj]; exact PadicLower.zero _
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k := ⟨j.toNat, by omega⟩
    rw [coeffAt_pole_regular t a hat.symm 0 k]
    have hd : a - t ≠ 0 := sub_ne_zero.mpr hat.symm
    right
    simp only [zero_add, Nat.choose_self, Nat.cast_one, mul_one]
    rw [padicValRat.div (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hd), padicValRat.pow,
      padicValRat.pow, padicValRat.neg, padicValRat.one]
    push_cast
    nlinarith

theorem SLower.inv_self (a : ℚ) (B : ℤ) :
    SLower p a B (-B) (algebraMap ℚ[X] (RatFunc ℚ) (X - C a))⁻¹ := by
  have hpole : (algebraMap ℚ[X] (RatFunc ℚ) (X - C a))⁻¹ = ratPole a 1 := by simp [ratPole]
  rw [hpole]
  intro j
  rw [coeffAt_pole_self]
  split_ifs with hj
  · subst hj; right; simp
  · exact PadicLower.zero _

def OrdGe (a : ℚ) (k : ℤ) (f : RatFunc ℚ) : Prop := ∀ j < k, coeffAt a j f = 0

theorem OrdGe.mul {a : ℚ} {k l : ℤ} {f g : RatFunc ℚ} (hf : OrdGe a k f) (hg : OrdGe a l g) :
    OrdGe a (k + l) (f * g) := by
  intro j hj
  rw [coeffAt_mul_eq]
  apply Finset.sum_eq_zero
  intro ij hij
  have he : ij.1 + ij.2 = j := (Finset.mem_antidiagonal.mp hij).2.2
  rcases lt_or_ge ij.1 k with h1 | h1
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

theorem OrdGe.mono {a : ℚ} {k l : ℤ} {f : RatFunc ℚ} (hf : OrdGe a k f) (h : l ≤ k) : OrdGe a l f :=
  fun j hj => hf j (by omega)

theorem OrdGe.const (a q : ℚ) : OrdGe a 0 (RatFunc.C q) := by
  intro j hj
  rw [coeffAt_C, ite_eq_right (by omega)]

theorem OrdGe.one (a : ℚ) : OrdGe a 0 1 := by simpa using OrdGe.const a 1

theorem OrdGe.polynomial (a : ℚ) (P : ℚ[X]) : OrdGe a 0 (algebraMap ℚ[X] (RatFunc ℚ) P) :=
  fun _j hj => coeffAt_polynomial_neg _ _ _ hj

theorem OrdGe.linear_self (a : ℚ) : OrdGe a 1 (algebraMap ℚ[X] (RatFunc ℚ) (X - C a)) := by
  intro j hj
  rw [coeffAt_linear, sub_self, ite_eq_right (show j ≠ 1 by omega)]
  simp

theorem OrdGe.inv_linear (a t : ℚ) (hat : t ≠ a) :
    OrdGe a 0 (algebraMap ℚ[X] (RatFunc ℚ) (X - C t))⁻¹ := by
  have hpole : (algebraMap ℚ[X] (RatFunc ℚ) (X - C t))⁻¹ = ratPole t 1 := by simp [ratPole]
  rw [hpole]
  intro j hj
  exact coeffAt_pole_other_neg t a 1 hat.symm _ hj

theorem OrdGe.inv_self (a : ℚ) : OrdGe a (-1) (algebraMap ℚ[X] (RatFunc ℚ) (X - C a))⁻¹ := by
  have hpole : (algebraMap ℚ[X] (RatFunc ℚ) (X - C a))⁻¹ = ratPole a 1 := by simp [ratPole]
  rw [hpole]
  intro j hj
  rw [coeffAt_pole_self, ite_eq_right (by omega)]

theorem OrdGe.pow {a : ℚ} {k : ℤ} {f : RatFunc ℚ} (hf : OrdGe a k f) (m : ℕ) :
    OrdGe a ((m : ℤ) * k) (f ^ m) := by
  induction m with
  | zero => simpa using OrdGe.one a
  | succ m ih => simpa [pow_succ, add_mul] using ih.mul hf

theorem OrdGe.prod {ι : Type*} (s : Finset ι) {a : ℚ} (k : ι → ℤ) (f : ι → RatFunc ℚ)
    (hf : ∀ i ∈ s, OrdGe a (k i) (f i)) : OrdGe a (∑ i ∈ s, k i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using OrdGe.one a
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (hf i (by simp)).mul (ih (fun j hj => hf j (by simp [hj])))

end Beta38.Arith.LO
