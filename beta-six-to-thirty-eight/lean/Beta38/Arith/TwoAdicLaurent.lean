module

/- Adapted from beta-4-22-irrationality, Beta22/Arith/TwoAdicLaurent.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Defs
public import BetaIrrational.Arith.PSVal

@[expose] public section

noncomputable section

namespace Beta38.Arith.TwoAdic

open Polynomial BetaIrr.Arith
open scoped LaurentSeries PowerSeries RatFunc

def LSge (p : ℕ) (a : ℚ) (s w : ℤ) (f : RatFunc ℚ) : Prop :=
  ∀ j : ℤ, vge p (w - s * j) (coeffAt a j f)

variable {p : ℕ} [Fact p.Prime]

theorem coeffAt_apply (a : ℚ) (j : ℤ) (f : RatFunc ℚ) : coeffAt a j f = (laurentAt a f).coeff j := rfl

theorem LSge.mono {a : ℚ} {s w w' : ℤ} {f : RatFunc ℚ} (h : LSge p a s w f) (hw : w' ≤ w) :
    LSge p a s w' f := fun j => vge_mono (h j) (by omega)

theorem LSge.mul {a : ℚ} {s w v : ℤ} {f g : RatFunc ℚ} (hf : LSge p a s w f) (hg : LSge p a s v g) :
    LSge p a s (w + v) (f * g) := by
  intro j
  rw [coeffAt_apply, map_mul, HahnSeries.coeff_mul]
  apply vge_sum
  intro ij hij
  have he : ij.1 + ij.2 = j := (Finset.mem_antidiagonal.mp hij).2.2
  have h := vge_mul (hf ij.1) (hg ij.2)
  rw [coeffAt_apply, coeffAt_apply] at h
  refine vge_mono h (le_of_eq ?_)
  rw [← he]; ring

theorem LSge.const {a q : ℚ} {s w : ℤ} (hq : vge p w q) : LSge p a s w (RatFunc.C q) := by
  intro j
  rw [coeffAt_apply, laurentAt_C, HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs with hj
  · subst hj; simpa using hq
  · exact vge_zero _

theorem LSge.one (a : ℚ) (s : ℤ) : LSge p a s 0 1 := by
  simpa using LSge.const (p := p) (a := a) (s := s) (vge_one (p := p))

theorem LSge.prod {ι : Type*} (S : Finset ι) (a : ℚ) (s : ℤ) (w : ι → ℤ) (f : ι → RatFunc ℚ)
    (hf : ∀ i ∈ S, LSge p a s (w i) (f i)) : LSge p a s (∑ i ∈ S, w i) (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using LSge.one (p := p) a s
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (hf i (by simp)).mul (ih fun k hk => hf k (by simp [hk]))

theorem LSge.pow {a : ℚ} {s w : ℤ} {f : RatFunc ℚ} (hf : LSge p a s w f) (m : ℕ) :
    LSge p a s (m * w) (f ^ m) := by
  induction m with
  | zero => simpa using LSge.one (p := p) a s
  | succ m ih =>
    rw [pow_succ]
    have := ih.mul hf
    convert this using 1
    push_cast; ring

theorem laurentAt_polynomial (a : ℚ) (P : ℚ[X]) :
    laurentAt a (algebraMap ℚ[X] (RatFunc ℚ) P) = (((P.taylor a : ℚ[X]) : ℚ⟦X⟧) : ℚ⸨X⸩) := by
  change algebraMap (RatFunc ℚ) ℚ⸨X⸩ (ratShift a (algebraMap ℚ[X] (RatFunc ℚ) P)) = _
  rw [ratShift_polynomial]
  rw [← IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) ℚ⸨X⸩]
  rfl

theorem taylor_X_sub_C (a t : ℚ) : (X - C t : ℚ[X]).taylor a = X + C (a - t) := by
  rw [map_sub, taylor_X, taylor_C, C_sub]; ring

theorem laurentAt_lin (a t : ℚ) :
    laurentAt a (algebraMap ℚ[X] (RatFunc ℚ) (X - C t)) =
      ((PowerSeries.C (a - t) + PowerSeries.X : ℚ⟦X⟧) : ℚ⸨X⸩) := by
  rw [laurentAt_polynomial, taylor_X_sub_C]
  congr 1
  rw [Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C, add_comm]

theorem LSge.lin {a t : ℚ} {s w : ℤ} (hu : vge p w (a - t)) (hws : w ≤ s) :
    LSge p a s w (algebraMap ℚ[X] (RatFunc ℚ) (X - C t)) := by
  intro j
  rw [coeffAt_apply, laurentAt_lin, PowerSeries.coeff_coe]
  split_ifs with hj
  · exact vge_zero _
  · rcases Int.eq_ofNat_of_zero_le (not_lt.mp hj) with ⟨k, rfl⟩
    rw [Int.natAbs_natCast, map_add, PowerSeries.coeff_C, PowerSeries.coeff_X]
    rcases k with _ | _ | k
    · simpa using hu
    · simp only [one_ne_zero, ↓reduceIte, zero_add]
      refine vge_mono (vge_one (p := p)) ?_
      push_cast; omega
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_eq_right, add_zero]
      exact vge_zero _

theorem powerSeries_inv_coe (f : ℚ⟦X⟧) (hf : PowerSeries.constantCoeff f ≠ 0) :
    ((f⁻¹ : ℚ⟦X⟧) : ℚ⸨X⸩) = (f : ℚ⸨X⸩)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← PowerSeries.coe_mul, PowerSeries.inv_mul_cancel f hf, PowerSeries.coe_one]

theorem LSge.inv_ne {a t : ℚ} {s : ℤ} (hat : a ≠ t) (hs : padicValRat p (a - t) ≤ s) :
    LSge p a s (-padicValRat p (a - t)) (algebraMap ℚ[X] (RatFunc ℚ) (X - C t))⁻¹ := by
  have hd : a - t ≠ 0 := sub_ne_zero.mpr hat
  intro j
  rw [coeffAt_apply, map_inv₀, laurentAt_lin, ← powerSeries_inv_coe _ (by simp [hd]),
    PowerSeries.coeff_coe]
  split_ifs with hj
  · exact vge_zero _
  · rcases Int.eq_ofNat_of_zero_le (not_lt.mp hj) with ⟨k, rfl⟩
    rw [Int.natAbs_natCast, inv_C_add_X_eq hd, PowerSeries.coeff_mk]
    have h1 := vge_mul (vge_neg_one_pow (p := p) k) (vge_pow (vge_inv_self (p := p) (a - t)) (k + 1))
    refine vge_mono h1 ?_
    have hk : (0 : ℤ) ≤ k := Nat.cast_nonneg k
    push_cast
    nlinarith

theorem LSge.inv_self (a : ℚ) (s : ℤ) :
    LSge p a s (-s) (algebraMap ℚ[X] (RatFunc ℚ) (X - C a))⁻¹ := by
  intro j
  rw [coeffAt_apply, map_inv₀, laurentAt_lin, sub_self, map_zero, zero_add, PowerSeries.coe_X,
    HahnSeries.inv_single, inv_one, HahnSeries.coeff_single]
  split_ifs with hj
  · subst hj
    refine vge_mono (vge_one (p := p)) ?_
    omega
  · exact vge_zero _

end Beta38.Arith.TwoAdic
