module

public import UniformBeta.Reduction
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section
namespace UniformBeta
open PowerSeries Finset
noncomputable section

def totals (n : ℕ) (f : PowerSeries F) := ∑ j ∈ range n, coeff j f

theorem frobenius_series (f : PowerSeries F) : f ^ 67 = expand 67 (by decide) f := by
  rw [← map_frobenius_expand 67 (by decide)]
  change (map (frobenius (ZMod 67) 67)) _ = _
  rw [ZMod.frobenius_zmod,map_id]
  rfl

theorem totals_scale (n : ℕ) (f : PowerSeries F) :
    totals (n*67) (f^67) = totals n f := by
  rw [frobenius_series,totals,totals]
  let s := (range n).image (fun j ↦ 67*j)
  have hs : s ⊆ range (n*67) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [mem_range] at hj ⊢
    omega
  rw [← sum_subset hs (by
    intro i hi h
    apply coeff_expand_of_not_dvd
    rintro ⟨j,rfl⟩
    rw [mem_range] at hi
    exact h (mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩))]
  unfold s
  rw [sum_image (by intro i _ j _ h; dsimp at h; omega)]
  simp only [coeff_expand_mul]

def score (a r : ℕ) (f : PowerSeries F) :=
  totals (31*a) (f^a * (PowerSeries.mk 1 : PowerSeries F)^(2*r))

theorem score_scale (a r k : ℕ) (f : PowerSeries F) :
    score (a*67^k) (r*67^k) f = score a r f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,← mul_assoc,← mul_assoc r,← ih,score,score,
      ← mul_assoc 31, ← mul_assoc 2, pow_mul f _ 67, pow_mul (PowerSeries.mk 1) _ 67,
      ← mul_pow,totals_scale]

theorem totals_geom {n : ℕ} (hn : 0 < n) (f : PowerSeries F) :
    totals n f = coeff (n-1) (f * PowerSeries.mk 1) := by
  rw [totals, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Nat.succ_eq_add_one, Nat.sub_one_add_one hn.ne']
  simp

theorem score_as_sum {a : ℕ} (ha : 0 < a) (r : ℕ) (f : PowerSeries F) :
    score a r f = ∑ j : Fin (31*a), coeff j.val (f^a) *
      (((31*a-j.val+2*r-1).choose (2*r) : ℕ) : F) := by
  rw [score,totals_geom (by omega),mul_assoc,← pow_succ,mk_one_pow_eq_mk_choose_add,
    coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Nat.succ_eq_add_one, Nat.sub_one_add_one (by omega : 31*a ≠ 0), ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  simp only [coeff_mk,show 2*r+(31*a-1-j.val) = 31*a-j.val+2*r-1 by omega]

end
end UniformBeta
