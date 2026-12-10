module

public import EvenBeta.Denominators
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! The coefficient proof of the denominator bound for the normalized local
solution in Section 4. The successive-integration equations are represented
by their coefficient recurrences over the rationals. -/

namespace EvenBeta

/-- A coefficient is a finite sum of terms whose integration denominators
are products of distinct positive degrees. -/
inductive BoundedCoeff (depth degree : ℕ) : ℚ → Prop
  | zero : BoundedCoeff depth degree 0
  | term (c : ℤ) (degrees : Finset ℕ)
      (hdegrees : degrees ⊆ Finset.Icc 1 degree) (hdepth : degrees.card ≤ depth) :
      BoundedCoeff depth degree
        ((c : ℚ) / ((4 : ℚ) ^ degree * ∏ j ∈ degrees, (j : ℚ)))
  | add {x y : ℚ} : BoundedCoeff depth degree x → BoundedCoeff depth degree y →
      BoundedCoeff depth degree (x + y)

namespace BoundedCoeff

theorem sum {ι : Type*} {depth degree : ℕ} (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, BoundedCoeff depth degree (f i)) :
    BoundedCoeff depth degree (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (depth := depth) (degree := degree)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private theorem prod_ne_zero {k : ℕ} {t : Finset ℕ}
    (ht : t ⊆ Finset.Icc 1 k) : (∏ j ∈ t, (j : ℚ)) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact_mod_cast (Nat.ne_of_gt (Finset.mem_Icc.mp (ht hj)).1)

/-- Multiplication by a coefficient of complementary degree introduces only
its power of four. -/
theorem mul_coefficient {depth j k : ℕ} {x : ℚ} (hjk : j ≤ k)
    (hx : BoundedCoeff depth j x) (c : ℤ) :
    BoundedCoeff depth k (((c : ℚ) / (4 : ℚ) ^ (k - j)) * x) := by
  induction hx with
  | zero => simpa using zero (depth := depth) (degree := k)
  | add _ _ hx hy =>
    rw [mul_add]
    exact hx.add hy
  | term num t ht hd =>
    have ht' : t ⊆ Finset.Icc 1 k := by
      intro i hi
      have h := Finset.mem_Icc.mp (ht hi)
      exact Finset.mem_Icc.mpr ⟨h.1, h.2.trans hjk⟩
    convert term (c * num) t ht' hd using 1
    have hpow : (4 : ℚ) ^ k = (4 : ℚ) ^ (k - j) * (4 : ℚ) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjk]
    rw [hpow]
    push_cast
    ring

/-- Integrating once inserts the new degree into the set of denominators. -/
theorem integrate_coefficient {depth j k : ℕ} {x : ℚ} (hjk : j < k)
    (hx : BoundedCoeff depth j x) (c : ℤ) :
    BoundedCoeff (depth + 1) k
      ((((c : ℚ) / (4 : ℚ) ^ (k - 1 - j)) * x) / (k : ℚ)) := by
  classical
  induction hx with
  | zero => simpa using zero (depth := depth + 1) (degree := k)
  | add _ _ hx hy =>
    rw [mul_add, add_div]
    exact hx.add hy
  | term num t ht hd =>
    have hnot : k ∉ t := fun hk ↦ (not_le_of_gt hjk) (Finset.mem_Icc.mp (ht hk)).2
    have ht' : insert k t ⊆ Finset.Icc 1 k := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      · have h := Finset.mem_Icc.mp (ht hi)
        exact Finset.mem_Icc.mpr ⟨h.1, h.2.trans hjk.le⟩
    have hd' : (insert k t).card ≤ depth + 1 := by
      rw [Finset.card_insert_of_notMem hnot]
      omega
    convert term (4 * c * num) (insert k t) ht' hd' using 1
    rw [Finset.prod_insert hnot]
    have hpow : (4 : ℚ) ^ k = 4 * (4 : ℚ) ^ (k - 1 - j) * (4 : ℚ) ^ j := by
      calc
        (4 : ℚ) ^ k = (4 : ℚ) ^ (1 + (k - 1 - j) + j) := by congr 1; omega
        _ = _ := by rw [pow_add, pow_add, pow_one]
    rw [hpow]
    push_cast
    have hk : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have htprod := prod_ne_zero ht
    have hpow' (n : ℕ) : (4 : ℚ) ^ n ≠ 0 := pow_ne_zero _ (by decide)
    field_simp [hk, htprod, hpow']

theorem scaled_integer {depth degree : ℕ} {x : ℚ} (hx : BoundedCoeff depth degree x) :
    ∃ z : ℤ, (scaledDelta depth degree : ℚ) * x = (z : ℚ) := by
  induction hx with
  | zero => exact ⟨0, by simp⟩
  | term c t ht hd => exact scaledDelta_clears_term ht hd le_rfl c
  | @add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [mul_add, ha, hb, Int.cast_add]⟩

end BoundedCoeff

def etaNumerator (k : ℕ) : ℤ := (Nat.choose (2 * k) k : ℤ)

def firstLinkNumerator (k : ℕ) : ℤ :=
  - ∑ j ∈ Finset.range (k + 1), etaNumerator j * (2 : ℤ) ^ (k - j)

def geometricNumerator (k : ℕ) : ℤ := 4 ^ k

/-- For a factor with coefficients `a(k)/4^k`, multiply by that factor
and formally integrate with zero constant of integration. -/
def integrateSeries (a : ℕ → ℤ) (f : ℕ → ℚ) (k : ℕ) : ℚ :=
  (∑ j ∈ Finset.range k, ((a (k - 1 - j) : ℚ) / (4 : ℚ) ^ (k - 1 - j)) * f j) /
    (k : ℚ)

theorem integrateSeries_bounded {depth : ℕ} {f : ℕ → ℚ}
    (a : ℕ → ℤ) (h : ∀ k, BoundedCoeff depth k (f k)) (k : ℕ) :
    BoundedCoeff (depth + 1) k (integrateSeries a f k) := by
  simp only [integrateSeries, div_eq_mul_inv, Finset.sum_mul]
  apply BoundedCoeff.sum
  intro j hj
  simpa only [div_eq_mul_inv] using
    (h j).integrate_coefficient (Finset.mem_range.mp hj) (a (k - 1 - j))

def initialCoeff (row col degree : ℕ) : ℚ :=
  if row = col ∧ degree = 0 then 1 else 0

theorem initialCoeff_bounded (depth row col degree : ℕ) :
    BoundedCoeff depth degree (initialCoeff row col degree) := by
  unfold initialCoeff
  split
  · rename_i h
    rw [h.2]
    simpa using BoundedCoeff.term (depth := depth) (degree := 0) 1 ∅ (by simp) (by simp)
  · exact BoundedCoeff.zero

/-- Taylor coefficients of the solution after the diagonal integrating factor
has been removed. The constant terms give the identity matrix. -/
def gaugedCoeff (col : ℕ) : ℕ → ℕ → ℚ
  | 0 => initialCoeff 0 col
  | row + 1 => fun k ↦ initialCoeff (row + 1) col k +
      integrateSeries (if row = 0 then firstLinkNumerator else geometricNumerator)
        (gaugedCoeff col row) k

theorem gaugedCoeff_bounded (col row k : ℕ) :
    BoundedCoeff row k (gaugedCoeff col row k) := by
  induction row generalizing k with
  | zero => exact initialCoeff_bounded 0 0 col k
  | succ row ih =>
    exact (initialCoeff_bounded (row + 1) (row + 1) col k).add
      (integrateSeries_bounded _ ih k)

/-- Restore the integrating factor to get the normalized solution coefficients. -/
def fundamentalCoeff (row col k : ℕ) : ℚ :=
  if row = 0 then gaugedCoeff col row k else
    ∑ j ∈ Finset.range (k + 1),
      ((etaNumerator (k - j) : ℚ) / (4 : ℚ) ^ (k - j)) * gaugedCoeff col row j

theorem fundamentalCoeff_scaled_integer (row col k : ℕ) :
    ∃ z : ℤ, (scaledDelta row k : ℚ) * fundamentalCoeff row col k = (z : ℚ) := by
  apply BoundedCoeff.scaled_integer
  unfold fundamentalCoeff
  split
  · exact gaugedCoeff_bounded _ _ _
  · apply BoundedCoeff.sum
    intro j hj
    exact (gaugedCoeff_bounded col row j).mul_coefficient
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) (etaNumerator (k - j))

/-- The coefficient of degree `k` in one column of the product of an integer
row of series with the normalized local solution. For the paper's polynomial
row, `c i j` is the coefficient of degree `j` in its shifted component `i`. -/
def rowProductCoeff {d : ℕ} (c : Fin (d + 1) → ℕ → ℤ) (col k : ℕ) : ℚ :=
  ∑ i : Fin (d + 1), ∑ j ∈ Finset.range (k + 1),
    (c i (k - j) : ℚ) * fundamentalCoeff i col j

theorem rowProductCoeff_scaled_integer {d : ℕ} (c : Fin (d + 1) → ℕ → ℤ)
    (col k : ℕ) :
    ∃ z : ℤ, (scaledDelta d k : ℚ) * rowProductCoeff c col k = (z : ℚ) := by
  have h (i : Fin (d + 1)) (j : ℕ) (hj : j ∈ Finset.range (k + 1)) :
      ∃ z : ℤ, (scaledDelta d k : ℚ) *
        ((c i (k - j) : ℚ) * fundamentalCoeff i col j) = (z : ℚ) := by
    obtain ⟨a, ha⟩ := fundamentalCoeff_scaled_integer i col j
    have hd : scaledDelta i j ∣ scaledDelta d k :=
      (scaledDelta_dvd_of_depth_le (Nat.le_of_lt_succ i.isLt)).trans
        (scaledDelta_dvd (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    obtain ⟨q, hq⟩ := hd
    refine ⟨(q : ℤ) * c i (k - j) * a, ?_⟩
    rw [hq]
    push_cast
    rw [← ha]
    ring
  classical
  choose z hz using h
  refine ⟨∑ i : Fin (d + 1), ∑ j ∈ (Finset.range (k + 1)).attach,
    z i j.1 j.2, ?_⟩
  push_cast
  simp only [rowProductCoeff, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_attach]
  exact Finset.sum_congr rfl fun j _ ↦ hz i j.1 j.2

end EvenBeta
