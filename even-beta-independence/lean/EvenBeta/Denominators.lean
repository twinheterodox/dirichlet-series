module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Distinct products and coefficient denominators in Section 4. -/

namespace EvenBeta

def degreeSets (depth cutoff : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 cutoff).powerset.filter (fun t ↦ t.card ≤ depth)

/-- The least common multiple of products of at most `depth` distinct positive degrees. -/
def delta (depth cutoff : ℕ) : ℕ :=
  (degreeSets depth cutoff).lcm (fun t ↦ ∏ i ∈ t, i)

def scaledDelta (depth cutoff : ℕ) : ℕ := 4 ^ cutoff * delta depth cutoff

theorem product_dvd_delta {depth cutoff : ℕ} {t : Finset ℕ}
    (ht : t ⊆ Finset.Icc 1 cutoff) (hc : t.card ≤ depth) :
    (∏ i ∈ t, i) ∣ delta depth cutoff := by
  apply Finset.dvd_lcm
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ht, hc⟩

theorem delta_dvd {depth a b : ℕ} (h : a ≤ b) : delta depth a ∣ delta depth b := by
  apply Finset.lcm_dvd
  intro t ht
  obtain ⟨hsub, hcard⟩ := Finset.mem_filter.mp ht
  apply product_dvd_delta _ hcard
  intro i hi
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (Finset.mem_powerset.mp hsub hi)
  exact Finset.mem_Icc.mpr ⟨hl, hu.trans h⟩

theorem scaledDelta_dvd {depth a b : ℕ} (h : a ≤ b) :
    scaledDelta depth a ∣ scaledDelta depth b :=
  Nat.mul_dvd_mul (pow_dvd_pow 4 h) (delta_dvd h)

theorem scaledDelta_dvd_of_depth_le {a b k : ℕ} (h : a ≤ b) :
    scaledDelta a k ∣ scaledDelta b k := by
  apply Nat.mul_dvd_mul_left
  apply Finset.lcm_dvd
  intro t ht
  obtain ⟨hsub, hcard⟩ := Finset.mem_filter.mp ht
  exact product_dvd_delta (Finset.mem_powerset.mp hsub) (hcard.trans h)

/-- One contribution from successive integration. The powers of four come
from the coefficients of the factors, and integrations use distinct degrees. -/
theorem scaledDelta_clears_term {depth cutoff weight : ℕ} {t : Finset ℕ}
    (ht : t ⊆ Finset.Icc 1 cutoff) (hc : t.card ≤ depth) (hw : weight ≤ cutoff)
    (c : ℤ) :
    ∃ z : ℤ, (scaledDelta depth cutoff : ℚ) *
      ((c : ℚ) / ((4 : ℚ) ^ weight * ∏ i ∈ t, (i : ℚ))) = (z : ℚ) := by
  have hd : 4 ^ weight * (∏ i ∈ t, i) ∣ scaledDelta depth cutoff :=
    Nat.mul_dvd_mul (pow_dvd_pow 4 hw) (product_dvd_delta ht hc)
  obtain ⟨q, hq⟩ := hd
  have hprod : (∏ i ∈ t, (i : ℚ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact_mod_cast (Nat.ne_of_gt (Finset.mem_Icc.mp (ht hi)).1)
  refine ⟨(q : ℤ) * c, ?_⟩
  rw [hq]
  push_cast
  have hpow : (4 : ℚ) ^ weight ≠ 0 := pow_ne_zero _ (by decide)
  field_simp [hpow, hprod]

end EvenBeta
