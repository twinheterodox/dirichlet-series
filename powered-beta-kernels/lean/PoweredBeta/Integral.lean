module

public import PoweredBeta.Harmonic

@[expose] public section

namespace PoweredBeta

open BetaCommon PowerSeries Finset
noncomputable section
variable {p : ℕ} [Fact p.Prime]

/-- Every coefficient is p-integral. -/
def Integral (p : ℕ) [Fact p.Prime] (A : PowerSeries ℚ) : Prop :=
  ∀ k, localNorm p (coeff k A) ≤ 1

namespace Integral
variable {A B : PowerSeries ℚ}

theorem one : Integral p 1 := UnitReduction.one.bound

theorem linear {x y : ℚ} (hx : localNorm p x ≤ 1) (hy : localNorm p y ≤ 1) :
    Integral p (C x + C y * X) := by
  intro k
  rw [map_add, coeff_C, coeff_C_mul, coeff_X]
  by_cases hk : k = 0
  · simpa [hk] using hx
  by_cases hk' : k = 1
  · simpa [hk'] using hy
  simp [hk, hk']

theorem mul (ha : Integral p A) (hb : Integral p B) : Integral p (A*B) := by
  intro k
  rw [coeff_mul]
  apply localNorm_sum_le_one
  intro i _
  rw [localNorm_mul]
  exact (mul_le_of_le_one_left (localNorm_nonneg _) (ha _)).trans (hb _)

theorem pow (ha : Integral p A) (s : ℕ) : Integral p (A^s) := by
  induction s with
  | zero => rw [pow_zero]; exact one
  | succ s ih => rw [pow_succ]; exact ih.mul ha

theorem prod {ι : Type*} (t : Finset ι) (f : ι → PowerSeries ℚ)
    (h : ∀ i ∈ t, Integral p (f i)) : Integral p (∏ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [prod_empty]; exact one
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj ↦ h j (mem_insert_of_mem hj))

/-- Division by a series with unit constant term preserves integrality. -/
theorem cancel (hb : Integral p B) (hu : localNorm p (coeff 0 B) = 1)
    (h : Integral p (A*B)) : Integral p A := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    let t := antidiagonal k
    let f (i : ℕ × ℕ) := coeff i.1 A * coeff i.2 B
    have hm : (k,0) ∈ t := mem_antidiagonal.mpr (add_zero k)
    have hs : localNorm p (∑ i ∈ t.erase (k,0), f i) ≤ 1 := by
      apply localNorm_sum_le_one
      intro i hi
      obtain ⟨hne,hi⟩ := mem_erase.mp hi
      have he := mem_antidiagonal.mp hi
      have hlt : i.1 < k := by
        by_contra! ha
        exact hne (Prod.ext (by omega) (by omega))
      rw [show f i = _ from rfl, localNorm_mul]
      exact (mul_le_of_le_one_left (localNorm_nonneg _) (ih i.1 hlt)).trans (hb _)
    have hh := h k
    rw [coeff_mul, ← add_sum_erase t f hm] at hh
    have H := (localNorm_add (p := p) (f (k,0) + ∑ i ∈ t.erase (k,0), f i)
      (-(∑ i ∈ t.erase (k,0), f i))).trans (max_le hh (by simpa [localNorm] using hs))
    rw [add_neg_cancel_right, show f (k,0) = coeff k A * coeff 0 B from rfl,
      localNorm_mul, hu, mul_one] at H
    exact H
end Integral

/-- Divisibility in the ring of series with p-integral coefficients. -/
def DivSeries (p : ℕ) [Fact p.Prime] (k : ℕ) (A : PowerSeries ℚ) : Prop :=
  ∃ U, Integral p U ∧ A = C ((p:ℚ)^k) * U

namespace DivSeries
variable {A B : PowerSeries ℚ} {k l : ℕ}

theorem zero (h : Integral p A) : DivSeries p 0 A := ⟨A,h,by simp⟩

theorem mul (ha : DivSeries p k A) (hb : DivSeries p l B) :
    DivSeries p (k+l) (A*B) := by
  obtain ⟨a,ha,rfl⟩ := ha
  obtain ⟨b,hb,rfl⟩ := hb
  exact ⟨a*b,ha.mul hb,by rw [pow_add, map_mul]; ring⟩

theorem pow (ha : DivSeries p k A) (s : ℕ) : DivSeries p (k*s) (A^s) := by
  obtain ⟨a,ha,rfl⟩ := ha
  exact ⟨a^s,ha.pow s,by rw [mul_pow, pow_mul, map_pow _ _ s]⟩

theorem prod {ι : Type*} (t : Finset ι) (f : ι → PowerSeries ℚ) (e : ι → ℕ)
    (h : ∀ i ∈ t, DivSeries p (e i) (f i)) :
    DivSeries p (∑ i ∈ t, e i) (∏ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [prod_empty, sum_empty]; exact zero Integral.one
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj ↦ h j (mem_insert_of_mem hj))

end DivSeries
end
end PoweredBeta
