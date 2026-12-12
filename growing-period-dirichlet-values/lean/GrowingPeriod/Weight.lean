module

public import GrowingPeriod.Double
public import GrowingPeriod.Halves

@[expose] public section
noncomputable section
namespace GrowingPeriod.Selected
open AsymptoticBeta PeriodicDirichlet Finset
variable {P V : Primes} {X : ℝ}

theorem weight_bound (hd : Disjoint P V) (hp : Disjoint (P ∪ V) (primesOf 5)) (hx : 0 ≤ X) :
    weight (indices P V X) ≤ X * (X * (gain P * drag V) + width P V) := by
  have h := index_cost hd hx
  refine (show weight (indices P V X) ≤
    2 * ∑ n ∈ indices P V X, (n:ℝ) / boost P n / boost V n from ?_).trans (by linarith)
  rw [weight,mul_sum]
  apply sum_le_sum
  intro n hn
  have hu := unit_cost hp (index_upper hx hn).1
  rw [show (5:ℕ).totient = 4 by decide, Nat.cast_ofNat, boost_union hd,← div_div,
    mul_div_assoc,mul_div_assoc] at hu
  linarith

def total (P : Primes) (X : ℝ) :=
  weight (indices P ∅ X) + weight (indices (P.erase two) {two} X)

theorem total_bound (hp : Disjoint P (primesOf 5)) (h : two ∈ P) (hx : 0 ≤ X) :
    total P X ≤ X / 2 * (X * (gain P * 3) + 4 * width P ∅) := by
  have h1 := weight_bound (P := P) (V := ∅) (by simp) (by simpa using hp) hx
  have h2 := weight_bound (omit_two P) (by rwa [restore_two h]) hx
  have he : gain (P.erase two) * drag {two} = gain P / 2 := by
    have he : gain P = gain (P.erase two) * densityFactor two := by
      calc
        _ = gain (P.erase two ∪ {two}) := by rw [restore_two h]
        _ = _ := by rw [PeriodicDirichlet.gain,prod_union (omit_two P),prod_singleton];rfl
    rw [he,drag,prod_singleton]
    norm_num [densityFactor,two]
    ring
  rw [width_eq h,he] at h2
  rw [show drag ∅ = 1 by simp [drag],mul_one] at h1
  unfold total
  linarith

end GrowingPeriod.Selected
