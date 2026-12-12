module

public import UniformBeta.Rows
public import UniformBeta.Poles
public import UniformBeta.Scale
public import UniformBeta.Decay
public import UniformBeta.Tables

@[expose] public section
namespace UniformBeta
open PowerSeries Finset BetaCommon
open PoweredBeta (Pole derived signedSum)
open FifteenBeta (trimmed)
open FifteenBeta.IntervalSeed
noncomputable section

def contribution (i q r : ℕ) (a b : Code) : F :=
  (-1:F)^i * score q r (fraction a b) * (-1)

theorem reduce_row {q : ℕ} (hq : 0 < q) (r : ℕ) (i : Pole 96) (hi : peak i.val)
    {a b : Code} (he : numCode i.val = a ∧ denCode i.val = b)
    (ha : a.v = 40) (hb : b.v = 1) (hr : b.roots = [-2])
    (hb0 : constantCoeff (raw b) ≠ 0) :
    Red ((P:ℚ)^(22*q+2*r) * part r hq i) (contribution i.val q r a b) := by
  rw [contribution,score_as_sum hq,part,mul_sum,mul_sum,sum_mul]
  apply Red.sum
  intro j _
  let s := PoweredBeta.order (2*r+1) j
  have ht : Red ((P:ℚ)^s * signedSum i.val s) (-1) :=
    Red.ofNear (at_peak i hi (by unfold s PoweredBeta.order; omega)) Red.one.neg
  have hu : (P:ℚ)^(22*q+2*r) = ((P:ℚ)^(9*q))⁻¹ * (P:ℚ)^j.val * (P:ℚ)^s := by
    rw [mul_assoc, ← pow_add,
      show j.val+s = 9*q+(22*q+2*r) by unfold s PoweredBeta.order; omega,
      pow_add _ (9*q),← mul_assoc,inv_mul_cancel₀ (by unfold P; positivity : (P:ℚ)^(9*q) ≠ 0),
      one_mul]
  have h := ((Red.one.neg.pow i.val).mul ((reduced_poles hq i he ha hb hr hb0 j).mul
    (Red.ofNat ((31*q-j.val+2*r-1).choose (2*r))))).mul ht
  rw [hu, derived]
  convert h using 1
  unfold s PoweredBeta.order
  rw [Nat.add_sub_cancel]
  ring

def reduced (q r : ℕ) : F :=
  ∑ i ∈ peaks, contribution i.val q r (numCode i.val) (denCode i.val)

theorem reduce_seed {q : ℕ} (hq : 0 < q) (r : ℕ)
    (hd : ∀ i ∈ peaks, (numCode i.val).v = 40 ∧ (denCode i.val).v = 1 ∧
      (denCode i.val).roots = [-2] ∧ constantCoeff (raw (denCode i.val)) ≠ 0) :
    Red ((P:ℚ)^(22*q+2*r) * (-seed r hq)) (reduced q r) := by
  apply Red.ofNear (principal r hq)
  apply Red.sum
  intro i hi
  obtain ⟨ha,hb,hr,hb0⟩ := hd i hi
  exact reduce_row hq r i ((peak_mem i).mp hi) ⟨rfl,rfl⟩ ha hb hr hb0

theorem reduced_scale (q r k : ℕ) : reduced (q*67^k) (r*67^k) = reduced q r := by
  simp only [reduced,contribution,score_scale]

theorem success_of_reduced (hc : NewBound)
    (hd : ∀ i ∈ peaks, (numCode i.val).v = 40 ∧ (denCode i.val).v = 1 ∧
      (denCode i.val).roots = [-2] ∧ constantCoeff (raw (denCode i.val)) ≠ 0)
    {q r : ℕ} (hq : 0 < q) (hl : q ≤ r) (hu : 8*r ≤ 9*q) (h : reduced q r ≠ 0) :
    Successful q r := by
  intro k
  have hq' : 0 < q*67^k := by positivity
  have hs : seed (r*67^k) hq' ≠ 0 := by
    have hn := (reduce_seed hq' (r*67^k) hd).ne_zero (by rw [reduced_scale]; exact h)
    intro he
    exact hn (by rw [he,neg_zero,mul_zero])
  have hl' := Nat.mul_le_mul_right (67^k) hl
  have hu' := Nat.mul_le_mul_right (67^k) hu
  rw [mul_assoc,mul_assoc 9] at hu'
  obtain ⟨j,hj,hb⟩ := of_estimates _ hq' (estimates hc hq' hl' hu') hs
  rw [targets, mem_Icc] at hj
  refine ⟨2*j,even_two_mul _,?_,?_,hb⟩
  · rw [mul_assoc]; omega
  · rw [add_mul,mul_assoc,mul_assoc 2]; omega

end
end UniformBeta
