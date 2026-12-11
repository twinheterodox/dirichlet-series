module

public import EvenBetaCounts.Basic
public import Mathlib.Analysis.PSeries

@[expose] public section

namespace EvenBetaCounts

/-- Pair successive odd arguments so that the order-one series can be
handled without assuming its unordered sum exists. -/
noncomputable def betaPacket (i k : ℕ) : ℝ :=
  1 / (4 * (k : ℝ) + 1) ^ i - 1 / (4 * (k : ℝ) + 3) ^ i

private theorem betaPacket_nonneg (i k : ℕ) : 0 ≤ betaPacket i k := by
  unfold betaPacket
  exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity) (by linarith) _))

theorem summable_betaPacket (i : ℕ) : Summable (betaPacket i) := by
  let f (k : ℕ) : ℝ := 1 / (4 * (k : ℝ) + 1) ^ i
  apply summable_of_sum_range_le (c := f 0) (betaPacket_nonneg i)
  intro n
  calc
    _ ≤ ∑ k ∈ Finset.range n, (f k - f (k+1)) := by
      apply Finset.sum_le_sum
      intro k _
      unfold betaPacket f
      apply sub_le_sub_left
      apply one_div_le_one_div_of_le (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      push_cast
      linarith
    _ = f 0 - f n := Finset.sum_range_sub' f n
    _ ≤ f 0 := sub_le_self _ (by dsimp [f]; positivity)

theorem betaPacket_tsum {i : ℕ} (hi : 1 < i) : ∑' k, betaPacket i k = beta i := by
  let a (k : ℕ) : ℝ := (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ i
  have ha : Summable a := by
    have hs := (summable_nat_add_iff (f := fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)^i) 1).mpr
      ((Real.summable_one_div_nat_pow (p := i)).mpr hi)
    apply hs.of_norm_bounded
    intro k
    simp only [a, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow]
    rw [abs_of_nonneg (by positivity : 0 ≤ 2 * (k : ℝ) + 1)]
    apply one_div_le_one_div_of_le (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    linarith
  have hfun₀ (k : ℕ) : a (2*k) = 1 / (4 * (k : ℝ) + 1) ^ i := by
    dsimp only [a]
    rw [(show Even (2*k) from even_two_mul _).neg_one_pow]
    push_cast
    ring
  have hfun₁ (k : ℕ) : a (2*k+1) = -(1 / (4 * (k : ℝ) + 3) ^ i) := by
    dsimp only [a]
    rw [(show Odd (2*k+1) from ⟨k, rfl⟩).neg_one_pow, neg_div]
    push_cast
    ring
  have hs₀ : Summable (fun k ↦ a (2*k)) := ha.comp_injective (fun _ _ h ↦ by omega)
  have hs₁ : Summable (fun k ↦ a (2*k+1)) := ha.comp_injective (fun _ _ h ↦ by omega)
  change (∑' k, betaPacket i k) = ∑' k, a k
  rw [← tsum_even_add_odd hs₀ hs₁, ← hs₀.tsum_add hs₁]
  apply tsum_congr
  intro k
  rw [hfun₀, hfun₁, betaPacket, sub_eq_add_neg]

theorem betaPacket_shift (i h : ℕ) :
    (∑' k, betaPacket i (k+h)) = (∑' k, betaPacket i k) -
      ∑ k ∈ Finset.range h, betaPacket i k := by
  have hsum := (summable_betaPacket i).sum_add_tsum_nat_add h
  linarith

/-- The rational constant from the finite initial packets at each pole. -/
def packetConstant {ι κ : Type*} (A : Finset ι) (J : Finset κ)
    (h : ι → ℕ) (e : κ → ℕ) (c : ι → κ → ℚ) : ℚ :=
  -∑ a ∈ A, ∑ j ∈ J, c a j * ∑ k ∈ Finset.range (h a),
    (1 / (4*(k:ℚ)+1)^(e j) - 1 / (4*(k:ℚ)+3)^(e j))

private theorem cast_packetConstant {ι κ : Type*} (A : Finset ι) (J : Finset κ)
    (h : ι → ℕ) (e : κ → ℕ) (c : ι → κ → ℚ) :
    (packetConstant A J h e c : ℝ) =
        -(∑ a ∈ A, ∑ j ∈ J, (c a j : ℝ) * ∑ k ∈ Finset.range (h a), betaPacket (e j) k) := by
  simp only [packetConstant, Rat.cast_neg, Rat.cast_sum, Rat.cast_mul, Rat.cast_sub,
    Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_add, Rat.cast_ofNat, Rat.cast_natCast, betaPacket]

/-- Terms whose total coefficient vanishes need not be identified with a
beta value at all; this handles the order-one terms. -/
theorem packet_expansion {ι κ : Type*} (A : Finset ι) (J : Finset κ)
    (h : ι → ℕ) (e : κ → ℕ) (c : ι → κ → ℚ)
    (hc : ∀ j ∈ J, e j ≤ 1 → ∑ a ∈ A, c a j = 0) :
    (∑' k, ∑ a ∈ A, ∑ j ∈ J, (c a j : ℝ) * betaPacket (e j) (k + h a)) =
      (packetConstant A J h e c : ℝ) + ∑ j ∈ J, ((∑ a ∈ A, c a j : ℚ) : ℝ) * beta (e j) := by
  have hp (a : ι) (j : κ) : Summable (fun k ↦ betaPacket (e j) (k+h a)) :=
    (summable_nat_add_iff (h a)).mpr (summable_betaPacket _)
  have hs (a : ι) (j : κ) : Summable (fun k ↦ (c a j : ℝ) * betaPacket (e j) (k+h a)) :=
    (hp a j).mul_left _
  have he (a : ι) : (∑' k, ∑ j ∈ J, (c a j : ℝ) * betaPacket (e j) (k+h a)) =
      ∑ j ∈ J, (c a j : ℝ) * ((∑' k, betaPacket (e j) k) -
        ∑ k ∈ Finset.range (h a), betaPacket (e j) k) := by
    rw [Summable.tsum_finsetSum (fun j _ ↦ hs a j)]
    exact Finset.sum_congr rfl (fun j _ ↦ by rw [(hp a j).tsum_mul_left, betaPacket_shift])
  rw [Summable.tsum_finsetSum (fun a _ ↦ summable_sum (fun j _ ↦ hs a j)), cast_packetConstant]
  simp only [he, mul_sub, Finset.sum_sub_distrib, Rat.cast_sum]
  rw [sub_eq_add_neg, add_comm _ (-(∑ a ∈ A, ∑ j ∈ J, ↑(c a j) * ∑ k ∈ Finset.range (h a), betaPacket (e j) k))]
  congr 1
  rw [Finset.sum_comm (s := A) (t := J)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.sum_mul]
  by_cases hj' : 1 < e j
  · rw [betaPacket_tsum hj']
  · have hzero := congrArg (fun x : ℚ ↦ (x : ℝ)) (hc j hj (by omega))
    simp only [Rat.cast_sum, Rat.cast_zero] at hzero
    simp only [hzero, zero_mul]

end EvenBetaCounts
