module

public import BetaRecovery.Patch

@[expose] public section
noncomputable section
namespace BetaRecovery
open Filter Topology Finset Polynomial

theorem at_linear (a : ℕ) (x : ℝ) :
    aeval x (linear a) = x + ((a:ℝ) + 1/2) := by simp [linear]

theorem at_block {x : ℝ} (hx : -(1/2) < x) (q a : ℕ) :
    aeval x (block q a) ≠ 0 := by
  rw [block, map_pow, at_linear]
  exact pow_ne_zero _ (by linarith [(Nat.cast_nonneg (α := ℝ) a)])

theorem at_rest {x : ℝ} (hx : -(1/2) < x) (q a : ℕ) :
    aeval x (rest q a) ≠ 0 := by
  rw [rest, map_prod]
  exact prod_ne_zero_iff.mpr (fun b _ => at_block hx q b)

theorem at_part {x : ℝ} (hx : -(1/2) < x) (q a : ℕ) (c : ℕ → ℕ → ℚ) :
    aeval x (localPart q c a) / aeval x (block q a) =
    ∑ i ∈ range (q*B a), (weight (fixedTable q c) i a : ℝ)*pole i a x := by
  rw [localPart,map_sum,Finset.sum_div]
  refine sum_congr rfl fun i hi => ?_
  have hm : i+1 ≤ q * B a := mem_range.mp hi
  have hf : (i.factorial:ℝ) ≠ 0 := by positivity
  have hn : x + ((a:ℝ) + 1/2) ≠ 0 := by linarith [(Nat.cast_nonneg (α := ℝ) a)]
  rw [map_mul, aeval_C, map_pow, block, map_pow, at_linear]
  rw [← pow_sub_mul_pow (x + ((a:ℝ) + 1/2)) hm]
  simp only [weight, fixedTable, pole, Rat.cast_div, Rat.cast_natCast, eq_ratCast]
  rw [mul_comm _ ((_ + _) ^ (_ - _)), mul_div_mul_left _ _ (pow_ne_zero _ hn), div_mul_div_cancel₀ hf]

theorem even_odd (f : ℕ → ℝ) (d : ℕ) :
    (∑ i ∈ range (2*d), f i) = ∑ j ∈ range d, (f (2*j)+f (2*j+1)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ _ d, add_assoc]

theorem as_sum (t : Table) (x : ℝ) :
    fractions t x = ∑ a ∈ range t.width,
      ∑ i ∈ range (2*t.depth), (weight t i a:ℝ)*pole i a x := by
  rw [sum_comm, even_odd]
  rfl

theorem identify (q : ℕ) (hq : 0 < q) (c : ℕ → ℕ → ℚ) (hc : localData q c)
    {x : ℝ} (hx : -(1/2) < x) : kernel x ^ q = fractions (fixedTable q c) x := by
  have hh : (denom 1)^q = denom q := by
    unfold denom block
    rw [← prod_pow]
    refine prod_congr rfl fun a _ => ?_
    rw [← pow_mul,one_mul,Nat.mul_comm]
  rw [kernel,div_pow, ← map_pow, ← map_pow, hh, assemble q hq c hc, map_sum, Finset.sum_div,
    as_sum]
  change _ = ∑ a ∈ range 481, ∑ i ∈ range (2*(18*q)), _
  refine sum_congr rfl fun a ha => ?_
  rw [map_mul,den_eq ha, map_mul, mul_div_mul_right _ _ (at_rest hx q a),at_part hx]
  have hu : q * B a ≤ 2*(18*q) := by
    rw [← Nat.mul_assoc, show 2*18 = 36 by rfl, Nat.mul_comm 36]
    exact Nat.mul_le_mul_left _ ((upper a).trans (by decide))
  apply sum_subset (range_mono hu)
  intro i hi hlo
  have h := (hc a ha).2.1 i (by simpa [← Nat.mul_assoc] using hi)
    (le_of_not_gt (mt mem_range.mpr hlo))
  simp [weight, fixedTable, h]

theorem transfer (q : ℕ) (hq : 0 < q) (c : ℕ → ℕ → ℚ) (hc : localData q c)
    (h : ℕ) : partialSum (fun x => kernel x ^ q) h =
      partialSum (fractions (fixedTable q c)) h := by
  funext n
  refine sum_congr rfl fun m _ => congrArg (fun z : ℝ => (-1:ℝ)^m * z) ?_
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [lt_mem_nhds (show -(1/2:ℝ) < m by linarith [Nat.cast_nonneg (α := ℝ) m])]
    with x hx using identify q hq c hc hx

end BetaRecovery
