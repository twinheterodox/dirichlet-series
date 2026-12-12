module

public import PoweredBeta.Harmonic
public import PoweredBeta.Reduction

@[expose] public section

namespace PoweredBeta
open Finset BetaCommon

noncomputable section
variable {p : ℕ} [Fact p.Prime] {N S E : ℕ}

/-- Pole a of the seed corresponds to pole pa at dilation p. -/
def selected (p : ℕ) [Fact p.Prime] (N : ℕ) : Pole N ↪ Pole (N*p) where
  toFun i := ⟨i.val*p, Nat.lt_succ_of_le (Nat.mul_le_mul_right p (Nat.le_of_lt_succ i.isLt))⟩
  inj' := by
    intro i j he
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (Fact.out : p.Prime).pos (congrArg Fin.val he))

/-- Terms away from selected poles have positive valuation, and the selected
terms reduce to the corresponding summands of the seed. -/
theorem selected_sum (f : Pole (N*p) → ℚ) (g : Pole N → ℚ)
    (hs : ∀ i, localNorm p (f (selected p N i) - g i) < 1)
    (hr : ∀ i : Pole (N*p), ¬ p ∣ i.val → localNorm p (f i) < 1) :
    localNorm p ((∑ i, f i) - ∑ i, g i) < 1 := by
  let s := univ.map (selected p N)
  have hrest : localNorm p (∑ i ∈ univ \ s, f i) < 1 := by
    apply localNorm_sum_lt_one
    intro i hi
    apply hr
    rintro ⟨j,hj⟩
    have hle : j ≤ N := Nat.le_of_mul_le_mul_right
      (show j*p ≤ N*p by rw [mul_comm, ← hj]; exact Nat.le_of_lt_succ i.isLt)
      (Fact.out : p.Prime).pos
    exact (mem_sdiff.mp hi).2 (mem_map.mpr ⟨⟨j,Nat.lt_succ_of_le hle⟩, mem_univ _,
      Fin.ext ((mul_comm j p).trans hj.symm)⟩)
  rw [← sum_sdiff (subset_univ s), add_sub_assoc]
  refine (localNorm_add _ _).trans_lt (max_lt hrest ?_)
  rw [show s = univ.map (selected p N) from rfl, sum_map, ← sum_sub_distrib]
  exact localNorm_sum_lt_one _ _ fun i _ ↦ hs i

/-- E is the number of extra selected denominator factors after removing
the uniform pole order. For the powered kernel it is (8626 - 35)q. -/
structure Dilates (p E : ℕ) [Fact p.Prime] {N S : ℕ}
    (c : Pole (N*p) → Fin S → ℚ) (d : Pole N → Fin S → ℚ) (u : ℚ) : Prop where
  unit : localNorm p u = 1
  bound : ∀ i j, localNorm p ((p:ℚ)^(E+j.val) * c i j) ≤ 1
  extra : ∀ i : Pole (N*p), ¬ p ∣ i.val → ∀ j : Fin S,
    localNorm p ((p:ℚ)^(E+j.val) * c i j) < 1
  seed : ∀ i j, localNorm p ((p:ℚ)^(E+j.val) * c (selected p N i) j - u * d i j) < 1

namespace Dilates

variable {c : Pole (N*p) → Fin S → ℚ} {d : Pole N → Fin S → ℚ} {u : ℚ}

theorem differentiated (h : Dilates p E c d u) (m : ℕ) :
    Dilates p E (derived m c) (derived m d) u := by
  refine ⟨h.unit, ?_, ?_, ?_⟩
  · intro i j
    rw [derived, mul_left_comm, localNorm_mul]
    exact (mul_le_of_le_one_left (localNorm_nonneg _) (localNorm_nat _)).trans (h.bound i j)
  · intro i hi j
    rw [derived, mul_left_comm, mul_comm]
    exact localNorm_mul_lt (h.extra i hi j) (localNorm_nat _)
  · intro i j
    rw [derived, derived, mul_left_comm, mul_left_comm u, ← mul_sub, mul_comm]
    exact localNorm_mul_lt (h.seed i j) (localNorm_nat _)

theorem split_exponent (p E m : ℕ) (j : Fin S) :
    (p : ℚ)^(E+S+(m-1)) = (p:ℚ)^(order m j) * (p:ℚ)^(E+j.val) := by
  rw [← pow_add]
  congr 1
  unfold order
  omega

theorem coeff_small (h : Dilates p E c d u) (m s : ℕ) :
    localNorm p ((p:ℚ)^(E+S+(m-1)) * rho m c s) < 1 := by
  unfold rho
  split
  · next hs =>
      let j : Fin S := ⟨S+m-1-s, hs.1⟩
      rw [mul_sum]
      apply localNorm_sum_lt_one
      intro i _
      rw [mul_left_comm, split_exponent p E m j, mul_assoc ((p:ℚ)^order m j),
        localNorm_mul, localNorm_pow, show localNorm p (-1) = 1 by simp [localNorm],
        one_pow, one_mul]
      apply localNorm_mul_lt _ ((h.differentiated m).bound i j)
      rw [localNorm_pow]
      exact pow_lt_one₀ (localNorm_nonneg _) localNorm_self
        (by unfold order; omega)
  · simp

private def entry {n : ℕ} (m : ℕ) (a : Pole n → Fin S → ℚ) (i : Pole n) (j : Fin S) :=
  (-1 : ℚ)^i.val * derived m a i j * signedSum i.val (order m j)

private theorem row_eq {n : ℕ} (m : ℕ) (a : Pole n → Fin S → ℚ) :
    rowConstant m 1 a = -∑ i, ∑ j, entry m a i j := by
  simp only [rowConstant, entry, signedSum, Nat.cast_one, one_pow, mul_one]

theorem row_close (h : Dilates p E c d u) (m : ℕ) (hp : 2 < p) (hN : 2*N < p)
    (hmod : p ≡ 1 [MOD 4]) :
    localNorm p ((p:ℚ)^(E+S+(m-1)) * rowConstant m 1 c - u * rowConstant m 1 d) < 1 := by
  have hd := h.differentiated m
  have hh (i : Pole (N*p)) (j : Fin S) :
      (p:ℚ)^(E+S+(m-1)) * entry m c i j = (-1 : ℚ)^i.val *
        (((p:ℚ)^(E+j.val) * derived m c i j) *
          ((p:ℚ)^order m j * signedSum i.val (order m j))) := by
    rw [split_exponent p E m j, entry]
    ring
  have hn (x : ℚ) : localNorm p (-x) = localNorm p x := by simp [localNorm]
  have hz (k : ℕ) : localNorm p ((-1:ℚ)^k) = 1 := by simp [localNorm]
  rw [row_eq, row_eq, mul_neg, mul_neg, ← neg_sub', hn, mul_sum, mul_sum]
  apply selected_sum
  · intro i
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    apply localNorm_sum_lt_one
    intro j _
    have he : 0 < order m j := by unfold order; omega
    have hi : i.val ≤ N := Nat.le_of_lt_succ i.isLt
    have ho : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    have hs : (-1:ℚ)^(selected p N i).val = (-1:ℚ)^i.val := by
      change (-1:ℚ)^(i.val*p) = _
      rw [mul_comm, pow_mul, ho.neg_one_pow]
    have ht : localNorm p (signedSum i.val (order m j)) ≤ 1 := by
      apply localNorm_sum_le_one
      intro k hk
      have hk' := mem_range.mp hk
      have hunit : localNorm p (2*(k:ℚ)+1) = 1 := by
        exact_mod_cast localNorm_small (p := p) (n := 2*k+1) (by omega) (by omega)
      rw [localNorm_div, hz, localNorm_pow, hunit, one_pow, div_one]
    rw [hh, hs, entry, mul_assoc ((-1:ℚ)^i.val), mul_left_comm u, ← mul_sub,
      localNorm_mul, hz, one_mul]
    let x := (p:ℚ)^(E+j.val) * derived m c (selected p N i) j
    let y := u * derived m d i j
    let a := (p:ℚ)^order m j * signedSum (p*i.val) (order m j)
    let b := signedSum i.val (order m j)
    rw [show (selected p N i).val = p*i.val from mul_comm i.val p, ← mul_assoc u]
    change localNorm p (x*a-y*b) < 1
    rw [show x*a-y*b = (a-b)*x + (x-y)*b by ring]
    exact (localNorm_add _ _).trans_lt (max_lt
      (localNorm_mul_lt (harmonic_congruence hp (by omega) he hmod) (hd.bound _ _))
      (localNorm_mul_lt (hd.seed _ _) ht))
  · intro i hi
    rw [mul_sum]
    apply localNorm_sum_lt_one
    intro j _
    rw [hh, localNorm_mul, hz, one_mul]
    exact localNorm_mul_lt (hd.extra i hi j) (harmonic_bound hN (Nat.le_of_lt_succ i.isLt))

end Dilates
end
end PoweredBeta
