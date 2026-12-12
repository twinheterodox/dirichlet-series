module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

@[expose] public section

namespace BetaCommon

open Finset Polynomial

/-- Each complete block of length `q` contributes a multiple of `q`. -/
theorem div_le_card_dvd_progression {q d m : ℕ} (hq : 0 < q) (hd : d.Coprime q) (v : ℤ) :
    m / q ≤ ((range m).filter (fun j : ℕ ↦ (q : ℤ) ∣ (d : ℤ) * (j : ℤ) + v)).card := by
  let _ : NeZero q := NeZero.of_pos hq
  let u := ZMod.unitOfCoprime d hd
  let b := ((↑u⁻¹ : ZMod q) * (-(v : ZMod q))).val
  have hb : b < q := ZMod.val_lt _
  have he : (d : ZMod q) * (b : ZMod q) = -(v : ZMod q) := by
    dsimp only [b]
    rw [ZMod.natCast_zmod_val, ← mul_assoc, ← ZMod.coe_unitOfCoprime d hd]
    change (↑u * (↑u⁻¹ : ZMod q)) * -(v : ZMod q) = _
    rw [Units.mul_inv, one_mul]
  rw [← card_range (m/q)]
  apply card_le_card_of_injOn (fun j : ℕ ↦ b + q*j)
  · intro j hj
    have hj' : j < m/q := mem_range.mp (mem_coe.mp hj)
    apply mem_coe.mpr
    apply mem_filter.mpr
    refine ⟨mem_range.mpr ?_, ?_⟩
    · calc
        b + q*j < q*(j+1) := by rw [Nat.mul_add, mul_one]; omega
        _ ≤ q*(m/q) := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hj')
        _ ≤ m := Nat.mul_div_le _ _
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast
      simp only [ZMod.natCast_self, zero_mul, add_zero, he, neg_add_cancel]
  · intro j _ k _ hjk
    exact Nat.mul_left_cancel hq (Nat.add_left_cancel hjk)

private theorem factorization_sum_levels (p : ℕ) (hp : p.Prime) (n : ℕ) (v : ℤ)
    (d L : ℕ) (hc : d.Coprime p) (s : Finset ℕ)
    (hz : ∀ j ∈ range (L*n) \ s, (d : ℤ) * (j : ℤ) + v ≠ 0) :
    L * n.factorial.factorization p ≤
      (∏ j ∈ range (L*n) \ s, ((d : ℤ)*j+v).natAbs).factorization p + s.card * Nat.log p n := by
  let I := Icc 1 (Nat.log p n)
  let T := range (L*n) \ s
  let g (j : ℕ) := ((d : ℤ)*j+v).natAbs
  have hg (j : ℕ) (hj : j ∈ T) : g j ≠ 0 := fun h ↦ hz j hj (Int.natAbs_eq_zero.mp h)
  have H (i : ℕ) : L * (n/p^i) ≤ (T.filter (fun j ↦ p^i ∣ g j)).card + s.card := by
    have hpos : 0 < p^i := pow_pos hp.pos _
    let A := (range (L*n)).filter (fun j ↦ p^i ∣ g j)
    have h₁ : (L*n)/p^i ≤ A.card := by
      unfold A
      simp only [g, ← Int.natCast_dvd, Nat.cast_pow]
      have hh := div_le_card_dvd_progression (m := L*n) hpos (hc.pow_right i) v
      simpa only [Nat.cast_pow] using hh
    have h₂ : L * (n/p^i) ≤ (L*n)/p^i := (Nat.le_div_iff_mul_le hpos).mpr (by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
    have h₃ : A \ s = T.filter (fun j ↦ p^i ∣ g j) := by
      ext j
      simp only [A, T, mem_filter, mem_sdiff]
      tauto
    have h₄ := card_sdiff_add_card_eq_card (show s ∩ A ⊆ A from inter_subset_right)
    rw [show A \ (s ∩ A) = A \ s by ext j; simp, h₃] at h₄
    have h₅ := card_le_card (show s ∩ A ⊆ s from inter_subset_left)
    omega
  have hI : Ico 1 (Nat.log p n + 1) = I := Ico_add_one_right_eq_Icc _ _
  rw [Nat.factorization_factorial hp (Nat.lt_succ_self _), hI, mul_sum]
  calc
    _ ≤ ∑ i ∈ I, ((T.filter (fun j ↦ p^i ∣ g j)).card + s.card) := sum_le_sum (fun i _ ↦ H i)
    _ = (∑ i ∈ I, (T.filter (fun j ↦ p^i ∣ g j)).card) + s.card * Nat.log p n := by
      simp only [sum_add_distrib, sum_const, I, Nat.card_Icc, Nat.add_sub_cancel, Nat.nsmul_eq_mul]
      rw [Nat.mul_comm (Nat.log p n)]
    _ ≤ _ := by
      apply Nat.add_le_add_right
      rw [show (∏ j ∈ range (L*n) \ s, ((d : ℤ)*j+v).natAbs).factorization p =
          ∑ j ∈ T, (g j).factorization p from Nat.factorization_prod_apply hg]
      simp_rw [card_filter]
      rw [sum_comm]
      apply sum_le_sum
      intro j hj
      rw [sum_boole, Nat.cast_id]
      calc
        _ ≤ (Icc 1 ((g j).factorization p)).card := card_le_card (by
          intro i hi
          obtain ⟨hi, hid⟩ := mem_filter.mp hi
          exact mem_Icc.mpr ⟨(mem_Icc.mp hi).1, (hp.pow_dvd_iff_le_factorization (hg j hj)).mp hid⟩)
        _ = _ := by simp [Nat.card_Icc]

/-- The extra powers for the primes dividing `d`. -/
def classBonus (L d : ℕ) : ℕ := ∏ p ∈ d.primeFactors, p ^ ((L+(p-2))/(p-1))

/-- A multiplier only needs to cover the factorial at primes dividing the step. -/
theorem factorial_pow_dvd_of_multiplier {d n L B : ℕ} (hd : 0 < d) (hb : 0 < B)
    (h : ∀ p ∈ d.primeFactors, L * n.factorial.factorization p ≤ B.factorization p)
    (v : ℤ) (s : Finset ℕ) :
    ((n.factorial ^ L : ℕ) : ℤ) ∣
      ((B * Nat.lcmUpto n ^ s.card : ℕ) : ℤ) *
        ∏ j ∈ range (L*n) \ s, ((d : ℤ)*j+v) := by
  classical
  by_cases hz : ∃ j ∈ range (L*n) \ s, (d : ℤ)*j+v = 0
  · obtain ⟨j, hj, hz⟩ := hz
    rw [prod_eq_zero hj hz, mul_zero]
    exact dvd_zero _
  push Not at hz
  let P := ∏ j ∈ range (L*n) \ s, ((d : ℤ)*j+v).natAbs
  have hP : P ≠ 0 := prod_ne_zero_iff.mpr (fun j hj h ↦ hz j hj (Int.natAbs_eq_zero.mp h))
  rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_prod]
  change n.factorial ^ L ∣ B * Nat.lcmUpto n ^ s.card * P
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ (Nat.factorial_ne_zero n))
    (mul_ne_zero (mul_ne_zero hb.ne' (pow_ne_zero _ (Nat.lcmUpto_ne_zero n))) hP)).mp
  apply Finsupp.le_def.mpr
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul (mul_ne_zero hb.ne' (pow_ne_zero _ (Nat.lcmUpto_ne_zero n))) hP,
      Nat.factorization_mul hb.ne' (pow_ne_zero _ (Nat.lcmUpto_ne_zero n))]
    simp only [Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, Nat.nsmul_eq_mul,
      Nat.factorization_lcmUpto _ hp]
    by_cases hpd : p ∣ d
    · have hm : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpd,hd.ne'⟩
      have hh := h p hm
      omega
    · have hh := factorization_sum_levels p hp n v d L (hp.coprime_iff_not_dvd.mpr hpd).symm s hz
      change L * n.factorial.factorization p ≤ P.factorization p + s.card * Nat.log p n at hh
      omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

theorem classBonus_factorization {d n L p : ℕ} (hm : p ∈ d.primeFactors) :
    L * n.factorial.factorization p ≤ (classBonus L d ^ n).factorization p := by
  let C := classBonus L d
  have hp := (Nat.mem_primeFactors.mp hm).1
  rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.nsmul_eq_mul]
  have hle : (L+(p-2))/(p-1) ≤ C.factorization p := by
    unfold C classBonus
    rw [Nat.factorization_prod_apply (fun i hi ↦ pow_ne_zero _ (Nat.mem_primeFactors.mp hi).1.ne_zero)]
    exact (Nat.factorization_pow_self hp).symm.trans_le
      (single_le_sum (f := fun i ↦ (i ^ ((L+(i-2))/(i-1))).factorization p) (fun _ _ ↦ Nat.zero_le _) hm)
  have hp1 : 0 < p-1 := by have := hp.two_le; omega
  have hL' : L ≤ ((L+(p-2))/(p-1)) * (p-1) := by
    have hu := Nat.lt_div_mul_add (a := L+(p-2)) hp1
    have := hp.two_le
    omega
  have hh : L * n.factorial.factorization p ≤ n * C.factorization p := by
    apply Nat.le_of_mul_le_mul_right (c := p-1) _ hp1
    calc
      L * n.factorial.factorization p * (p-1) ≤ L * n := by
        rw [Nat.mul_assoc]
        apply Nat.mul_le_mul_left
        exact (Nat.mul_le_mul_right _ (Nat.factorization_factorial_le_div_pred hp n)).trans
          (Nat.div_mul_le_self _ _)
      _ ≤ (n * C.factorization p) * (p-1) := by
        rw [Nat.mul_comm L n, Nat.mul_assoc]
        apply Nat.mul_le_mul_left
        exact hL'.trans (Nat.mul_le_mul_right _ hle)
  exact hh

/-- Divisibility for an individual term of a translated progression block. -/
theorem factorial_pow_dvd_progression_term {d n L : ℕ} (hd : 0 < d)
    (v : ℤ) (s : Finset ℕ) :
    ((n.factorial ^ L : ℕ) : ℤ) ∣
      ((classBonus L d ^ n * Nat.lcmUpto n ^ s.card : ℕ) : ℤ) *
        ∏ j ∈ range (L*n) \ s, ((d : ℤ)*j+v) := by
  let C := classBonus L d
  have hC : 0 < C := prod_pos fun p hp ↦ pow_pos (Nat.mem_primeFactors.mp hp).1.pos _
  apply factorial_pow_dvd_of_multiplier hd (pow_pos hC _)
  exact fun p hm ↦ classBonus_factorization hm

end BetaCommon
