module

public import EvenBetaCounts.Construction
public import Mathlib.NumberTheory.Wilson

@[expose] public section

namespace EvenBetaCounts

open Finset

/-- The factorial with one factor `p` removed at each multiple of `p`. -/
def factorialDilationUnit (p m : ℕ) : ℕ :=
  m.factorial * ∏ k ∈ range m, ∏ j ∈ range (p-1), (p*k + (j+1))

theorem factorial_dilation (p m : ℕ) (hp : 0 < p) :
    (p*m).factorial = p^m * factorialDilationUnit p m := by
  induction m with
  | zero => simp [factorialDilationUnit]
  | succ m ih =>
    let F (i : ℕ) := i + 1
    have hsplit : (p*(m+1)).factorial = (p*m).factorial * ∏ j ∈ range p, F (p*m+j) := by
      rw [Nat.mul_succ, Nat.factorial_eq_prod_range_add_one, prod_range_add,
        ← Nat.factorial_eq_prod_range_add_one]
    have hlast : F (p*m+(p-1)) = p*(m+1) := by dsimp [F]; rw [Nat.mul_succ]; omega
    have hblock : (∏ j ∈ range p, F (p*m+j)) =
        (∏ j ∈ range (p-1), F (p*m+j)) * (p*(m+1)) := by
      rw [show range p = range ((p-1)+1) by congr 1; omega, prod_range_succ, hlast]
    rw [hsplit, ih, hblock]
    simp only [factorialDilationUnit, Nat.factorial_succ, prod_range_succ, pow_succ]
    have he : (∏ j ∈ range (p-1), F (p*m+j)) = ∏ j ∈ range (p-1), (p*m+(j+1)) := by
      exact prod_congr rfl fun j _ ↦ Nat.add_assoc _ _ _
    rw [he]
    ac_rfl

theorem factorial_dilationUnit_zmod (p m : ℕ) [Fact p.Prime] :
    (factorialDilationUnit p m : ZMod p) = (-1 : ZMod p)^m * (m.factorial : ZMod p) := by
  unfold factorialDilationUnit
  push_cast
  simp only [ZMod.natCast_self, zero_mul, zero_add]
  have h : (∏ j ∈ range (p-1), ((j : ZMod p) + 1)) = -1 := by
    simpa only [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod, Nat.cast_add, Nat.cast_one] using
      ZMod.wilsons_lemma p
  rw [h, prod_const, card_range, mul_comm]

theorem factorial_dilationUnit_coprime (p m : ℕ) [Fact p.Prime] (hm : m < p) :
    p.Coprime (factorialDilationUnit p m) := by
  have hp : p.Prime := Fact.out
  apply hp.coprime_iff_not_dvd.mpr
  rw [← ZMod.natCast_eq_zero_iff, factorial_dilationUnit_zmod]
  refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_
  rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
  apply prod_ne_zero_iff.mpr
  intro j hj
  exact fun h ↦ (Nat.succ_ne_zero j) (Nat.eq_zero_of_dvd_of_lt
    ((ZMod.natCast_eq_zero_iff _ _).mp h) ((Nat.succ_le_of_lt (mem_range.mp hj)).trans_lt hm))

/-- Prime factors of the normalization constant occur in the class denominators. -/
theorem not_dvd_normalizer {p B : ℕ} (hp : p.Prime) (hB : B < p) (L : ℕ) :
    ¬p ∣ normalizer B L := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_zero_iff, normalizer, Nat.cast_prod]
  apply prod_ne_zero_iff.mpr
  intro d hd
  have hd' : d < p := (mem_Icc.mp hd).2.trans_lt hB
  have hd₀ : 0 < d := (mem_Icc.mp hd).1
  rw [Nat.cast_pow]
  apply pow_ne_zero
  rw [classNormalizer, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod]
  apply mul_ne_zero
  · apply pow_ne_zero
    exact fun bad ↦ hd₀.ne' (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp bad) hd')
  · apply prod_ne_zero_iff.mpr
    intro q hq
    obtain ⟨hq₁, hqd, _⟩ := Nat.mem_primeFactors.mp hq
    rw [Nat.cast_pow]
    apply pow_ne_zero
    exact fun bad ↦ hq₁.ne_zero (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp bad)
      ((Nat.le_of_dvd hd₀ hqd).trans_lt hd'))

end EvenBetaCounts
