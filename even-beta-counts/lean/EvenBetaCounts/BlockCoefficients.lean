module

public import EvenBetaCounts.Progression
public import EvenBetaCounts.LocalCoefficients

@[expose] public section

namespace EvenBetaCounts

open Finset Polynomial

/-- The normalized progression in local coordinates, with each denominator cleared. -/
noncomputable def translatedBlock (n L d : ℕ) (v : ℤ) : Polynomial ℚ :=
  C ((classBonus L d : ℚ)^n / (n.factorial : ℚ)^L) *
    ∏ j ∈ range (L*n), (C (d : ℚ) * X + C ((d : ℚ) * (j : ℚ) + (v : ℚ)))

/-- A coefficient of order `k` chooses the variable from exactly `k` factors. -/
theorem translatedBlock_coeff_integral {n L d : ℕ} (hd : 0 < d) (v : ℤ) (k : ℕ) :
    ∃ z : ℤ, (z : ℚ) = (n.lcmUpto : ℚ)^k * (translatedBlock n L d v).coeff k := by
  classical
  let T := range (L*n)
  let f (t : Finset ℕ) : ℤ := ∏ j ∈ T \ t, ((d : ℤ)*j+v)
  let F : ℤ := (n.factorial ^ L : ℕ)
  let G : ℤ := (classBonus L d ^ n * n.lcmUpto ^ k : ℕ)
  let Z : ℤ := ∑ t ∈ T.powerset with t.card = k, G * f t
  have hF : (F : ℚ) ≠ 0 := by
    dsimp [F]
    push_cast
    positivity
  have hdvd : F ∣ Z := by
    apply dvd_sum
    intro t ht
    have ht' := (mem_filter.mp ht).2
    dsimp only [F, G, f]
    rw [← ht']
    exact factorial_pow_dvd_progression_term hd v t
  obtain ⟨z, hz⟩ := hdvd
  have hc : (translatedBlock n L d v).coeff k =
      ((classBonus L d : ℚ)^n / (n.factorial : ℚ)^L) *
        ∑ t ∈ T.powerset with t.card = k, (d : ℚ)^k * (f t : ℚ) := by
    unfold translatedBlock
    rw [coeff_C_mul, prod_add]
    congr 1
    change (lcoeff ℚ k) (∑ t ∈ T.powerset, (∏ _ ∈ t, C (d : ℚ) * X) *
      ∏ j ∈ T \ t, C ((d : ℚ) * (j : ℚ) + (v : ℚ))) = _
    rw [map_sum, sum_filter]
    apply sum_congr rfl
    intro t _
    rw [prod_const, mul_pow, ← map_pow, ← map_prod, mul_right_comm, ← map_mul,
      lcoeff_apply, coeff_C_mul, coeff_X_pow]
    have hf : (f t : ℚ) = ∏ j ∈ T \ t, ((d : ℚ) * (j : ℚ) + (v : ℚ)) := by
      simp only [f, Int.cast_prod, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    rw [← hf]
    by_cases h : t.card = k
    · simp [h]
    · simp [h, Ne.symm h]
  have hZ : (Z : ℚ) = (G : ℚ) * ∑ t ∈ T.powerset with t.card = k, (f t : ℚ) := by
    simp only [Z, Int.cast_sum, Int.cast_mul, mul_sum]
  have hq : (z : ℚ) = (Z : ℚ) / (F : ℚ) := by
    apply (eq_div_iff hF).mpr
    rw [hz, Int.cast_mul, mul_comm]
  refine ⟨(d : ℤ)^k * z, ?_⟩
  rw [hc, ← mul_sum, Int.cast_mul, Int.cast_pow, hq, hZ]
  have hGq : (G : ℚ) = (classBonus L d : ℚ)^n * (n.lcmUpto : ℚ)^k :=
    (Int.cast_natCast (R := ℚ) _).trans (by push_cast; rfl)
  have hFq : (F : ℚ) = (n.factorial : ℚ)^L :=
    (Int.cast_natCast (R := ℚ) _).trans (Nat.cast_pow _ _)
  rw [hGq, hFq, Int.cast_natCast]
  ring

end EvenBetaCounts
