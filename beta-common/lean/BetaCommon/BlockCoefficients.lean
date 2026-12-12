module

public import BetaCommon.Progression
public import BetaCommon.LocalCoefficients

@[expose] public section

namespace BetaCommon

open Finset Polynomial

/-- The normalized progression in local coordinates, with each denominator cleared. -/
noncomputable def blockWithMultiplier (n L d u B : ℕ) (v : ℤ) : Polynomial ℚ :=
  C ((B : ℚ) / (n.factorial : ℚ)^L) *
    ∏ j ∈ range (L*n), (C (u : ℚ) * X + C ((d : ℚ) * (j : ℚ) + (v : ℚ)))

/-- A coefficient of order `k` chooses the variable from exactly `k` factors. -/
theorem blockWithMultiplier_coeff_integral {n L d B : ℕ} (hd : 0 < d) (hb : 0 < B)
    (hB : ∀ p ∈ d.primeFactors, L * n.factorial.factorization p ≤ B.factorization p)
    (u : ℕ) (v : ℤ) (k : ℕ) :
    ∃ z : ℤ, (z : ℚ) = (n.lcmUpto : ℚ)^k * (blockWithMultiplier n L d u B v).coeff k := by
  classical
  let T := range (L*n)
  let f (t : Finset ℕ) : ℤ := ∏ j ∈ T \ t, ((d : ℤ)*j+v)
  let F : ℤ := (n.factorial ^ L : ℕ)
  let G : ℤ := (B * n.lcmUpto ^ k : ℕ)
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
    exact factorial_pow_dvd_of_multiplier hd hb hB v t
  obtain ⟨z, hz⟩ := hdvd
  have hc : (blockWithMultiplier n L d u B v).coeff k =
      ((B : ℚ) / (n.factorial : ℚ)^L) *
        ∑ t ∈ T.powerset with t.card = k, (u : ℚ)^k * (f t : ℚ) := by
    unfold blockWithMultiplier
    rw [coeff_C_mul, prod_add]
    congr 1
    change (lcoeff ℚ k) (∑ t ∈ T.powerset, (∏ _ ∈ t, C (u : ℚ) * X) *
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
  refine ⟨(u : ℤ)^k * z, ?_⟩
  rw [hc, ← mul_sum, Int.cast_mul, Int.cast_pow, hq, hZ]
  have hGq : (G : ℚ) = (B : ℚ) * (n.lcmUpto : ℚ)^k :=
    (Int.cast_natCast (R := ℚ) _).trans (by push_cast; rfl)
  have hFq : (F : ℚ) = (n.factorial : ℚ)^L :=
    (Int.cast_natCast (R := ℚ) _).trans (Nat.cast_pow _ _)
  rw [hGq, hFq, Int.cast_natCast]
  ring

/-- The normalized progression in local coordinates, with each denominator cleared. -/
noncomputable def translatedBlock (n L d u : ℕ) (v : ℤ) : Polynomial ℚ :=
  C ((classBonus L d : ℚ)^n / (n.factorial : ℚ)^L) *
    ∏ j ∈ range (L*n), (C (u : ℚ) * X + C ((d : ℚ) * (j : ℚ) + (v : ℚ)))

/-- A coefficient of order `k` chooses the variable from exactly `k` factors. -/
theorem translatedBlock_coeff_integral {n L d : ℕ} (hd : 0 < d) (u : ℕ) (v : ℤ) (k : ℕ) :
    ∃ z : ℤ, (z : ℚ) = (n.lcmUpto : ℚ)^k * (translatedBlock n L d u v).coeff k := by
  have hp : 0 < classBonus L d := prod_pos fun p h ↦ pow_pos (Nat.mem_primeFactors.mp h).1.pos _
  have h (p : ℕ) (hm : p ∈ d.primeFactors) :
      L * n.factorial.factorization p ≤ (classBonus L d ^ n).factorization p :=
    classBonus_factorization (n := n) (L := L) hm
  have he : translatedBlock n L d u v = blockWithMultiplier n L d u (classBonus L d ^ n) v := by
    simp only [translatedBlock,blockWithMultiplier,Nat.cast_pow]
  rw [he]
  exact blockWithMultiplier_coeff_integral hd (pow_pos hp _) h u v k

end BetaCommon
