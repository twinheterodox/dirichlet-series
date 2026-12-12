module

public import PoweredBeta.Denominator
public import PoweredBeta.Numerator

@[expose] public section

namespace PoweredBeta

open PowerSeries Finset BetaCommon
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem local_series {n S : ℕ} {A : Polynomial ℚ} {c : Pole n → Fin S → ℚ}
    (h : Expands A c) (i : Pole n) :
    ∃ F : PowerSeries ℚ, (∀ j : Fin S, coeff j.val F = c i j) ∧
      F * atPoint (polePoint i) (otherPoleFactors polePoint S i) = atPoint (polePoint i) A := by
  obtain ⟨u,hu,hc⟩ := local_coeff_of_partial_fractions _ (polePoint_injective n) c A h i
  let B := atPoint (polePoint i) (otherPoleFactors polePoint S i)
  refine ⟨atPoint (polePoint i) A * B.invOfUnit u, hc, ?_⟩
  rw [mul_assoc, mul_comm _ (atPoint _ _), mul_invOfUnit B u hu, mul_one]

theorem cancel_den {A B : PowerSeries ℚ} {k e t : ℕ} (hd : Regular p k B)
    (hn : DivSeries p e (A*B)) (ht : k < e+t) (j : ℕ) :
    localNorm p ((p:ℚ)^t * coeff j A) < 1 := by
  obtain ⟨D,hD,h0,rfl⟩ := hd
  obtain ⟨U,hU,he⟩ := hn
  let m := e+t-k
  have hm : 0 < m := Nat.sub_pos_of_lt ht
  have hc : C ((p:ℚ)^k) ≠ 0 := by
    have hp : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    intro he
    have hh := congrArg constantCoeff he
    rw [constantCoeff_C, map_zero] at hh
    exact pow_ne_zero k hp hh
  let V := C ((p:ℚ)^t) * A
  have hV : V * D = C ((p:ℚ)^m) * U := by
    apply mul_left_cancel₀ hc
    rw [← mul_assoc _ (C _), ← map_mul, ← pow_add, show k+m = e+t by unfold m; omega,
      pow_add, map_mul]
    calc
      _ = C ((p:ℚ)^t) * (A * (C ((p:ℚ)^k) * D)) := by unfold V; ring
      _ = _ := by rw [he]; ring
  have hlt (l : ℕ) : localNorm p (coeff l (V * D)) < 1 := by
    rw [hV, coeff_C_mul]
    apply localNorm_mul_lt _ (hU _)
    rw [localNorm_pow]
    exact pow_lt_one₀ (localNorm_nonneg _) localNorm_self hm.ne'
  suffices ∀ k, localNorm p (coeff k V) < 1 by
    simpa only [V, coeff_C_mul] using this j
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    let s := antidiagonal k
    have hm' : (k,0) ∈ s := mem_antidiagonal.mpr rfl
    have hr : localNorm p (∑ i ∈ s.erase (k,0), coeff i.1 V * coeff i.2 D) < 1 := by
      apply localNorm_sum_lt_one
      intro i hi
      obtain ⟨hne,hmem⟩ := mem_erase.mp hi
      have he' := mem_antidiagonal.mp hmem
      have hi' : i.1 < k := by
        by_contra! ha
        exact hne (Prod.ext (by omega) (by omega))
      exact localNorm_mul_lt (ih i.1 hi') (hD _)
    rw [sum_erase_eq_sub hm'] at hr
    have hs := localNorm_sub_lt (hlt k) hr
    rw [coeff_mul, sub_sub_cancel, localNorm_mul, h0, mul_one] at hs
    exact hs

theorem nonselected {q : ℕ} (hq : 0 < q) (hp : 480 < p)
    {c : Pole (480*p) → Fin (35*q) → ℚ} (hc : Expands (numerator p 1 ^ q) c)
    (i : Pole (480*p)) (hi : ¬ p ∣ i.val) (j : Fin (35*q)) :
    localNorm p ((p:ℚ)^(8591*q+j.val) * c i j) < 1 := by
  obtain ⟨F,hF,he⟩ := local_series hc i
  obtain ⟨k,hk,hD⟩ := denominator_regular (by omega) hp i hi (35*q)
  have hx := congrArg (rescale (p:ℚ)) he
  rw [map_mul] at hx
  change rescale _ F * localMap p i.val _ = localMap p i.val _ at hx
  have hh := (numerator_div (by omega : 2 < p) i.val).pow q
  rw [← map_pow, ← hx] at hh
  have ht := cancel_den (t := 8591*q) hD hh (by omega) j.val
  rw [coeff_rescale, hF, ← mul_assoc, ← pow_add] at ht
  exact ht

end
end PoweredBeta
