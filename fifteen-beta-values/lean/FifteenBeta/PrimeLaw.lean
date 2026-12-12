module

public import PoweredBeta.PrimeLaw
public import FifteenBeta.SelectedNumerator
public import FifteenBeta.Extra
public import FifteenBeta.Criterion

@[expose] public section

namespace FifteenBeta

open PoweredBeta (atPoint Pole Expands local_series selected tracked_denominator localMap map_one_at polePoint scaled_equation base_den_ne quotient_coeff rational_integral beta)

open PowerSeries Finset BetaCommon
noncomputable section
variable {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 1000000 in
/-- Every selected pole reduces to its trimmed counterpart, with one common
unit for the entire array. In particular this unit may be factored out of the
rational correction. -/
theorem selected_coefficients {q : ℕ} (hq : 0 < q) (hp : 96 < p)
    (hint : ∀ i j, localNorm p (trimmed hq i j) ≤ 1) :
    ∃ u : ℚ, localNorm p u = 1 ∧ ∀ i j,
      localNorm p ((p:ℚ)^(1325*q+j.val) * poles hq p (selected p 96 i) j) ≤ 1 ∧
      localNorm p ((p:ℚ)^(1325*q+j.val) * poles hq p (selected p 96 i) j -
        u * trimmed hq i j) < 1 := by
  have hp' : 2 < p := by omega
  obtain ⟨x,hx,hd⟩ := tracked_denominator hp' 96 (31*q)
  obtain ⟨y,hy,hn⟩ := (tracked_numerator hp').pow q
  refine ⟨y / x, by rw [localNorm_div,hy,hx,div_one], fun i j ↦ ?_⟩
  obtain ⟨U,hU,hu,hD⟩ := hd i
  obtain ⟨V,hV,hv,hN⟩ := hn i.val
  have hcc : Expands (numerator p 1 ^ q) (poles hq p) :=
    (expansion_exists (d := p) hq (le_refl 1)).choose_spec
  have hdd : Expands (numerator 1 0 ^ q) (trimmed hq) :=
    (expansion_exists (d := 1) hq (Nat.zero_le 1)).choose_spec
  obtain ⟨F,hF,hf⟩ := local_series hcc (selected p 96 i)
  obtain ⟨G,hG,hg⟩ := local_series hdd i
  have hG' (k : ℕ) (hk : k < 31*q) : localNorm p (coeff k G) ≤ 1 := by
    rw [show coeff k G = _ from hG ⟨k,hk⟩]
    exact hint _ _
  have he := congrArg (rescale (p:ℚ)) hf
  rw [map_mul] at he
  change rescale (p:ℚ) F * localMap p (i.val*p)
    (otherPoleFactors polePoint (31*q) (selected p 96 i)) =
    localMap p (i.val*p) (numerator p 1 ^ q) at he
  simp only [map_one_at, ← map_pow] at hN hD
  rw [hD,hN] at he
  change rescale _ F * (C _ * atPoint (polePoint i) _ * U) =
    C _ * atPoint (polePoint i) (numerator 1 0 ^ q) * V at he
  rw [← hg] at he
  have hrel := scaled_equation (t := 1325*q) (by omega) (base_den_ne i (31*q)) he
  have hq' := quotient_coeff hU hV hu hv hx hy hrel hG' j
  rw [coeff_C_mul, coeff_rescale, hF, hG, ← mul_assoc, ← pow_add] at hq'
  exact hq'

theorem prime_law {q : ℕ} (hq : 0 < q) : primeLaw hq := by
  let bound := ∑ i, ∑ j, (trimmed hq i j).den
  refine ⟨bound+97, fun p hp hP ↦ ?_⟩
  have hi (i : Pole 96) (j : Fin (31*q)) : localNorm p (trimmed hq i j) ≤ 1 := by
    have hle : (trimmed hq i j).den ≤ bound :=
      (single_le_sum (f := fun k ↦ (trimmed hq i k).den) (fun _ _ ↦ Nat.zero_le _) (mem_univ j)).trans
        (single_le_sum (f := fun l ↦ ∑ k, (trimmed hq l k).den)
          (fun _ _ ↦ Nat.zero_le _) (mem_univ i))
    exact rational_integral (by omega)
  obtain ⟨u,hu,h⟩ := selected_coefficients hq (by omega : 96 < p) hi
  have hx := nonselected hq (by omega : 96 < p)
    (show Expands (numerator p 1 ^ q) (poles hq p) from
      (expansion_exists (d := p) hq (le_refl 1)).choose_spec)
  refine ⟨u,hu,?_,hx,fun i j ↦ (h i j).2⟩
  intro i j
  by_cases hd : p ∣ i.val
  · obtain ⟨k,hk⟩ := hd
    have hle : k ≤ 96 := Nat.le_of_mul_le_mul_right
      (show k*p ≤ 96*p by rw [mul_comm, ← hk]; exact Nat.le_of_lt_succ i.isLt)
      (Fact.out : p.Prime).pos
    have he : i = selected p 96 ⟨k,Nat.lt_succ_of_le hle⟩ := Fin.ext (hk.trans (mul_comm p k))
    rw [he]
    exact (h _ j).1
  · exact (hx i hd j).le

theorem criterion {q : ℕ} (hq : 0 < q) (h : Estimates hq) (hs : seed hq ≠ 0) :
    ∃ j ∈ targets q, Irrational (beta (2*j)) :=
  of_estimates hq h (prime_law hq) hs

end
end FifteenBeta
