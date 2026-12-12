module

public import PoweredBeta.SelectedNumerator
public import PoweredBeta.SelectedDenominator
public import PoweredBeta.Extra
public import PoweredBeta.Criterion

@[expose] public section

namespace PoweredBeta

open PowerSeries Finset BetaCommon
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem rational_integral {a : ℚ} (ha : a.den < p) : localNorm p a ≤ 1 := by
  rw [← a.num_div_den, localNorm_div, localNorm_small a.den_pos ha, div_one]
  exact localNorm_int _

theorem quotient_close {x y a b : ℚ} (hb : localNorm p b = 1)
    (hx : localNorm p x = 1) (hy : localNorm p y = 1)
    (h1 : localNorm p (a-x) < 1) (h2 : localNorm p (b-y) < 1) :
    localNorm p (a/b - x/y) < 1 := by
  have hn (z : ℚ) (h : localNorm p z = 1) : z ≠ 0 := by intro he; simp [he] at h
  rw [div_sub_div _ _ (hn b hb) (hn y hy), localNorm_div, localNorm_mul, hb, hy, one_mul, div_one,
    show a*y - b*x = (a-x)*y - (b-y)*x by ring]
  exact localNorm_sub_lt (localNorm_mul_lt h1 hy.le) (localNorm_mul_lt h2 hx.le)

theorem quotient_coeff {U V A B : PowerSeries ℚ} {x y : ℚ}
    (hU : UnitReduction p U) (hV : UnitReduction p V)
    (hu : localNorm p (coeff 0 U - x) < 1) (hv : localNorm p (coeff 0 V - y) < 1)
    (hx : localNorm p x = 1) (hy : localNorm p y = 1)
    (he : A * U = B * V) {S : ℕ} (hB : ∀ k, k < S → localNorm p (coeff k B) ≤ 1)
    (j : Fin S) :
    localNorm p (coeff j.val A) ≤ 1 ∧
    localNorm p (coeff j.val A - y / x * coeff j.val B) < 1 := by
  obtain ⟨ha,hb⟩ := hU.quotient hV he hB j.val j.isLt
  refine ⟨ha, ?_⟩
  have hq := quotient_close hU.unit hy hx hv hu
  have hz := localNorm_mul_lt hq (hB j.val j.isLt)
  rw [sub_mul] at hz
  simpa only [sub_add_sub_cancel] using (localNorm_add _ _).trans_lt (max_lt hb hz)

theorem scaled_equation {A B U V D : PowerSeries ℚ} {e f t : ℕ}
    (ht : e = f+t) (hD : D ≠ 0)
    (h : A * (C ((p:ℚ)^e) * D * U) = C ((p:ℚ)^f) * (B*D) * V) :
    (C ((p:ℚ)^t) * A) * U = B * V := by
  have hn : C ((p:ℚ)^f) ≠ 0 := by
    intro he
    have hh := congrArg constantCoeff he
    rw [constantCoeff_C,map_zero] at hh
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hh
  apply mul_left_cancel₀ (mul_ne_zero hn hD)
  rw [ht,pow_add,map_mul] at h
  calc
    _ = A * (C ((p:ℚ)^f) * C ((p:ℚ)^t) * D * U) := by ring
    _ = _ := by rw [h]; ring

theorem base_den_ne {n : ℕ} (i : Pole n) (s : ℕ) :
    atPoint (polePoint i) (otherPoleFactors polePoint s i) ≠ 0 := by
  intro hz
  have h := congrArg constantCoeff hz
  rw [atPoint_constant,map_zero, otherPoleFactors, Polynomial.eval_prod] at h
  apply (prod_ne_zero_iff.mpr ?_) h
  intro j hj
  rw [poleFactor, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact pow_ne_zero _ (sub_ne_zero.mpr ((polePoint_injective n).ne (mem_erase.mp hj).1.symm))

/-- Every selected pole reduces to its trimmed counterpart, with one common
unit for the entire array. In particular this unit may be factored out of the
rational correction. -/
theorem selected_coefficients {q : ℕ} (hq : 0 < q) (hp : 480 < p)
    (hint : ∀ i j, localNorm p (trimmed hq i j) ≤ 1) :
    ∃ u : ℚ, localNorm p u = 1 ∧ ∀ i j,
      localNorm p ((p:ℚ)^(8591*q+j.val) * poles hq p (selected p 480 i) j) ≤ 1 ∧
      localNorm p ((p:ℚ)^(8591*q+j.val) * poles hq p (selected p 480 i) j -
        u * trimmed hq i j) < 1 := by
  have hp' : 2 < p := by omega
  obtain ⟨x,hx,hd⟩ := tracked_denominator hp' 480 (35*q)
  obtain ⟨y,hy,hn⟩ := (tracked_numerator hp').pow q
  refine ⟨y / x, by rw [localNorm_div,hy,hx,div_one], fun i j ↦ ?_⟩
  obtain ⟨U,hU,hu,hD⟩ := hd i
  obtain ⟨V,hV,hv,hN⟩ := hn i.val
  have hcc : Expands (numerator p 1 ^ q) (poles hq p) :=
    (expansion_exists (d := p) hq (le_refl 1)).choose_spec
  have hdd : Expands (numerator 1 0 ^ q) (trimmed hq) :=
    (expansion_exists (d := 1) hq (Nat.zero_le 1)).choose_spec
  obtain ⟨F,hF,hf⟩ := local_series hcc (selected p 480 i)
  obtain ⟨G,hG,hg⟩ := local_series hdd i
  have hG' (k : ℕ) (hk : k < 35*q) : localNorm p (coeff k G) ≤ 1 := by
    rw [show coeff k G = _ from hG ⟨k,hk⟩]
    exact hint _ _
  have he := congrArg (rescale (p:ℚ)) hf
  rw [map_mul] at he
  change rescale (p:ℚ) F * localMap p (i.val*p)
    (otherPoleFactors polePoint (35*q) (selected p 480 i)) =
    localMap p (i.val*p) (numerator p 1 ^ q) at he
  simp only [map_one_at, ← map_pow] at hN hD
  rw [hD,hN] at he
  change rescale _ F * (C _ * atPoint (polePoint i) _ * U) =
    C _ * atPoint (polePoint i) (numerator 1 0 ^ q) * V at he
  rw [← hg] at he
  have hrel := scaled_equation (t := 8591*q) (by omega) (base_den_ne i (35*q)) he
  have hq' := quotient_coeff hU hV hu hv hx hy hrel hG' j
  rw [coeff_C_mul, coeff_rescale, hF, hG, ← mul_assoc, ← pow_add] at hq'
  exact hq'

theorem prime_law {q : ℕ} (hq : 0 < q) : primeLaw hq := by
  let bound := ∑ i, ∑ j, (trimmed hq i j).den
  refine ⟨bound+481, fun p hp hP ↦ ?_⟩
  have hi (i : Pole 480) (j : Fin (35*q)) : localNorm p (trimmed hq i j) ≤ 1 := by
    have hle : (trimmed hq i j).den ≤ bound :=
      (single_le_sum (f := fun k ↦ (trimmed hq i k).den) (fun _ _ ↦ Nat.zero_le _) (mem_univ j)).trans
        (single_le_sum (f := fun l ↦ ∑ k, (trimmed hq l k).den)
          (fun _ _ ↦ Nat.zero_le _) (mem_univ i))
    exact rational_integral (by omega)
  obtain ⟨u,hu,h⟩ := selected_coefficients hq (by omega : 480 < p) hi
  have hx := nonselected hq (by omega : 480 < p)
    (show Expands (numerator p 1 ^ q) (poles hq p) from
      (expansion_exists (d := p) hq (le_refl 1)).choose_spec)
  refine ⟨u,hu,?_,hx,fun i j ↦ (h i j).2⟩
  intro i j
  by_cases hd : p ∣ i.val
  · obtain ⟨k,hk⟩ := hd
    have hle : k ≤ 480 := Nat.le_of_mul_le_mul_right
      (show k*p ≤ 480*p by rw [mul_comm, ← hk]; exact Nat.le_of_lt_succ i.isLt)
      (Fact.out : p.Prime).pos
    have he : i = selected p 480 ⟨k,Nat.lt_succ_of_le hle⟩ := Fin.ext (hk.trans (mul_comm p k))
    rw [he]
    exact (h _ j).1
  · exact (hx i hd j).le

theorem criterion {q : ℕ} (hq : 0 < q) (h : Estimates hq) (hs : seed hq ≠ 0) :
    ∃ j ∈ targets q, Irrational (beta (2*j)) :=
  of_estimates hq h (prime_law hq) hs

end
end PoweredBeta
