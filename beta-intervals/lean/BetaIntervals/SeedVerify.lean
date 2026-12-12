module

public import BetaIntervals.SeedFactors
public import BetaIntervals.Jet
public import FifteenBeta.Criterion

@[expose] public section
namespace FifteenBeta.IntervalSeed
open PoweredBeta hiding widths numerator filler trimmed poles seed expansion_exists
open PowerSeries Finset BetaCommon

def start (s : ℕ) : List ℤ := 1 :: List.replicate (s-1) 0

/-- Truncated integer multiplication checks the candidate jet by cross multiplication. -/
def verify (q : ℕ) (a b : Code) (l : List ℤ) : Bool :=
  decide (l.length = 31*q) && decide (a.v = 40) && decide (b.v = 1) &&
    decide (b.roots = [-2]) &&
    decide (action (a.pow q) (start (31*q)) = action (b.pow (31*q)) l)

noncomputable section

theorem start_rep (s : ℕ) : Represents 1 (start s) := by
  intro j hj
  cases j with
  | zero => simp [atI,start,Near]
  | succ n =>
    have hn : n < s-1 := by simpa [start] using hj
    simp [atI,start,Near,hn]

theorem val_pow (a : Code) (q : ℕ) : (a.pow q).v = a.v * q := by
  induction q with
  | zero => rfl
  | succ n ih => simp only [Code.pow,Code.mul,ih,Nat.mul_succ,add_comm]

theorem roots_pow (a : Code) (q : ℕ) : roots (a.pow q).roots = roots a.roots ^ q := by
  induction q with
  | zero => simp [Code.pow,Code.one,roots]
  | succ n ih => simp only [Code.pow, Code.mul, roots_append, ih, pow_succ']

theorem denominator_unit (b : Code) (hb : b.roots = [-2]) (n : ℕ)
    {U : PowerSeries ℚ} (hu : UnitReduction P U) :
    Integral P (roots (b.pow n).roots * U) ∧
    localNorm P (coeff 0 (roots (b.pow n).roots * U)) = 1 := by
  rw [roots_pow,hb,roots,roots,mul_one]
  refine ⟨((Integral.linear (localNorm_int _) (localNorm_nat _)).pow n).mul hu.bound,?_⟩
  rw [coeff_zero_eq_constantCoeff_apply,map_mul,map_pow,← coeff_zero_eq_constantCoeff_apply U,
    localNorm_mul,hu.unit,mul_one,localNorm_pow]
  simp only [lin,map_add,map_mul,constantCoeff_C,constantCoeff_X,mul_zero,add_zero,
    Int.cast_neg, Int.cast_ofNat]
  have ht : localNorm P (-2) = 1 := by simpa [localNorm] using localNorm_two (p := P) (by decide)
  rw [ht,one_pow]

theorem cancel_jet {A B D : PowerSeries ℚ} {s : ℕ}
    (hd : Integral P D) (h0 : localNorm P (coeff 0 D) = 1)
    (h : ∀ k < s, Near (coeff k (A*D)) (coeff k (B*D))) :
    ∀ k < s, Near (coeff k A) (coeff k B) := by
  have hh (k : ℕ) (hk : k < s) : localNorm P (coeff k ((A-B)*D)) < 1 := by
    rw [sub_mul,map_sub]; exact h k hk
  suffices ∀ k < s, localNorm P (coeff k (A-B)) < 1 by simpa only [map_sub] using this
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    let t := antidiagonal k
    have hm : (k,0) ∈ t := mem_antidiagonal.mpr rfl
    have hr : localNorm P (∑ i ∈ t.erase (k,0), coeff i.1 (A-B) * coeff i.2 D) < 1 := by
      apply localNorm_sum_lt_one
      intro i hi
      obtain ⟨hne,hmem⟩ := mem_erase.mp hi
      have he := mem_antidiagonal.mp hmem
      have hj : i.1 < k := by
        by_contra! ha
        exact hne (Prod.ext (by omega) (by omega))
      exact localNorm_mul_lt (ih _ hj (hj.trans hk)) (hd _)
    rw [sum_erase_eq_sub hm] at hr
    have hs := localNorm_sub_lt (hh k hk) hr
    rw [coeff_mul, sub_sub_cancel, localNorm_mul, h0, mul_one] at hs
    exact hs

theorem check_product {q : ℕ} {a b : Code} {l : List ℤ}
    (hv : verify q a b l) {N D F : PowerSeries ℚ}
    (hn : Codes N (a.pow q)) (hd : Codes D (b.pow (31*q)))
    (he : F*D = N) :
    ∀ j < 31*q, Near (((P:ℚ)^(9*q))⁻¹ * coeff j F) (atI l j) := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨hl,ha⟩,hb⟩,hr⟩,hv⟩ := hv
  obtain ⟨U,hu,hcu,hu'⟩ := hn
  obtain ⟨V,hv',hcv,hd'⟩ := hd
  let A := roots (a.pow q).roots * U
  let B := roots (b.pow (31*q)).roots * V
  let T := C (((P:ℚ)^(9*q))⁻¹) * F
  have ht : T * B = A := by
    apply mul_left_cancel₀ (show C ((P:ℚ)^(40*q)) ≠ 0 by
      intro h
      have h' := congrArg constantCoeff h
      rw [constantCoeff_C, map_zero] at h'
      exact (by unfold P; positivity : (P:ℚ)^(40*q) ≠ 0) h')
    rw [hu',hd',val_pow,val_pow,ha,hb,one_mul] at he
    unfold A B T
    rw [← he]
    have ht' : (P:ℚ)^(40*q) * ((P:ℚ)^(9*q))⁻¹ = (P:ℚ)^(31*q) := by
      rw [show 40*q = 31*q+9*q by omega, pow_add, mul_assoc, mul_inv_cancel₀
        (by unfold P; positivity : (P:ℚ)^(9*q) ≠ 0), mul_one]
    rw [← mul_assoc, ← mul_assoc _ _ F, ← map_mul, ht']
    ring
  obtain ⟨hi,h0⟩ := denominator_unit b hr (31*q) hv'
  have h1 := (start_rep (31*q)).with_unit (a := a.pow q) hu hcu
  rw [one_mul,hv] at h1
  have h2 := (jet_rep l).with_unit (a := b.pow (31*q)) hv' hcv
  have hc : ∀ j < 31*q, Near (coeff j (T*B)) (coeff j (jet l*B)) := by
    intro j hj
    rw [ht]
    have hj' : j < (action (b.pow (31*q)) l).length := by
      rwa [action,List.length_map,roots_len,hl]
    exact chain (h1 j hj') (flip (h2 j hj'))
  simpa only [T,jet,coeff_mk,coeff_C_mul] using cancel_jet hi h0 hc

theorem jet_check {q : ℕ} (hq : 0 < q) (i : Pole 96) {a b : Code} {l : List ℤ}
    (he : numCode i.val = a ∧ denCode i.val = b) (hv : verify q a b l) (j : Fin (31*q)) :
    Near (((P:ℚ)^(9*q))⁻¹ * (P:ℚ)^j.val * trimmed hq i j) (atI l j.val) := by
  obtain ⟨F,hF,h⟩ := local_series (c := trimmed hq)
    (expansion_exists (d := 1) hq (Nat.zero_le 1)).choose_spec i
  have hx := congrArg (rescale (P:ℚ)) h
  rw [map_mul] at hx
  change rescale _ F * localMap P i.val _ = localMap P i.val _ at hx
  rw [map_pow] at hx
  have hn := (numerator_codes i.val).pow q
  have hd := denominator_codes i (31*q)
  rw [he.1] at hn
  rw [he.2] at hd
  have hm := check_product hv hn hd hx j.val j.isLt
  rwa [coeff_rescale, hF, ← mul_assoc] at hm

end
end FifteenBeta.IntervalSeed
