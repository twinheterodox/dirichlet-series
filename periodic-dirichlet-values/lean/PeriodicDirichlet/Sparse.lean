module

public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.LinearAlgebra.Dimension.Finite

@[expose] public section
noncomputable section
namespace PeriodicDirichlet
open Polynomial Finset

theorem positive_roots_lt (p : ℝ[X]) (hp : p ≠ 0) :
    (p.roots.filter (0 < ·)).card < p.support.card := by
  apply lt_of_le_of_lt (show (p.roots.filter (0 < ·)).card ≤ p.signVariations from
    by simpa only [Multiset.countP_eq_card_filter] using p.roots_countP_pos_le_signVariations)
  suffices ∀ q : ℝ[X], q ≠ 0 → q.signVariations < q.support.card from this p hp
  intro q hq
  induction hk : q.support.card using Nat.strong_induction_on generalizing q with
  | ind k ih =>
    subst k
    by_cases he : q.eraseLead = 0
    · have hm := q.eraseLead_add_monomial_natDegree_leadingCoeff
      rw [he,zero_add] at hm
      have h := card_support_eq_one_of_eraseLead_eq_zero hq he
      rw [h,← hm,signVariations_monomial]
      decide
    rw [← card_support_eraseLead_add_one hq]
    exact lt_of_le_of_lt q.signVariations_le_eraseLead_succ (Nat.succ_lt_succ (ih _ (eraseLead_support_card_lt hq) q.eraseLead he rfl))

def zerosPoly (s : Multiset ℝ) : ℝ[X] := (s.map fun x ↦ X - C x).prod

theorem zeros_monic (s : Multiset ℝ) : (zerosPoly s).Monic := monic_multisetProd_X_sub_C s
theorem zeros_degree (s : Multiset ℝ) : (zerosPoly s).natDegree = s.card :=
  natDegree_multiset_prod_X_sub_C_eq_card s
theorem zeros_roots (s : Multiset ℝ) : (zerosPoly s).roots = s := roots_multiset_prod_X_sub_C s

theorem sparse_multiple (s : Multiset ℝ) (S : Finset ℕ) (hS : s.card < S.card) :
    ∃ p : ℝ[X], p ≠ 0 ∧ p.support ⊆ S ∧ zerosPoly s ∣ p := by
  classical
  let P := zerosPoly s
  let _ : Module.Finite ℝ (AdjoinRoot P) := (zeros_monic s).finite_adjoinRoot
  let v (i : S) := AdjoinRoot.mk P (X ^ i.val)
  have h : ¬LinearIndependent ℝ v := by
    intro hi
    have ht := hi.fintype_card_le_finrank
    rw [Fintype.card_coe, (AdjoinRoot.powerBasis (zeros_monic s).ne_zero).finrank,
      AdjoinRoot.powerBasis_dim,zeros_degree] at ht
    exact not_le.mpr hS ht
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨a,ha,i,hi⟩ := h
  let p : ℝ[X] := ∑ j : S, monomial j.val (a j)
  have hc (n : ℕ) : p.coeff n = ∑ j : S, if j.val = n then a j else 0 := by
    simp [p,coeff_monomial,Finsupp.single_apply]
  refine ⟨p,?_,?_,?_⟩
  · intro he
    have hh := hc i.val
    rw [he,coeff_zero,sum_eq_single i] at hh
    · exact hi (by simpa using hh.symm)
    · exact fun j _ hj ↦ ite_eq_right (fun hv ↦ hj (Subtype.ext hv))
    · simp
  · intro n hn
    by_contra h
    apply mem_support_iff.mp hn
    rw [hc]
    exact sum_eq_zero fun j _ ↦ ite_eq_right (by rintro rfl;exact h j.property)
  · apply AdjoinRoot.mk_eq_zero.mp
    unfold p
    rw [map_sum]
    refine Eq.trans (sum_congr rfl fun j _ ↦ ?_) ha
    rw [← C_mul_X_pow_eq_monomial,map_mul,Algebra.smul_def]
    rfl

end PeriodicDirichlet
