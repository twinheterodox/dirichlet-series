module

public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace EvenBetaCounts

open Polynomial
open scoped BigOperators

-- Erasing the leading term removes exactly one support element.
private theorem signVariations_lt_support_real (p : Polynomial ℝ) (hp : p ≠ 0) :
    signVariations p < p.support.card := by
  suffices bound : ∀ k : ℕ, ∀ q : Polynomial ℝ, q.support.card = k →
      q ≠ 0 → signVariations q < q.support.card by
    exact bound _ p rfl hp
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ih q hq hq0
  have hmem : q.natDegree ∈ q.support :=
    Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hq0)
  have hcard : q.eraseLead.support.card + 1 = q.support.card := by
    rw [eraseLead_support]
    exact Finset.card_erase_add_one hmem
  by_cases hz : q.eraseLead = 0
  · have hm : q = monomial q.natDegree q.leadingCoeff := by
      simpa only [hz, zero_add] using (eraseLead_add_monomial_natDegree_leadingCoeff q).symm
    have hv : signVariations q = 0 := by rw [hm, signVariations_monomial]
    rw [hv, ← hcard]
    exact Nat.zero_lt_succ _
  · have hlt : q.eraseLead.support.card < k := by
      rw [← hq, ← hcard]
      exact Nat.lt_succ_self _
    have htail := ih _ hlt q.eraseLead rfl hz
    rw [← hcard]
    exact lt_of_le_of_lt (signVariations_le_eraseLead_succ q) (Nat.succ_lt_succ htail)

theorem positive_roots_lt_support (p : Polynomial ℝ) (hp : p ≠ 0) :
    (p.roots.toFinset.filter (fun x ↦ 0 < x)).card < p.support.card := by
  classical
  -- Forgetting multiplicities cannot increase the number of positive roots.
  let s : Multiset ℝ := p.roots.filter (fun x ↦ 0 < x)
  have hset : s.toFinset = p.roots.toFinset.filter (fun x ↦ 0 < x) := by
    ext x
    simp [s, and_comm]
  rw [← hset]
  apply lt_of_le_of_lt (Multiset.toFinset_card_le s)
  exact lt_of_le_of_lt (by simpa only [s, ← Multiset.countP_eq_card_filter] using
    roots_countP_pos_le_signVariations p) (signVariations_lt_support_real p hp)

theorem generalized_vandermonde_kernel {n : ℕ} (x : Fin n → ℝ)
    (hx : Function.Injective x) (hxpos : ∀ i, 0 < x i)
    (e : Fin n → ℕ) (he : Function.Injective e)
    (c : Fin n → ℝ)
    (h : ∀ i, ∑ j, c j * x i ^ e j = 0) :
    ∀ j, c j = 0 := by
  classical
  let p : Polynomial ℝ := ∑ j : Fin n, monomial (e j) (c j)
  have hcoeff (m : ℕ) :
      p.coeff m = ∑ i : Fin n, (monomial (e i) (c i)).coeff m :=
    map_sum (Polynomial.lcoeff ℝ m) _ _
  have hterm (i : Fin n) (m : ℕ) (hm : e i ≠ m) :
      (monomial (e i) (c i)).coeff m = 0 := by
    simp [Polynomial.coeff_monomial, Ne.symm hm]
  -- At e j only the j-th summand can contribute a coefficient.
  have hdiag (j : Fin n) : p.coeff (e j) = c j := by
    calc
      p.coeff (e j) = (monomial (e j) (c j)).coeff (e j) := by
        rw [hcoeff]
        refine Finset.sum_eq_single j ?_ ?_
        · intro i _ hij
          exact hterm i (e j) (fun hij' ↦ hij (he hij'))
        · simp
      _ = c j := by simp [Polynomial.coeff_monomial]
  have hsupp : p.support ⊆ Finset.univ.image e := by
    intro m hm
    by_contra hn
    have hc : p.coeff m = 0 := by
      rw [hcoeff]
      apply Finset.sum_eq_zero
      intro i _
      apply hterm
      intro hi
      exact hn (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
    exact (Polynomial.mem_support_iff.mp hm) hc
  have hsupp_card : p.support.card ≤ n := by
    calc
      p.support.card ≤ (Finset.univ.image e).card := Finset.card_le_card hsupp
      _ ≤ n := by simpa only [Finset.card_univ, Fintype.card_fin] using
        (Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := e))
  have heval (i : Fin n) : p.eval (x i) = 0 := by
    change (evalRingHom (x i)) (∑ j : Fin n, monomial (e j) (c j)) = 0
    rw [map_sum]
    exact (Finset.sum_congr rfl fun j _ ↦ eval_monomial).trans (h i)
  intro j
  by_contra hj
  have hp : p ≠ 0 := by
    intro hp0
    apply hj
    rw [← hdiag j, hp0, Polynomial.coeff_zero]
  -- Mapping by an embedding keeps all n evaluation points distinct.
  let pts : Finset ℝ := Finset.univ.map (⟨x, hx⟩ : Fin n ↪ ℝ)
  have hpts : pts ⊆ p.roots.toFinset.filter (fun z ↦ 0 < z) := by
    intro z hz
    change z ∈ Finset.univ.map (⟨x, hx⟩ : Fin n ↪ ℝ) at hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hz
    exact Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (heval i)), hxpos i⟩
  have hroots : n ≤ (p.roots.toFinset.filter (fun z ↦ 0 < z)).card := by
    simpa only [pts, Finset.card_map, Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_card hpts
  exact (not_lt_of_ge (hsupp_card.trans hroots)) (positive_roots_lt_support p hp)

end EvenBetaCounts
