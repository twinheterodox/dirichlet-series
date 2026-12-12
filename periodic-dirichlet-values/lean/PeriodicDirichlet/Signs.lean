module

public import PeriodicDirichlet.Sparse
public import PeriodicDirichlet.Mellin
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
noncomputable section
namespace PeriodicDirichlet
open Polynomial Finset Real Set

theorem remove_zeros (p : ℝ[X]) (hp : p ≠ 0) (P : ℝ → Prop) [DecidablePred P] :
    ∃ q : ℝ[X], p = zerosPoly (p.roots.filter P) * q ∧
      ∀ x, P x → q.eval x ≠ 0 := by
  obtain ⟨q,hq⟩ := (Multiset.prod_X_sub_C_dvd_iff_le_roots hp
    (p.roots.filter P)).mpr (p.roots.filter_le _)
  change p = zerosPoly (p.roots.filter P) * q at hq
  refine ⟨q,hq,fun x hx he ↦ ?_⟩
  have hh : p.roots = p.roots.filter P + q.roots := by

    exact (congrArg roots hq).trans ((roots_mul (by rw [← hq];exact hp)).trans
      (by rw [zeros_roots]))
  have ht := congrArg (Multiset.filter P) hh
  rw [Multiset.filter_add, Multiset.filter_eq_self.mpr (show ∀ x ∈ p.roots.filter P, P x from fun x hx ↦ (Multiset.mem_filter.mp hx).2)] at ht
  have hz : q.roots.filter P = 0 := by simpa using ht.symm
  have hn : q ≠ 0 := by intro h;rw [h,mul_zero] at hq;contradiction
  have hmem : x ∈ q.roots.filter P := Multiset.mem_filter.mpr ⟨(mem_roots hn).mpr he,hx⟩
  simp [hz] at hmem

def reflected (s : Multiset ℝ) := s.map fun x ↦ -log x

theorem reflected_pos {s : Multiset ℝ} (h : ∀ a ∈ s, a ∈ Ioo (0:ℝ) 1) :
    ∀ b ∈ reflected s, 0 < b := by
  intro b hb
  obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hb
  exact neg_pos.mpr (log_neg (h a ha).1 (h a ha).2)

theorem test_poly (s : Multiset ℝ) (h : ∀ a ∈ s, a ∈ Ioo (0:ℝ) 1)
    (S : Finset ℕ) (hs : s.card < S.card) :
    ∃ p q : ℝ[X], p ≠ 0 ∧ p.support ⊆ S ∧ p = zerosPoly (reflected s) * q ∧
      ∀ t, 0 < t → q.eval t ≠ 0 := by
  obtain ⟨U,hu,hc⟩ := Finset.le_card_iff_exists_subset_card.mp (show s.card+1 ≤ S.card from hs)
  have he : (reflected s).card = s.card := Multiset.card_map _ _
  obtain ⟨p,hp,hsub,hd⟩ := sparse_multiple (reflected s) U (by omega)
  have hz : p.roots.filter (0 < ·) = reflected s := by
    have hl := (Multiset.prod_X_sub_C_dvd_iff_le_roots hp (reflected s)).mp hd
    have ha := Multiset.filter_le_filter (p := fun x ↦ 0 < x) hl
    rw [Multiset.filter_eq_self.mpr (reflected_pos h)] at ha
    apply (Multiset.eq_of_le_of_card_le ha _).symm
    have hlt := positive_roots_lt p hp
    have hh := Finset.card_le_card hsub
    omega
  obtain ⟨q,hq,hq'⟩ := remove_zeros p hp (0 < ·)
  rw [hz] at hq
  exact ⟨p,q,hp,hsub.trans hu,hq,hq'⟩

theorem paired_factor (s : Multiset ℝ) (h : ∀ a ∈ s, a ∈ Ioo (0:ℝ) 1)
    (t : ℝ) : 0 ≤ (-1:ℝ)^s.card * (zerosPoly s).eval (exp (-t)) *
      (zerosPoly (reflected s)).eval t := by
  induction s using Multiset.induction_on with
  | empty => simp [zerosPoly,reflected]
  | @cons a s ih =>
    have ha := (h a (by simp)).1
    have hh := ih (fun x hx ↦ h x (Multiset.mem_cons_of_mem hx))
    have h0 : 0 ≤ -(exp (-t)-a) * (t - -log a) := by
      rcases le_total a (exp (-t)) with he|he
      · exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (sub_nonneg.mpr he))
          (by linarith [show log a ≤ -t by simpa using log_le_log ha he])
      · exact mul_nonneg (neg_nonneg.mpr (sub_nonpos.mpr he))
          (by linarith [show -t ≤ log a by simpa using log_le_log (exp_pos _) he])
    simp only [Multiset.card_cons,pow_succ,zerosPoly,reflected,Multiset.map_cons,
      Multiset.prod_cons,eval_mul,eval_sub,eval_X,eval_C]
    convert mul_nonneg hh h0 using 1
    unfold zerosPoly reflected
    ring

end PeriodicDirichlet
