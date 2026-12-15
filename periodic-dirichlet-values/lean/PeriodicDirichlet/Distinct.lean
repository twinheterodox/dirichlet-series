module

public import PeriodicDirichlet.Detection
public import PeriodicDirichlet.ZeroCount
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Order.SuccPred.Archimedean

@[expose] public section
noncomputable section
namespace PeriodicDirichlet
open Finset Filter
open scoped Topology
variable {D : ℕ} [NeZero D] {f : ZMod D → ℚ}

def distinctCount (f : ZMod D → ℚ) (δ s : ℕ) : ℕ := by
  classical
  exact (((Icc 2 s).filter fun j ↦ j % 2 = δ ∧ Irrational (L f j)).image (L f)).card

theorem uniform_distinct (hf : f ≠ 0) (δ s : ℕ) : count f δ s ≤ D * distinctCount f δ s := by
  classical
  let A := (Icc 2 s).filter fun j ↦ j % 2 = δ ∧ Irrational (L f j)
  change A.card ≤ D * (A.image (L f)).card
  calc
    _ = ∑ y ∈ A.image (L f), (A.filter fun j ↦ L f j = y).card :=
      (card_eq_sum_card_fiberwise (f := L f) (fun j hj ↦ mem_image_of_mem _ hj))
    _ ≤ ∑ _y ∈ A.image (L f), D := by
      refine sum_le_sum fun y _ ↦ few_repeats hf y _ ?_
      intro j hj
      obtain ⟨hj,he⟩ := mem_filter.mp hj
      exact ⟨(mem_Icc.mp (mem_filter.mp hj).1).1,he⟩
    _ = _ := by simp [mul_comm]

private theorem first_term (hf : f ≠ 0) :
    ∃ v : ℕ, 2 ≤ v ∧ f v ≠ 0 ∧ ∀ n : ℕ, 2 ≤ n → f n ≠ 0 → v ≤ n := by
  classical
  have he : ∃ v : ℕ, 2 ≤ v ∧ f v ≠ 0 := by
    obtain ⟨a,ha⟩ := Function.ne_iff.mp hf
    have := NeZero.pos D
    refine ⟨a.val + 2*D,by omega,?_⟩
    simpa using (show f a ≠ 0 from ha)
  exact ⟨_,(Nat.find_spec he).1,(Nat.find_spec he).2,fun _ hn hh ↦ Nat.find_min' he ⟨hn,hh⟩⟩

private def deltaTerm (f : ZMod D → ℚ) (v j n : ℕ) : ℝ :=
  ((v:ℝ)/n)^j * (f n:ℝ) * (1 - (n:ℝ)⁻¹)

private theorem delta_sum (f : ZMod D → ℚ) (v j : ℕ) (hj : 2 ≤ j) :
    (v:ℝ)^j * (L f j - L f (j+1)) = ∑' n, deltaTerm f v j n := by
  rw [L,L,← (term_summable f hj).tsum_sub (term_summable f (show 2 ≤ j+1 by omega)),
    ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  simp only [deltaTerm,pow_succ,div_eq_mul_inv,mul_inv_rev]
  ring

private theorem delta_limit (hf : f ≠ 0) :
    ∃ (v : ℕ) (c : ℝ), 0 < v ∧ c ≠ 0 ∧
      Tendsto (fun j : ℕ ↦ (v:ℝ)^j * (L f j - L f (j+1))) atTop (𝓝 c) := by
  obtain ⟨v,hv,hfv,hm⟩ := first_term hf
  have hv' : 1 < (v:ℝ) := by exact_mod_cast hv
  let c := (f v:ℝ) * (1 - (v:ℝ)⁻¹)
  have hc : c ≠ 0 := mul_ne_zero (by exact_mod_cast hfv)
    (sub_pos.mpr (inv_lt_one_of_one_lt₀ hv')).ne'
  refine ⟨v,c,by omega,hc,?_⟩
  obtain ⟨C,hC,hb⟩ := coeff_bound f
  have hsmall (n : ℕ) (hn : n < v) (j : ℕ) (hj : 2 ≤ j) : deltaTerm f v j n = 0 := by
    rcases n with _|_|n
    · simp [deltaTerm,zero_pow (show j ≠ 0 by omega)]
    · simp [deltaTerm]
    have hh : f (n+2 : ℕ) = 0 := by
      by_contra h
      exact hn.not_ge (hm _ (by omega) h)
    unfold deltaTerm
    rw [hh]
    simp
  have hs := (Real.summable_one_div_nat_pow.mpr (show 1 < (2:ℕ) by decide)).mul_left
    (C * (v:ℝ)^2)
  have ht : Tendsto (fun j ↦ ∑' n, deltaTerm f v j n) atTop
      (𝓝 (∑' n : ℕ, if n = v then c else (0:ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (f := deltaTerm f v)
      (g := fun n ↦ if n = v then c else 0) hs ?_ ?_
    · intro n
      rcases lt_trichotomy n v with h|rfl|h
      · rw [ite_eq_right h.ne]
        exact tendsto_const_nhds.congr' ((eventually_ge_atTop 2).mono fun j hj ↦ (hsmall n h j hj).symm)
      · have hv0 : (n:ℝ) ≠ 0 := by positivity
        simp [deltaTerm,div_self hv0,c]
      · have hn : 0 < n := by omega
        have hvn : (v:ℝ) / n < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast h)
        have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hvn).mul_const
          (f n:ℝ)).mul_const (1 - (n:ℝ)⁻¹)
        simpa [deltaTerm,h.ne'] using ht
    filter_upwards [eventually_ge_atTop 2] with j hj n
    by_cases h : n < v
    · rw [hsmall n h j hj,norm_zero]
      positivity
    have hn : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have h1 : (v:ℝ) / n ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast le_of_not_gt h)
    have h2 := sub_pos.mpr (inv_lt_one_of_one_lt₀ hn)
    simp only [deltaTerm,Real.norm_eq_abs,abs_mul,abs_of_pos h2,abs_of_nonneg
      (by positivity : 0 ≤ ((v:ℝ)/n)^j)]
    calc
      _ ≤ ((v:ℝ)/n)^2 * C * 1 := by
        exact mul_le_mul (mul_le_mul (pow_le_pow_of_le_one (by positivity) h1 hj) (hb _)
          (abs_nonneg _) (by positivity)) (sub_le_self _ (by positivity)) h2.le (by positivity)
      _ = _ := by rw [div_pow]; ring
  simp only [tsum_ite_eq] at ht
  exact ht.congr' ((eventually_ge_atTop 2).mono fun j hj ↦ (delta_sum f v j hj).symm)

/-- Beyond a fixed initial segment, all integer exponents give different values. -/
theorem eventually_injective (hf : f ≠ 0) :
    ∃ N : ℕ, Set.InjOn (L f) (Set.Ici N) := by
  obtain ⟨v,c,hv,hc,ht⟩ := delta_limit hf
  rcases hc.lt_or_gt with h|h
  · obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds h))
    refine ⟨N,StrictMonoOn.injOn ?_⟩
    apply strictMonoOn_of_lt_succ Set.ordConnected_Ici
    intro j _ hj _
    have hh : (v:ℝ)^j * (L f j - L f (j+1)) < 0 := hN j hj
    exact sub_neg.mp (neg_of_mul_neg_right hh (by positivity))
  · obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (lt_mem_nhds h))
    refine ⟨N,StrictAntiOn.injOn ?_⟩
    apply strictAntiOn_of_succ_lt Set.ordConnected_Ici
    intro j _ hj _
    have hh : 0 < (v:ℝ)^j * (L f j - L f (j+1)) := hN j hj
    exact sub_pos.mp (pos_of_mul_pos_right hh (by positivity))

theorem fixed_distinct (hf : f ≠ 0) :
    ∃ N : ℕ, ∀ δ s, count f δ s ≤ distinctCount f δ s + N := by
  classical
  obtain ⟨N,hN⟩ := eventually_injective hf
  refine ⟨N,fun δ s ↦ ?_⟩
  let A := (Icc 2 s).filter fun j ↦ j % 2 = δ ∧ Irrational (L f j)
  change A.card ≤ (A.image (L f)).card + N
  have h1 : (A \ range N).card ≤ (A.image (L f)).card := by
    have hi : Set.InjOn (L f) (↑(A \ range N) : Set ℕ) :=
      hN.mono (fun i hi ↦ le_of_not_gt fun h ↦ (mem_sdiff.mp hi).2 (mem_range.mpr h))
    rw [← card_image_of_injOn hi]
    exact card_le_card (image_mono _ sdiff_subset)
  have h2 : (A ∩ range N).card ≤ N := (card_le_card inter_subset_right).trans_eq (card_range _)
  exact (card_sdiff_add_card_inter A (range N)).symm.le.trans (Nat.add_le_add h1 h2)

end PeriodicDirichlet
