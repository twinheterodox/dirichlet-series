module

public import AsymptoticBeta.Optimize
public import AsymptoticBeta.Closure

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Finset Real Filter
open scoped Topology

/-- Finite-grid conditions. H bounds the number of fractions with room for
the zeros in the determinant estimate. C fixes the order on the scale of n. -/
structure Admissible (s : ℕ) (Q : Finset ℕ) (H C : ℝ) : Prop where
  even : Even s
  denominator : ∀ q ∈ Q, 0 < q ∧ 4 ∣ q
  closed : ClosedGrid Q
  budget : 64 * (1 + ∑ q ∈ Q, (q.totient : ℝ)) ≤ H
  large : H < C
  space : H + 2*C + 100 < s
  rate_lt : log (normalizingFactor Q) + 100*s + (s - H - 2*C) * log (H / C) < 0

theorem budget_bound {P : Finset Nat.Primes} (hP : two ∉ P) {B : ℝ}
    (hB : (period P:ℝ) ≤ B) :
    64 * (1 + ∑ q ∈ grids P B, (q.totient:ℝ)) ≤ (128 + 64 * density P) * B^2 := by
  have h1 : 1 ≤ B := le_trans (by exact_mod_cast (show 1 ≤ period P from period_pos P)) hB
  have h0 : 0 ≤ B := by linarith
  have h := grids_totient hP h0
  have hd := density_pos P
  nlinarith [mul_le_mul_of_nonneg_left hB h0, mul_nonneg hd.le (sq_nonneg B),
    one_le_pow₀ h1 (n := 2)]

theorem scale_separation {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ x in atTop, b * cutoff a x ^ 2 < order x ∧
      b * cutoff a x ^ 2 + 2 * order x + 100 < x := by
  have ht : Tendsto (fun x : ℝ ↦ (100:ℝ) / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hu := (((cutoff_sq_over a).const_mul b).add (order_over.const_mul 2)).add ht
  norm_num at hu
  have hv := (log_ratio_over ha hb).eventually (gt_mem_nhds (show (-1:ℝ) < 0 by norm_num))
  filter_upwards [pos_logs, hu.eventually (gt_mem_nhds zero_lt_one),hv,
    (cutoff_top ha).eventually (eventually_gt_atTop 0)] with x hx hu hv hc
  obtain ⟨hx,hl,hll⟩ := hx
  have ho : 0 < order x := div_pos hx hll
  constructor
  · have h := (div_lt_iff₀ hll).mp hv
    rw [zero_mul] at h
    exact (div_lt_one ho).mp ((log_neg_iff (by positivity)).mp h)
  · field_simp at hu
    linarith

theorem eventual_admissible {P : Finset Nat.Primes} (hP : two ∉ P)
    {a d : ℝ} (ha : 0 < a) (hd : density P / 2 < d) (ha' : d * a ^ 2 < 2) :
    ∀ᶠ s : ℕ in atTop, Even s →
      Admissible s (grids P (cutoff a s)) ((128 + 64 * density P) * cutoff a s ^ 2)
        (order s) := by
  let b := 128 + 64 * density P
  have hb : 0 < b := by have := density_pos P; unfold b; positivity
  have ht := (cutoff_top ha).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop (period P : ℝ)),
    ht.eventually (eventually_ge_atTop (4*(period P:ℝ))),
    ht.eventually (grid_cost hP hd),
    tendsto_natCast_atTop_atTop.eventually (scale_separation ha hb),
    tendsto_natCast_atTop_atTop.eventually (rate_negative ha hb ha' 100)] with s hm hm4 hc hs hn
  intro he
  have h0 : 0 ≤ cutoff a s := (Nat.cast_nonneg _).trans hm
  refine ⟨he, fun q h ↦ ⟨(grids_bound hP h0 h).1, (grids_bound hP h0 h).2.1⟩,
    grids_closed hP hm4,budget_bound hP hm,hs.1,hs.2,?_⟩
  exact lt_of_le_of_lt (add_le_add_left (add_le_add_left hc _) _) hn

/-- The asymptotic conclusion, given the finite determinant criterion. -/
theorem of_finite_grids
    (finite : ∀ (s : ℕ) (Q : Finset ℕ) (H C : ℝ), Admissible s Q H C →
        Q.card ≤ irrationalCount s)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ s : ℕ, N ≤ s → Even s →
      (2 * sqrt (kappa / 3) - ε) * scale s ≤ (irrationalCount s : ℝ) := by
  obtain ⟨P,a,d,hP,ha,hd,ha',h⟩ := choose_parameters hε
  apply eventually_atTop.1
  filter_upwards [eventual_admissible hP ha hd ha',
    tendsto_natCast_atTop_atTop.eventually (large_grids P h)] with s hs hl
  intro he
  exact hl.trans (Nat.cast_le.mpr (finite _ _ _ _ (hs he)))

end AsymptoticBeta
