module

/- Adapted from beta-4-22-irrationality, Beta22/Analytic/ContourDecay.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.ContourRay

@[expose] public section

noncomputable section

namespace Beta38.Analytic.CO

open Complex Polynomial

lemma norm_eval_le_poly (p : ℂ[X]) (z : ℂ) :
    ‖p.eval z‖ ≤ (∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖) * (1 + ‖z‖) ^ p.natDegree := by
  rw [eval_eq_sum_range, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i hi => ?_))
  rw [norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  calc ‖z‖ ^ i ≤ (1 + ‖z‖) ^ i := pow_le_pow_left₀ (norm_nonneg _) (by linarith) i
    _ ≤ (1 + ‖z‖) ^ p.natDegree := pow_le_pow_right₀ (by linarith [norm_nonneg z]) hi'

lemma one_add_norm_le_of_re {r z : ℂ} {c₁ c : ℝ} (hc : c₁ < c) (hr : r.re ≤ c₁) (hz : c ≤ z.re) :
    (c - c₁) / (1 + ‖r‖ + (c - c₁)) * (1 + ‖z‖) ≤ ‖z - r‖ := by
  set d := c - c₁ with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  have h1 : d ≤ ‖z - r‖ := by
    have := Complex.re_le_norm (z - r)
    rw [Complex.sub_re] at this
    linarith
  have h2 : ‖z‖ ≤ ‖r‖ + ‖z - r‖ := by
    have := norm_add_le r (z - r)
    simpa using this
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg r, norm_nonneg z]

lemma exists_multiset_prod_ge (s : Multiset ℂ) {c₁ c : ℝ} (hc : c₁ < c)
    (hs : ∀ r ∈ s, r.re ≤ c₁) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℂ, c ≤ z.re →
      ε * (1 + ‖z‖) ^ Multiset.card s ≤ ‖(s.map (fun r => z - r)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, one_pos, fun z _ => by simp⟩
  | cons a s ih =>
    obtain ⟨ε, hε, hb⟩ := ih (fun r hr => hs r (Multiset.mem_cons_of_mem hr))
    have ha := hs a (Multiset.mem_cons_self a s)
    have hd0 : 0 < c - c₁ := by linarith
    refine ⟨(c - c₁) / (1 + ‖a‖ + (c - c₁)) * ε, by positivity, fun z hz => ?_⟩
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ]
    have e1 := one_add_norm_le_of_re hc ha hz
    have e2 := hb z hz
    have hp : 0 ≤ (1 + ‖z‖) ^ Multiset.card s := by positivity
    calc (c - c₁) / (1 + ‖a‖ + (c - c₁)) * ε * ((1 + ‖z‖) ^ Multiset.card s * (1 + ‖z‖))
        = ((c - c₁) / (1 + ‖a‖ + (c - c₁)) * (1 + ‖z‖)) * (ε * (1 + ‖z‖) ^ Multiset.card s) := by
          ring
      _ ≤ ‖z - a‖ * ‖((s.map (fun r => z - r)).prod)‖ :=
          mul_le_mul e1 e2 (by positivity) (norm_nonneg _)

theorem exists_norm_eval_ge {q : ℂ[X]} (hq : q ≠ 0) {c₁ c : ℝ} (hc : c₁ < c)
    (hroot : ∀ z : ℂ, q.eval z = 0 → z.re ≤ c₁) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℂ, c ≤ z.re → ε * (1 + ‖z‖) ^ q.natDegree ≤ ‖q.eval z‖ := by
  obtain ⟨ε, hε, hb⟩ := exists_multiset_prod_ge q.roots hc (fun r hr =>
    hroot r ((mem_roots hq).1 hr))
  have hlc : 0 < ‖q.leadingCoeff‖ := norm_pos_iff.2 (leadingCoeff_ne_zero.2 hq)
  refine ⟨‖q.leadingCoeff‖ * ε, by positivity, fun z hz => ?_⟩
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := q))
  have hev : q.eval z = q.leadingCoeff * (q.roots.map (fun r => z - r)).prod := by
    conv_lhs => rw [← hfac]
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl (fun r _ => ?_)
    simp
  rw [hev, norm_mul, ← IsAlgClosed.card_roots_eq_natDegree (p := q), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb z hz) (norm_nonneg _)

end Beta38.Analytic.CO
