module
public import MobiusGap.Counting
@[expose] public section

/-! Integrate finitely many indicator functions above log n. This permits an
upper estimate without any interchange of an infinite sum with an integral. -/
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Topology
namespace MobiusGap

def layer (s : ℝ) (n : ℕ) : ℝ → ℝ :=
  (Set.Ioi (log n)).indicator (fun y => exp (-s * y))

variable {u : ℕ → ℂ} {s : ℝ} {n : ℕ}

theorem layer_int (hs : 0 < s) (n : ℕ) : IntegrableOn (layer s n) (Set.Ioi 0) :=
  (integrableOn_exp_mul_Ioi (neg_neg_of_pos hs) 0).indicator measurableSet_Ioi

theorem layer_value (hs : 0 < s) (hn : 0 < n) :
    (∫ y in Set.Ioi 0, layer s n y) = wt s n / s := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [layer,setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (log_nonneg hn')),
    integral_exp_mul_Ioi (neg_neg_of_pos hs), neg_div_neg_eq,wt,
    rpow_def_of_pos (by positivity),mul_comm]

theorem layer_bound (F : Finset ℕ) (hF : ∀ n ∈ F, 0 < n ∧ u n ≠ 0) (s y : ℝ) :
    ∑ n ∈ F, layer s n y ≤ count u (exp y) * exp (-s * y) := by
  let A := F.filter (fun n : ℕ => log n < y)
  have hsub : A ⊆ supp u (exp y) := by
    intro n hn
    obtain ⟨h,h'⟩ := mem_filter.mp hn
    obtain ⟨hn₁,hn₂⟩ := hF n h
    exact (mem_supp (exp_pos y).le).mpr ⟨hn₁,((log_lt_iff_lt_exp (by positivity)).mp h').le,hn₂⟩
  have he : ∑ n ∈ F, layer s n y = ∑ _n ∈ A, exp (-s * y) := by
    simp only [A,sum_filter,layer,Set.indicator,Set.mem_Ioi]
  rw [he,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) (exp_pos _).le

theorem D_integral_bound (hs : 1 < s) {v : ℝ → ℝ} (hv : IntegrableOn v (Set.Ioi 0))
    (hb : ∀ y : ℝ, 0 < y → count u (exp y) * exp (-s*y) ≤ v y) :
    D u s ≤ (∫ y in Set.Ioi 0, v y) * s := by
  apply (term_sum u hs).tsum_le_of_sum_le
  intro S
  let F := S.filter (fun n => 0 < n ∧ u n ≠ 0)
  have hF : ∀ n ∈ F, 0 < n ∧ u n ≠ 0 := fun _ hn => (mem_filter.mp hn).2
  have hpos : 0 < s := zero_lt_one.trans hs
  have hi : ∀ n ∈ F, IntegrableOn (layer s n) (Set.Ioi 0) := fun n _ => layer_int hpos n
  have hsum : ∑ n ∈ S, term u s n = ∑ n ∈ F, wt s n := by
    rw [show F = S.filter (fun n => 0 < n ∧ u n ≠ 0) from rfl,sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases hn : 0 < n
    · by_cases he : u n = 0 <;> simp [term,hn,he]
    · simp [Nat.eq_zero_of_not_pos hn,term,wt_zero hs]
  rw [hsum,← div_le_iff₀ hpos,Finset.sum_div]
  have he : ∑ n ∈ F, wt s n / s = ∫ y in Set.Ioi 0, ∑ n ∈ F, layer s n y := by
    rw [integral_finsetSum F hi]
    exact sum_congr rfl fun n hn => (layer_value hpos (hF _ hn).1).symm
  rw [he]
  exact setIntegral_mono_on (integrable_finsetSum F hi) hv measurableSet_Ioi fun y hy =>
    (layer_bound F hF s y).trans (hb y hy)

end MobiusGap
