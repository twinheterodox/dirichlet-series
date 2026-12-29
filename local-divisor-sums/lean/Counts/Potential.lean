module
public import Counts.Predict
@[expose] public section
noncomputable section
namespace Counts
open Finset
open scoped Classical

namespace Prediction

def hits (H k n : ℕ) (f : ℕ → ℕ) (S : Finset ℕ) :=
  #{i ∈ range n | possible H k i S (f i)}

def cost (H k n : ℕ) (f : ℕ → ℕ) (S : Finset ℕ) : ℝ :=
  2 ^ hits H k n f S

def total (H k n : ℕ) (f : ℕ → ℕ) : ℝ :=
  ∑ S ∈ (range k).powerset, cost H k n f S

def extra (H k n : ℕ) (f : ℕ → ℕ) (v : ℕ) : ℝ :=
  ∑ S ∈ (range k).powerset, if possible H k n S v then cost H k n f S else 0

theorem cost_nonneg (H k n : ℕ) (f : ℕ → ℕ) (S : Finset ℕ) :
    0 ≤ cost H k n f S := by unfold cost; positivity

theorem total_nonneg (H k n : ℕ) (f : ℕ → ℕ) :
    0 ≤ total H k n f := sum_nonneg fun _ _ ↦ cost_nonneg _ _ _ _ _

variable {H k n : ℕ} {f g : ℕ → ℕ}

private theorem cost_step (h : ∀ i < n, g i = f i) (S : Finset ℕ) :
    cost H k (n+1) g S = cost H k n f S +
      if possible H k n S (g n) then cost H k n f S else 0 := by
  have he : {i ∈ range n | possible H k i S (g i)} =
      {i ∈ range n | possible H k i S (f i)} := by
    apply filter_congr
    exact fun i hi ↦ by rw [h i (mem_range.mp hi)]
  unfold cost hits
  rw [range_add_one, filter_insert, he]
  have hn : n ∉ {i ∈ range n | possible H k i S (f i)} := by simp
  split
  · rw [card_insert_of_notMem hn, pow_succ]
    ring
  · simp

theorem total_step (H k : ℕ) (h : ∀ i < n, g i = f i) :
    total H k (n+1) g = total H k n f + extra H k n f (g n) := by
  rw [total, total, extra, ← sum_add_distrib]
  exact sum_congr rfl fun S _ ↦ cost_step h S

theorem options_bound (hi : n+1 ≤ k*H) (f : ℕ → ℕ) :
    ∑ v ∈ range H, extra H k n f v ≤ total H k n f := by
  unfold extra total
  rw [sum_comm]
  refine sum_le_sum fun S _ ↦ ?_
  by_cases h : ∃ v ∈ range H, possible H k n S v
  · obtain ⟨v, hv, he⟩ := h
    rw [sum_eq_single_of_mem v hv]
    · simp [he]
    · exact fun w _ hne ↦ ite_eq_right (fun hw ↦ hne (unique hi hw he))
  · push Not at h
    rw [sum_eq_zero (fun v hv ↦ ite_eq_right (h v hv))]
    exact cost_nonneg _ _ _ _ _

theorem choose_value (hH : 0 < H) (hi : n+1 ≤ k*H) (f : ℕ → ℕ) :
    ∃ v < H, extra H k n f v ≤ total H k n f / H := by
  obtain ⟨v, hv, hmin⟩ := exists_min_image (range H) (extra H k n f)
    ⟨0, mem_range.mpr hH⟩
  refine ⟨v, mem_range.mp hv, ?_⟩
  have he := (sum_le_sum hmin).trans (options_bound hi f)
  rw [sum_const, card_range, nsmul_eq_mul] at he
  exact (le_div_iff₀' (by positivity : 0 < (H:ℝ))).mpr he

private theorem cost_mono {S T : Finset ℕ} (hS : S ⊆ range k) (he : ∀ d < k, d ∈ S ↔ d ∈ T)
    (H n : ℕ) (f : ℕ → ℕ) : cost H (k+1) n f T ≤ cost H k n f S := by
  unfold cost hits
  apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
  apply card_le_card
  intro i hi
  obtain ⟨hi, A, ha, hv⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi,A,?_,hv⟩
  ext d
  by_cases hd : d < k
  · rw [he d hd, ← ha]
    simp [prefixOf, hd, Nat.lt_succ_of_lt hd]
  · have hs : d ∉ S := fun h ↦ hd (mem_range.mp (hS h))
    simp [prefixOf, hd, hs]

theorem total_extend (H k n : ℕ) (f : ℕ → ℕ) :
    total H (k+1) n f ≤ total H k n f * 2 := by
  rw [total, range_add_one, sum_powerset_insert (by simp), mul_two, total]
  apply add_le_add
  · exact sum_le_sum fun S hs ↦ cost_mono (mem_powerset.mp hs) (fun _ _ ↦ Iff.rfl) _ _ _
  · exact sum_le_sum fun S hs ↦ cost_mono (mem_powerset.mp hs)
      (fun d hd ↦ by simp [hd.ne]) _ _ _

end Prediction
end Counts
