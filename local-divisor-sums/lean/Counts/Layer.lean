module
public import Counts.Color
@[expose] public section
noncomputable section
namespace Counts
open Finset
open scoped Classical

open Filter Topology

private theorem rare_color {l b : ℕ} (h : 0 < l) (T : Tests l b) {δ : ℝ}
    (hd : 1 / (l:ℝ) < δ) :
    ∃ r < l, Rare δ (fun n ↦ T.color n = r) := by
  let f := fun r ↦ freq T.period (fun n ↦ T.color n = r)
  obtain ⟨r, hr, hmin⟩ := exists_min_image (range l) f ⟨0,mem_range.mpr h⟩
  have he : ∑ j ∈ range l, f j = 1 := by
    simp only [f, freq, mass_sum, ← sum_div]
    rw [sum_comm]
    have hi : ∀ n : ℕ, T.color n ∈ range l := fun _ ↦ mem_range.mpr (Nat.mod_lt _ h)
    have hn := T.period_pos
    rw [div_eq_iff (by positivity), one_mul]
    trans ∑ _ ∈ Icc 1 T.period, (1:ℝ)
    · refine sum_congr rfl fun n _ ↦ ?_
      rw [sum_eq_single_of_mem _ (hi n), ite_eq_left rfl]
      exact fun j _ hne ↦ ite_eq_right (Ne.symm hne)
    simp
  have hle : f r ≤ 1 / l := by
    rw [le_div_iff₀' (by positivity)]
    have hsum := sum_le_sum hmin
    rwa [sum_const, card_range, nsmul_eq_mul, he] at hsum
  exact ⟨r,mem_range.mp hr,rare_of_periodic (L := T.period)
    (fun n ↦ by rw [T.periodic n]) T.period_pos (hle.trans_lt hd)⟩

structure Layer (k : ℕ) where
  paint : ℕ → Prop
  sparse : Rare (tol k) paint
  outside : ∀ n, paint n → ¬(gate k).hit n
  fail : ℕ → Prop
  misses : Rare (tol k) fail
  bound : ℕ
  access : ∀ n, ¬(gate k).hit n → ¬fail n →
    ∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ≤ bound ∧ p ∣ n ∧ paint (n/p)

theorem layer_exists (k : ℕ) : Nonempty (Layer k) := by
  let b := max 3 (gate k).bound
  obtain ⟨T,hT⟩ := Tests.select (tol_pos k) b (k+2)
  have hd : 1 / ((k+2:ℕ):ℝ) < tol k := by
    unfold tol
    apply one_div_lt_one_div_of_lt (by positivity)
    push_cast
    linarith
  obtain ⟨r, hr, hs⟩ := rare_color (by omega) T hd
  refine ⟨⟨fun n ↦ T.color n = r ∧ ¬(gate k).hit n,
    hs.mono (fun _ _ e ↦ e.1) le_rfl,fun _ e ↦ e.2,
    fun n ↦ ¬T.ready n, hT, T.allPrimes.sup id, ?_⟩⟩
  intro n hn hf
  obtain ⟨p,hp,hpr,hb,hdiv,hc⟩ := T.reach (not_not.mp hf) hr
  refine ⟨p,hpr,(le_max_left _ _).trans_lt hb,le_sup (f := id) hp,hdiv,hc,fun h ↦ hn ?_⟩
  have hh := ((gate k).large _ hpr ((le_max_right _ _).trans_lt hb) (n/p)).mpr h
  rwa [Nat.mul_div_cancel' hdiv] at hh

def layer (k : ℕ) : Layer k := Classical.choice (layer_exists k)

end Counts
