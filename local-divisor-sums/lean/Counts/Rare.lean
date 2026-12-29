module
public import Counts.Miss
@[expose] public section
noncomputable section
namespace Counts
open Finset
open scoped Classical

open Filter Topology

def freq (N : ℕ) (P : ℕ → Prop) := mass (Icc 1 N) P / N
def Rare (δ : ℝ) (P : ℕ → Prop) : Prop :=
  ∀ᶠ N in atTop, mass (Icc 1 N) P ≤ δ * N

theorem freq_mean (N : ℕ) (P : ℕ → Prop) :
    freq N P = mean N (fun m ↦ if P (m+1) then 1 else 0) := by
  rw [freq, mass_sum, mean]
  congr 1
  refine sum_bij' (fun i _ ↦ i-1) (fun i _ ↦ i+1) ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp only [mem_Icc] at hi; simp; omega
  · intro i hi; simp only [mem_range] at hi; simpa using hi
  · intro i hi; exact Nat.sub_add_cancel (mem_Icc.mp hi).1
  · intros; simp
  · intro i hi; rw [Nat.sub_add_cancel (mem_Icc.mp hi).1]

variable {N L : ℕ} {P Q : ℕ → Prop} {δ ε : ℝ}

theorem freq_eq (hN : 0 < N) (P : ℕ → Prop) :
    mass (Icc 1 N) P = freq N P * N :=
  (div_mul_cancel₀ _ (by positivity : (N:ℝ) ≠ 0)).symm

theorem freq_nonneg (N : ℕ) (P : ℕ → Prop) : 0 ≤ freq N P :=
  div_nonneg (mass_nonneg _ _) (by positivity)

theorem freq_not (hN : 0 < N) (P : ℕ → Prop) :
    freq N (fun n ↦ ¬ P n) = 1 - freq N P := by
  rw [eq_sub_iff_add_eq, freq_mean, freq_mean, ← mean_add]
  apply Eq.trans _ (mean_const hN 1)
  simp only [mean]
  congr 1
  exact sum_congr rfl fun i _ ↦ by by_cases h : P (i+1) <;> simp [h]

theorem freq_le_one (hN : 0 < N) (P : ℕ → Prop) : freq N P ≤ 1 :=
  sub_nonneg.mp ((freq_not hN P) ▸ freq_nonneg N (fun n ↦ ¬P n) : 0 ≤ 1 - freq N P)

theorem freq_upper (hp : Function.Periodic P L) (hL : 0 < L) (hN : 0 < N) :
    freq N P ≤ freq L P + (L:ℝ)/N := by
  rw [freq_mean, freq_mean]
  have h : Function.Periodic (fun m ↦ if P (m+1) then (1:ℝ) else 0) L := by
    intro n
    simp only [add_right_comm n L 1, hp (n+1)]
  simpa only [mul_one] using periodic_upper h hL hN (fun _ ↦ by split <;> simp)
    (c := 1) (fun _ ↦ by split <;> simp)

theorem freq_limit (hp : Function.Periodic P L) (hL : 0 < L) :
    Tendsto (fun N ↦ freq N P) atTop (𝓝 (freq L P)) := by
  have h0 : Tendsto (fun N : ℕ ↦ (L:ℝ)/N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have lo := (tendsto_const_nhds (x := freq L P)).sub h0
  have hi := (tendsto_const_nhds (x := freq L P)).add h0
  rw [sub_zero] at lo
  rw [add_zero] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with M hm
    have he := freq_upper (P := fun n ↦ ¬ P n) (fun n ↦ congrArg Not (hp n)) hL hm
    rw [freq_not hm, freq_not hL] at he
    linarith
  · exact (eventually_gt_atTop 0).mono fun _ hm ↦ freq_upper hp hL hm

theorem rare_of_freq (h : ∀ᶠ N in atTop, freq N P ≤ δ) : Rare δ P := by
  filter_upwards [h, eventually_gt_atTop 0] with N hn hx
  rw [freq_eq hx]
  exact mul_le_mul_of_nonneg_right hn (by positivity)

theorem rare_of_periodic (hp : Function.Periodic P L) (hL : 0 < L)
    (hδ : freq L P < δ) : Rare δ P :=
  rare_of_freq ((freq_limit hp hL).eventually (ge_mem_nhds hδ))

theorem Rare.mono (h : Rare δ P) (hsub : ∀ n, 0 < n → Q n → P n)
    (hle : δ ≤ ε) : Rare ε Q := by
  filter_upwards [h] with N hn
  exact (mass_mono (fun n h' ↦ hsub n (mem_Icc.mp h').1)).trans
    (hn.trans (mul_le_mul_of_nonneg_right hle (by positivity)))

theorem Rare.union (h : Rare δ P) (h' : Rare ε Q) : Rare (δ+ε) (fun n ↦ P n ∨ Q n) := by
  filter_upwards [h,h'] with N hn hn'
  rw [add_mul]
  exact (mass_or _ _ _).trans (add_le_add hn hn')

theorem rare_empty (h : 0 ≤ δ) : Rare δ (fun _ ↦ False) :=
  Eventually.of_forall fun _ ↦ by simp [mass]; positivity

theorem rare_finite {ι : Type*} (t : Finset ι) (E : ι → ℕ → Prop)
    (h : ∀ i ∈ t, Rare δ (E i)) : Rare (t.card * δ) (fun n ↦ ∃ i ∈ t, E i n) := by
  filter_upwards [(eventually_all_finset t).mpr h] with N hn
  apply (mass_cover E (fun _ _ e ↦ e)).trans
  simpa only [sum_const, nsmul_eq_mul, mul_assoc] using sum_le_sum hn

end Counts
