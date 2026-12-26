module
public import MobiusGap.Rows
@[expose] public section

/-! Dirichlet weights. A choice of one supporting index for each nonzero
summand is injective whenever a fixed map recovers the original index. -/
noncomputable section
open Finset
namespace MobiusGap

def wt (s : ℝ) (n : ℕ) := (n : ℝ) ^ (-s)

def term (g : ℕ → ℂ) (s : ℝ) (n : ℕ) : ℝ := if g n = 0 then 0 else wt s n

def D (g : ℕ → ℂ) (s : ℝ) := ∑' n, term g s n

variable {s : ℝ} {a m : ℕ} {P : Finset ℕ} {u g : ℕ → ℂ}

theorem wt_nn (s : ℝ) (n : ℕ) : 0 ≤ wt s n := Real.rpow_nonneg (by positivity) _

theorem wt_zero (hs : 1 < s) : wt s 0 = 0 := by
  simp [wt,Real.zero_rpow (by linarith : -s ≠ 0)]

theorem wt_mul (s : ℝ) (a b : ℕ) : wt s (a*b) = wt s a * wt s b := by
  simp only [wt,Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

theorem wt_anti (hs : 1 < s) {a b : ℕ} (ha : 0 < a) (hb : a ≤ b) :
    wt s b ≤ wt s a :=
  Real.rpow_le_rpow_of_nonpos (by exact_mod_cast ha) (by exact_mod_cast hb) (by linarith)

theorem wt_num (s : ℝ) (S : Finset ℕ) : wt s (num S) = ∏ p ∈ S, wt s p := by
  induction S using Finset.induction_on with
  | empty => simp [wt,num]
  | @insert a S ha ih =>
    rw [num,prod_insert ha,wt_mul,prod_insert ha]
    exact congrArg (wt s a * ·) ih

theorem term_nn (g : ℕ → ℂ) (s : ℝ) (n : ℕ) : 0 ≤ term g s n :=
  ite_nonneg le_rfl (wt_nn s n)

theorem term_sum (g : ℕ → ℂ) (hs : 1 < s) : Summable (term g s) := by
  apply Summable.of_nonneg_of_le (term_nn g s) _ (Real.summable_nat_rpow.mpr (neg_lt_neg hs))
  intro n
  unfold term
  split
  · exact wt_nn s n
  · exact le_rfl

theorem D_nn (g : ℕ → ℂ) (s : ℝ) : 0 ≤ D g s := tsum_nonneg (term_nn g s)

theorem coded {ι : Type} (hs : 1 < s) (F : Finset ι) (v : ι → ℝ) (key : ℕ → ι)
    (h : ∀ i ∈ F, v i ≠ 0 → ∃ n, key n = i ∧ g n ≠ 0 ∧ v i ≤ wt s n) :
    ∑ i ∈ F, v i ≤ D g s := by
  classical
  let A := F.filter (fun i => v i ≠ 0)
  have hx : ∀ i ∈ A, ∃ n, key n = i ∧ g n ≠ 0 ∧ v i ≤ wt s n := by
    intro i hi
    exact h i (mem_filter.mp hi).1 (mem_filter.mp hi).2
  choose! z hz using hx
  have hinj : Set.InjOn z A := by
    intro i hi j hj eq
    exact (hz i hi).1.symm.trans ((congrArg key eq).trans (hz j hj).1)
  calc
    _ = ∑ i ∈ A, v i := (sum_subset (filter_subset _ _) fun i hi hn =>
      by_contra fun h' => hn (mem_filter.mpr ⟨hi,h'⟩)).symm
    _ ≤ ∑ i ∈ A, term g s (z i) := by
      apply sum_le_sum
      intro i hi
      rw [term,ite_eq_right (hz i hi).2.1]
      exact (hz i hi).2.2
    _ = ∑ n ∈ A.image z, term g s n := (sum_image hinj).symm
    _ ≤ D g s := (term_sum g hs).sum_le_tsum _ fun n _ => term_nn g s n

theorem D_rescale (hs : 1 < s) (_ha : 0 < a) (u g : ℕ → ℂ) (key : ℕ → ℕ)
    (h : ∀ b, 0 < b → u b ≠ 0 → ∃ v, 0 < v ∧ v ≤ a*b ∧ g v ≠ 0 ∧ key v = b) :
    wt s a * D u s ≤ D g s := by
  rw [D,← tsum_mul_left]
  apply ((term_sum u hs).mul_left _).tsum_le_of_sum_le
  intro F
  apply coded hs F _ key
  intro i _ hi
  have pos : 0 < i := Nat.pos_of_ne_zero fun eq => hi (by simp [eq,term,wt_zero hs])
  have nz : u i ≠ 0 := fun eq => hi (by simp [term,eq])
  obtain ⟨v,h₁,h₂,h₃,h₄⟩ := h i pos nz
  refine ⟨v,h₄,h₃,?_⟩
  rw [term,ite_eq_right nz,← wt_mul]
  exact wt_anti hs h₁ h₂

theorem scale_output (hs : 1 < s) (ha : 0 < a) (g : ℕ → ℂ) :
    wt s a * D (fun n => g (a*n)) s ≤ D g s := by
  apply D_rescale hs ha _ _ (fun v => v / a)
  intro b hb he
  exact ⟨a*b,Nat.mul_pos ha hb,le_rfl,he,Nat.mul_div_cancel_left b ha⟩

theorem scale_input (hs : 1 < s) (ha : 0 < a) (g : ℕ → ℂ) :
    wt s a * D (grouped a g) s ≤ D g s :=
  D_rescale hs ha _ _ (shrink a) fun _ _ => grouped_witness g

end MobiusGap
