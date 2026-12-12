module

public import AsymptoticBeta.Reduction

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Finset Real

/-- Choose the first order for the rank lemma, with slack for every
permissible enlargement of the leading principal minor. -/
theorem choose_window {s h : ℕ} {C H L : ℝ} (hC : H < C)
    (hH : 64*(1+(h:ℝ)) ≤ H) (hs : H+2*C+100 < s) :
    ∃ k M : ℕ, 0 < k ∧ 0 < M ∧ L ≤ ↑(2*k:ℕ) ∧
      C*↑(2*k:ℕ) ≤ 2*(M:ℝ) ∧
      2*((M+s+h:ℕ):ℝ) ≤ 2*C*↑(2*k:ℕ) ∧
      2*k*h + (M+s+h+M) + 1 ≤ 2*k*s := by
  have hc : 1 < C := by linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (max L ((s:ℝ)+h+1))
  have hp : 0 < k := by
    have : (0:ℝ) < k := lt_trans (lt_of_lt_of_le (by positivity) (le_max_right ..)) hk
    exact_mod_cast this
  let n := 2*k
  let M := ⌈C*n/2⌉₊
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by unfold n;omega)
  have hl : C*n ≤ 2*(M:ℝ) := by linarith [Nat.le_ceil (C*n/2)]
  have hu : (M:ℝ) < C*n/2+1 := Nat.ceil_lt_add_one (by
    have : 0 < C := by linarith
    positivity)
  have hm : 2*((M+s+h:ℕ):ℝ) ≤ 2*C*n := by
    push_cast
    have h1 : (s:ℝ)+h+1 < k := (le_max_right ..).trans_lt hk
    have h2 : (n:ℝ) = 2*k := by simp [n]
    nlinarith [mul_le_mul_of_nonneg_right hc.le (by positivity : (0:ℝ) ≤ n)]
  refine ⟨k,M,hp,?_,?_,hl,hm,?_⟩
  · have : (0:ℝ) < M := by nlinarith
    exact_mod_cast this
  · apply (le_max_left ..).trans hk.le |>.trans
    exact_mod_cast (show k ≤ 2*k by omega)
  · have he : (n:ℝ)*h + (M+s+h+M:ℕ) + 1 ≤ (n:ℝ)*s := by
      push_cast at hm ⊢
      have h1 : (h:ℝ)+2*C+1 ≤ s := by linarith
      nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ n)]
    exact_mod_cast he

end AsymptoticBeta
