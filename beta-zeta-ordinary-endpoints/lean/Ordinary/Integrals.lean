module

public import Ordinary.Path

@[expose] public noncomputable section
namespace Ordinary
open Complex Finset

def pureWord (j : ℕ) := List.replicate j true
def mixedWord (n : ℕ) := pureWord n ++ [false]

def moment (m j : ℕ) (t : ℝ) : ℂ := liftPath m t ^ j / j.factorial

theorem moment_cont (m j) : Continuous (moment m j) :=
  ((lift_smooth m).continuous.pow j).div_const _

@[simp] theorem moment_zero (m t) : moment m 0 t = 1 := by simp [moment]

@[simp] theorem moment_start (m j) : moment m (j+1) 0 = 0 := by simp [moment]

theorem moment_deriv (m j t) :
    HasDerivAt (moment m (j+1)) (form (path m) true t * moment m j t) t := by
  unfold moment
  convert! ((lift_deriv m t).pow (j+1)).div_const (↑(j+1).factorial) using 1
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.add_sub_cancel]
  field_simp

theorem integrate_step {m a l} {f g : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Icc 0 1)) (hg : ContinuousOn g (Set.Icc 0 1))
    (hd : ∀ t ∈ Set.Ioo (0:ℝ) 1, HasDerivAt f (form (path m) a t * g t) t)
    (hz : f 0 = 0) (h : ∀ t ∈ Set.Icc (0:ℝ) 1, integral (path m) l t = g t)
    {t} (ht : t ∈ Set.Icc (0:ℝ) 1) : integral (path m) (a :: l) t = f t := by
  have hs : Set.Icc 0 t ⊆ Set.Icc (0:ℝ) 1 := Set.Icc_subset_Icc le_rfl ht.2
  rw [integral]
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hf.mono hs)
    (fun x hx => hd x ⟨hx.1,hx.2.trans_le ht.2⟩)
    (((form_cont m a).mul hg).mono (by rw [Set.uIcc_of_le ht.1];exact hs)).intervalIntegrable
  rw [hz,sub_zero] at e
  refine (intervalIntegral.integral_congr ?_).trans e
  intro x hx
  rw [Set.uIcc_of_le ht.1] at hx
  simp only [h x (hs hx)]

theorem pure_integral (m j) {t} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    integral (path m) (pureWord j) t = moment m j t := by
  induction j generalizing t with
  | zero => simp [pureWord,integral]
  | succ j ih =>
    rw [show pureWord (j+1) = true :: pureWord j by simp [pureWord,List.replicate_succ]]
    exact integrate_step (moment_cont _ _).continuousOn (moment_cont m j).continuousOn
      (fun t _ => moment_deriv m j t) (moment_start m j) (fun _ h => ih h) ht

def correction (m n : ℕ) (t : ℝ) : ℂ :=
  ∑ j ∈ range (n+1), polylog (n-j) (-1) * moment m j t

theorem correction_cont (m n) : Continuous (correction m n) :=
  continuous_finsetSum _ (fun j _ => continuous_const.mul (moment_cont m j))

@[simp] theorem correction_start (m n) : correction m n 0 = polylog n (-1) := by
  rw [correction,sum_range_succ']
  simp

theorem correction_deriv (m n t) :
    HasDerivAt (correction m (n+1)) (form (path m) true t * correction m n t) t := by
  have he : correction m (n+1) = fun s =>
      (∑ j ∈ range (n+1), polylog (n-j) (-1) * moment m (j+1) s) + polylog (n+1) (-1) := by
    funext s
    rw [correction,sum_range_succ']
    simp
  rw [he,correction,mul_sum]
  apply HasDerivAt.add_const
  apply HasDerivAt.fun_sum
  intro j _
  rw [mul_left_comm]
  exact (moment_deriv m j t).const_mul _

theorem mixed_integral (m n) {t} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    integral (path m) (mixedWord n) t = polylog n (path m t) - correction m n t := by
  induction n generalizing t with
  | zero =>
    change integral (path m) (false :: []) t = _
    apply integrate_step (f:=fun s => polylog 0 (path m s) - correction m 0 s)
      (g:=fun _ => 1) ((poly_along m 0).sub (correction_cont m 0).continuousOn)
      continuousOn_const _ _ (fun _ _ => rfl) ht
    · intro s hs
      simpa [correction] using! (head_deriv m (Set.Ioo_subset_Icc_self hs)).sub_const
        (polylog 0 (-1))
    · simp
  | succ n ih =>
    rw [show mixedWord (n+1) = true :: mixedWord n by
      simp [mixedWord,pureWord,List.replicate_succ]]
    refine integrate_step (f:=fun s => polylog (n+1) (path m s) - correction m (n+1) s)
      ((poly_along m _).sub (correction_cont m _).continuousOn)
      ((poly_along m n).sub (correction_cont m n).continuousOn)
      (fun s hs => ?_) (by simp) (fun _ h => ih h) ht
    simp only [Pi.sub_apply,mul_sub]
    exact (later_deriv m n hs).sub (correction_deriv m n s)

end Ordinary
