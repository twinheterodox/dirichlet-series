module
public import MobiusGap.LocalBound
@[expose] public section

noncomputable section
open Finset Filter Real
open scoped Topology
namespace MobiusGap

variable {p T h : ℕ} {x : ℕ → ℂ}

theorem depth_ge (hp : p.Prime) (hT : p ≤ T) : 1 ≤ depth T p := by
  have hl : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  have hl' : log p ≤ log T := log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hT)
  apply Nat.le_floor
  rw [Nat.cast_one,le_div_iff₀ hl]
  linarith

theorem depth_tail (hp : p.Prime) (hT : p ≤ T) :
    r p ^ (depth T p + 1) ≤ 1 / (T:ℝ)^2 := by
  have pp : (0:ℝ) < p := by exact_mod_cast hp.pos
  have pt : (0:ℝ) < T := by exact_mod_cast hp.pos.trans_le hT
  have hl : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  rw [r,inv_pow,one_div]
  rw [← one_div,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,log_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  exact ((div_lt_iff₀ hl).mp (Nat.lt_floor_add_one _)).le

theorem split_mass (hp : p.Prime) (h : ℕ) (x : ℕ → ℂ) :
    localMass p x = short p h x + ∑' i, atPower p x (i+(h+1)) :=
  ((power_sum hp x).sum_add_tsum_nat_add (h+1)).symm

theorem mass_eq (hp : p.Prime) (hx : ∀ i, h < i → x i = 0) :
    localMass p x = short p h x := by
  have hz : (fun i => atPower p x (i+(h+1))) = fun _ => 0 := by
    funext i
    simp [atPower,hx (i+(h+1)) (by omega)]
  rw [split_mass hp h,hz,tsum_zero,add_zero]

theorem tail_error (hp : p.Prime) (h : ℕ) (x : ℕ → ℂ) :
    localMass p x ≤ short p h x + 2*r p^(h+1) := by
  have hr := r_pos hp
  have hs := (summable_geometric_of_lt_one hr.le (r_lt hp)).mul_right (r p^(h+1))
  rw [split_mass hp h]
  apply add_le_add le_rfl
  refine le_trans (Summable.tsum_le_tsum (g := fun i => r p^i * r p^(h+1)) ?_
    ((summable_nat_add_iff (h+1)).mpr (power_sum hp x)) hs) ?_
  · intro i
    rw [atPower,pow_add]
    split
    · positivity
    · exact le_rfl
  rw [tsum_mul_right,tsum_geometric_of_lt_one hr.le (r_lt hp)]
  have hb : r p ≤ 1/2 := by
    rw [r,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp.two_le)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← one_div,div_le_iff₀ (sub_pos.mpr (r_lt hp))]
  linarith

theorem relative_error (hp : p.Prime) (hT : p ≤ T) (hx : x 0 = 1) :
    localMass p x ≤ short p (depth T p) x * exp (2/(T:ℝ)^2) := by
  refine le_trans (tail_error hp (depth T p) x) ?_
  have hh := short_ge hx p (depth T p)
  have hh' := one_pos.trans_le hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hh'.le)
  have h := depth_tail hp hT
  rw [mul_add,mul_one,add_comm _ (short _ _ _)]
  apply add_le_add le_rfl
  exact le_trans (by simpa only [← mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
    (le_mul_of_one_le_left (by positivity) hh)

end MobiusGap
