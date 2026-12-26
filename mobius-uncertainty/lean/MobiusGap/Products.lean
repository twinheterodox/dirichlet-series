module
public import MobiusGap.Mean
public import MobiusGap.Zeta
@[expose] public section

/-! The two extremal assignments of an initial segment of primes. -/
noncomputable section
open Finset Filter Real
open scoped Topology
namespace MobiusGap

def normalize (δ : ℝ) (N : ℕ) := ∏ p ∈ N.primesBelow, (1-r p)^δ
def plus (N : ℕ) := ∏ p ∈ N.primesBelow, (1+r p)
def square (N : ℕ) := ∏ p ∈ N.primesBelow, (1-r p^2)

variable {α β : ℝ}

theorem normalize_pos (δ : ℝ) (N : ℕ) : 0 < normalize δ N :=
  prod_pos fun _ hp => rpow_pos_of_pos
    (sub_pos.mpr (r_lt (Nat.mem_primesBelow.mp hp).2)) _

theorem plus_pos (N : ℕ) : 0 < plus N :=
  prod_pos fun _ hp => add_pos one_pos (r_pos (Nat.mem_primesBelow.mp hp).2)

theorem square_eq (hab : α + β = 1) (N : ℕ) :
    square N = normalize α N * plus N * normalize β N := by
  rw [normalize,normalize,plus,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have h := sub_pos.mpr (r_lt (Nat.mem_primesBelow.mp hp).2)
  rw [mul_right_comm,← rpow_add h,hab,rpow_one]
  ring

theorem square_pos (N : ℕ) : 0 < square N := by
  rw [square_eq (show (0:ℝ)+1=1 by norm_num)]
  exact mul_pos (mul_pos (normalize_pos _ _) (plus_pos _)) (normalize_pos _ _)

theorem square_lim : Tendsto square atTop (𝓝 (6/π^2)) := by
  have h := (euler (by norm_num : (1:ℝ) < 2)).inv₀
    (show ζr 2 ≠ 0 by rw [zeta_two]; positivity)
  have e : ∀ n, wt 2 n = r n ^ 2 := by
    intro n
    simp [wt,r,inv_pow]
  unfold square
  simpa [zeta_two,prod_inv_distrib,e] using h

theorem reciprocals : Tendsto (fun N : ℕ => ∑ p ∈ N.primesBelow, r p) atTop atTop := by
  have h := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n =>
    Set.indicator_nonneg (fun p _ => by positivity) n)).mp not_summable_one_div_on_primes
  simpa [Nat.primesBelow,r,sum_filter,Set.indicator,one_div] using h

theorem normalize_lim (ha : 0 < α) : Tendsto (normalize α) atTop (𝓝 0) := by
  have h := tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (reciprocals.const_mul_atTop ha))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
  · exact fun N => (normalize_pos _ N).le
  intro N
  simp only [Function.comp_apply,normalize,mul_sum,← sum_neg_distrib,exp_sum]
  apply Finset.prod_le_prod₀
  · exact fun p hp => (rpow_pos_of_pos (sub_pos.mpr (r_lt (Nat.mem_primesBelow.mp hp).2)) _).le
  intro p hp
  have he : 1-r p ≤ exp (-r p) := by linarith [add_one_le_exp (-r p)]
  have hl := Real.rpow_le_rpow (sub_nonneg.mpr (r_lt (Nat.mem_primesBelow.mp hp).2).le) he ha.le
  rwa [← exp_mul,neg_mul,mul_comm] at hl

theorem maximal_lim (hb : 0 < β) (hab : α + β = 1) :
    Tendsto (fun N => normalize α N * plus N) atTop atTop := by
  rw [tendsto_atTop]
  intro C
  have hl := (normalize_lim hb).const_mul C
  rw [mul_zero] at hl
  filter_upwards [hl.eventually_lt square_lim (by positivity)] with N hN
  change C * normalize β N < square N at hN
  rw [square_eq hab] at hN
  exact (lt_of_mul_lt_mul_right hN (normalize_pos _ _).le).le

end MobiusGap
