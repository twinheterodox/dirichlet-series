module
public import MobiusGap.Candidate
@[expose] public section

noncomputable section
open Finset Filter Real
open scoped Topology
namespace MobiusGap

variable {ν g : AF} {p T : ℕ}

theorem ratio_ge (hν : ν.IsMultiplicative) (hg : g.IsMultiplicative) (hp : p.Prime) :
    1 ≤ ratio ν g p := (minimum_ge hν le_rfl p).trans (min_ratio _ hg hp 1)

theorem small_prime (hν : ν.IsMultiplicative) (hp : p.Prime) (ht : p ≤ T) :
    ratio ν (candidate ν T) p ≤ minimum ν p (depth T p) * exp (2/(T:ℝ)^2) := by
  let g := candidate ν T
  have hx : ∀ i, depth T p < i → powers g p i = 0 := by
    intro i hi
    rw [candidate_eq ν _ hp]
    simp [vector,hi.not_ge,show i ≠ 0 by omega]
  have hy : powers (ν*g) p 0 = 1 := by simp [powers,(hν.mul (candidate_mult ν T)).1,g]
  rw [ratio,← candidate_min ν hp ht,localCost,action_powers _ _ hp,mass_eq hp hx,
    div_mul_eq_mul_div,mul_assoc]
  apply div_le_div_of_nonneg_right _ (base_pos ν p).le
  exact mul_le_mul_of_nonneg_left (relative_error hp ht hy)
    (sum_nonneg fun i _ => atPower_nonneg _ _ i)

theorem large_prime (hν : ν.IsMultiplicative) (hp : p.Prime) (ht : T < p) :
    ratio ν (candidate ν T) p ≤ exp (2/(p:ℝ)^2) := by
  let g := candidate ν T
  have hx : ∀ i, 0 < i → powers g p i = 0 := by
    intro i hi
    rw [candidate_eq ν _ hp]
    simp [vector,ht.not_ge,hi.ne']
  have h0 : powers g p 0 = 1 := by simp [powers,g,(candidate_mult ν T).1]
  have he : localMass p (powers g p) = 1 := by
    rw [mass_eq hp hx]
    simp [short,atPower,h0]
  have hy : powers (ν*g) p 0 = 1 := by simp [powers,g,(hν.mul (candidate_mult ν T)).1]
  have h1 : powers (ν*g) p 1 = ν p := by
    rw [← action_powers _ _ hp]
    simp [action,sum_range_succ,hx 1 one_pos,h0]
  have hr := tail_error hp 1 (powers (ν*g) p)
  rw [short_one hy,h1,show 1+1=2 by rfl] at hr
  change localMass p (powers (ν*g) p) ≤ baseMass ν p + 2*r p^2 at hr
  rw [ratio,he,one_mul,div_le_iff₀ (base_pos _ _)]
  refine hr.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp _) (base_pos _ _).le))
  rw [add_mul,one_mul,add_comm _ (baseMass _ _),r,inv_pow,← div_eq_mul_inv]
  exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) (base_ge _ _))

end MobiusGap
