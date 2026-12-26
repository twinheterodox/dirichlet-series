module
public import MobiusGap.Local
@[expose] public section

noncomputable section
open Finset Filter Real
open scoped Topology
namespace MobiusGap

variable {ν : AF} {p h : ℕ} {x : ℕ → ℂ}

theorem base_ge (ν : AF) (p : ℕ) : 1 ≤ baseMass ν p := by
  unfold baseMass
  split
  · exact le_rfl
  exact le_add_of_nonneg_right (inv_nonneg.mpr (by positivity))

theorem base_pos (ν : AF) (p : ℕ) : 0 < baseMass ν p := one_pos.trans_le (base_ge _ _)

theorem atPower_nonneg (p : ℕ) (x : ℕ → ℂ) (i : ℕ) : 0 ≤ atPower p x i := by
  unfold atPower r
  split <;> positivity

theorem short_mono (p : ℕ) (x : ℕ → ℂ) : Monotone (fun h => short p h x) := by
  intro h k hl
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega : h+1 ≤ k+1))
    fun i _ _ => atPower_nonneg p x i

theorem short_ge (hx : x 0 = 1) (p h : ℕ) : 1 ≤ short p h x := by
  have he : short p 0 x = 1 := by simp [short,atPower,hx]
  exact he.symm.le.trans (short_mono p x (Nat.zero_le _))

theorem short_one (hx : x 0 = 1) (p : ℕ) :
    short p 1 x = if x 1 = 0 then 1 else 1+r p := by
  by_cases h : x 1 = 0 <;> simp [short,atPower,hx,h,sum_range_succ]

theorem short_le_mass (hp : p.Prime) (h : ℕ) (x : ℕ → ℂ) :
    short p h x ≤ localMass p x :=
  (power_sum hp x).sum_le_tsum _ (fun i _ => atPower_nonneg p x i)

theorem mass_ge (hp : p.Prime) (hx : x 0 = 1) : 1 ≤ localMass p x :=
  (short_ge hx p 0).trans (short_le_mass hp 0 x)

theorem cost_ge (hν : ν.IsMultiplicative) (hh : 1 ≤ h) (hx : x 0 = 1) (p : ℕ) :
    1 ≤ localCost ν p h x := by
  rw [localCost,one_le_div (base_pos ν p)]
  have hy := action_zero hν hx p
  have hl := short_ge hx p h
  have hr := short_ge hy p h
  by_cases he : x 1 = 0
  · have he' : action ν p x 1 = ν p := by simp [action,hx,he,sum_range_succ]
    refine le_trans ?_ (le_mul_of_one_le_left (one_pos.le.trans hr) hl)
    refine le_trans ?_ (short_mono p _ hh)
    dsimp only
    rw [short_one hy,he',baseMass]
  refine le_trans ?_ (le_mul_of_one_le_right (one_pos.le.trans hl) hr)
  refine le_trans ?_ (short_mono p _ hh)
  dsimp only
  rw [short_one hx,ite_eq_right he,baseMass]
  split
  · exact le_add_of_nonneg_right (inv_nonneg.mpr (by positivity))
  exact le_rfl

theorem minimum_ge (hν : ν.IsMultiplicative) (hh : 1 ≤ h) (p : ℕ) :
    1 ≤ minimum ν p h := by
  obtain ⟨x,hx,he⟩ := (least_min ν p h).1
  rw [← he]
  exact cost_ge hν hh hx p

def ratio (ν g : AF) (p : ℕ) :=
  localMass p (powers g p) * localMass p (powers (ν*g) p) / baseMass ν p

theorem min_ratio (ν : AF) {g : AF} (hg : g.IsMultiplicative) (hp : p.Prime) (h : ℕ) :
    minimum ν p h ≤ ratio ν g p := by
  have he (u : AF) : 0 ≤ short p h (powers u p) := sum_nonneg fun i _ => atPower_nonneg _ _ i
  have hx : powers g p 0 = 1 := by simp [powers,hg.1]
  refine le_trans (min_le ν p h hx) ?_
  rw [localCost,ratio,action_powers _ _ hp]
  exact div_le_div_of_nonneg_right
    (mul_le_mul (short_le_mass hp _ _) (short_le_mass hp _ _) (he _) ((he _).trans
      (short_le_mass hp _ _))) (base_pos _ _).le

end MobiusGap
