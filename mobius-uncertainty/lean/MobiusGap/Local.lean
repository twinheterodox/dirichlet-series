module
public import MobiusGap.Mean
@[expose] public section

noncomputable section
open Finset Filter Real
open scoped Topology
namespace MobiusGap

/-! The finite local optimization in Theorem 7. A sequence supplies the
coordinates through h. Coordinates above h do not affect the objective. -/

def short (p h : ℕ) (x : ℕ → ℂ) := ∑ i ∈ range (h+1), atPower p x i

def action (ν : AF) (p : ℕ) (x : ℕ → ℂ) (j : ℕ) :=
  ∑ i ∈ range (j+1), ν (p^(j-i)) * x i

def baseMass (ν : AF) (p : ℕ) := if ν p = 0 then (1:ℝ) else 1+r p

def localCost (ν : AF) (p h : ℕ) (x : ℕ → ℂ) :=
  short p h x * short p h (action ν p x) / baseMass ν p

def minimum (ν : AF) (p h : ℕ) := sInf (localCost ν p h '' {x | x 0 = 1})

def depth (T p : ℕ) := ⌊2 * log T / log p⌋₊

def approxBest (ν : AF) (T : ℕ) :=
  ∏ p ∈ (T+1).primesBelow, minimum ν p (depth T p)

variable {ν g : AF} {p h j : ℕ} {x y : ℕ → ℂ}

theorem action_powers (ν g : AF) (hp : p.Prime) :
    action ν p (powers g p) = powers (ν*g) p :=
  funext fun j => (convolution_pow ν g hp j).symm

theorem action_zero (hν : ν.IsMultiplicative) (hx : x 0 = 1) (p : ℕ) :
    action ν p x 0 = 1 := by simp [action,hx,hν.1]

theorem cost_congr (he : ∀ i, i ≤ h → x i = y i) (ν : AF) (p : ℕ) :
    localCost ν p h x = localCost ν p h y := by
  have hs : ∀ u v : ℕ → ℂ, (∀ i, i ≤ h → u i = v i) → short p h u = short p h v := by
    intro u v huv
    apply sum_congr rfl
    intro i hi
    simp [atPower,huv i (Nat.le_of_lt_succ (mem_range.mp hi))]
  have ha : short p h (action ν p x) = short p h (action ν p y) := by
    apply hs
    intro j hj
    apply sum_congr rfl
    intro i hi
    rw [he i ((Nat.le_of_lt_succ (mem_range.mp hi)).trans hj)]
  rw [localCost,localCost,ha,hs x y he]

theorem finite_values (ν : AF) (p h : ℕ) :
    (localCost ν p h '' {x | x 0 = 1}).Finite := by
  let s := (range (h+1)).powerset
  let v (d : Finset ℕ) := ∑ i ∈ d, r p ^ i
  let w (e : Finset ℕ × Finset ℕ) := v e.1 * v e.2 / baseMass ν p
  let key (x : ℕ → ℂ) := (range (h+1)).filter fun i => x i ≠ 0
  apply ((s ×ˢ s).finite_toSet.image w).subset
  rintro _ ⟨x,_,rfl⟩
  have hk (z) : key z ∈ s := mem_powerset.mpr (filter_subset _ _)
  have hv (z) : v (key z) = short p h z := by
    simp [v,key,sum_filter,short,atPower,ite_not]
  exact ⟨(key x,key (action ν p x)),mem_product.mpr ⟨hk _,hk _⟩,by simp [w,localCost,hv]⟩

theorem least_min (ν : AF) (p h : ℕ) :
    IsLeast (localCost ν p h '' {x | x 0 = 1}) (minimum ν p h) := by
  have hn : (localCost ν p h '' {x | x 0 = 1}).Nonempty := ⟨_,fun _ => 1,rfl,rfl⟩
  obtain ⟨b,hb,hl⟩ := Set.exists_min_image _ id (finite_values ν p h) hn
  have he : IsLeast (localCost ν p h '' {x | x 0 = 1}) b := ⟨hb,fun _ hz => hl _ hz⟩
  rwa [minimum,he.csInf_eq]

theorem min_le (ν : AF) (p h : ℕ) (hx : x 0 = 1) :
    minimum ν p h ≤ localCost ν p h x := (least_min ν p h).2 ⟨x,hx,rfl⟩

end MobiusGap
