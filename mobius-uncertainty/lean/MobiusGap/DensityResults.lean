module
public import MobiusGap.Infimum
public import MobiusGap.Inverse
@[expose] public section

noncomputable section
open Finset Filter Real
open scoped Topology
namespace MobiusGap

/-! Theorem 7, including the existence and positivity conditions used
when interpreting the infimum and the ratio. -/

theorem normalizedDensity (hs : SannaDensity) (ν : AF)
    (hν : ν.IsMultiplicative) (hd : 0 < density ν) :
    0 < delta ν ∧
    Tendsto (fun x : ℝ => count (sqPart ν) x / x) atTop (𝓝 (delta ν)) ∧
    (∀ g : AF, admissible g →
      Tendsto (fun x : ℝ => count (ν*g : AF) x / x) atTop (𝓝 (density (ν*g)))) ∧
    (values ν).Nonempty ∧ BddBelow (values ν) := by
  exact ⟨delta_pos hs hν hd,(hs _ (sq_mult hν)).1,fun _ hg => (hs _ (hν.mul hg.1)).1,
    ⟨_,member ν 2⟩,⟨_,lower hs hν hd 2⟩⟩

theorem densityApproximation (hs : SannaDensity) (ν : AF)
    (hν : ν.IsMultiplicative) (hd : 0 < density ν) (T : ℕ) (ht : 2 ≤ T) :
    (∀ p : ℕ, p.Prime → p ≤ T →
      1 ≤ minimum ν p (depth T p) ∧
      IsLeast (localCost ν p (depth T p) '' {x | x 0 = 1}) (minimum ν p (depth T p))) ∧
    1 ≤ approxBest ν T ∧ approxBest ν T ≤ best ν / delta ν ∧
    best ν / delta ν ≤ exp (4/(T:ℝ)) * approxBest ν T := by
  exact ⟨fun p hp h => ⟨minimum_ge hν (depth_ge hp h) p,least_min _ _ _⟩,
    approx_ge hν T,best_lower hs hν hd T,best_upper hs hν hd (by omega)⟩

theorem densityLimit (hs : SannaDensity) (ν : AF)
    (hν : ν.IsMultiplicative) (hd : 0 < density ν) :
    Tendsto (approxBest ν) atTop (𝓝 (best ν / delta ν)) ∧
    best ν = delta ν * limUnder atTop (approxBest ν) := by
  have he := best_limit hs hν hd
  exact ⟨he,by rw [he.limUnder_eq,mul_div_cancel₀ _ (delta_pos hs hν hd).ne']⟩

theorem inverseInvariant (hs : SannaDensity) (ν : AF)
    (hν : ν.IsMultiplicative) (hd : 0 < density ν) :
    (∃ μ : AF, ν*μ = 1) ∧
    ∀ μ : AF, ν*μ = 1 → μ.IsMultiplicative ∧ 0 < density μ ∧
      delta ν = delta μ ∧ approxBest ν = approxBest μ ∧ best ν = best μ := by
  constructor
  · have hu : IsUnit ν := ArithmeticFunction.isUnit_iff_isUnit_apply_one.mpr (by rw [hν.1]; simp)
    exact ⟨↑hu.unit⁻¹,hu.mul_val_inv⟩
  intro μ hi
  have hm := inverse_mult hν hi
  have hd' := density_pos_transfer hs hν hm (fun _ hp => by rw [inverse_prime hν hi hp,neg_eq_zero]) hd
  have he : densityProd (sqPart ν) = densityProd (sqPart μ) := by
    funext N
    apply prod_congr rfl
    intro p hp
    have hl := (Nat.mem_primesBelow.mp hp).2
    rw [sq_mass hν hl,sq_mass hm hl,baseMass,baseMass,inverse_prime hν hi hl]
    simp
  have he' := (hs _ (sq_mult hν)).2.1
  rw [he] at he'
  have ha : delta ν = delta μ := tendsto_nhds_unique he' (hs _ (sq_mult hm)).2.1
  have hb := inverse_approx hν hi
  refine ⟨hm,hd',ha,hb,?_⟩
  rw [(densityLimit hs ν hν hd).2,(densityLimit hs μ hm hd').2,ha,hb]

end MobiusGap
