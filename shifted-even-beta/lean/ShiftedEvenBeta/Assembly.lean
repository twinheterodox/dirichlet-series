module

public import ShiftedEvenBeta.Criterion
public import ShiftedEvenBeta.DilationData

@[expose] public section

namespace ShiftedEvenBeta

open Filter Polynomial BetaCommon
open scoped Topology

noncomputable def lifted {J : ℕ} (z : Fin (J+1) → ℤ) (n : ℕ) : Polynomial ℚ :=
  (homogeneousMultiplier J z n).map (Int.castRingHom ℚ)

/-- The finite interpolation problem at n = 1. -/
def SeedConstruction : Prop :=
  ∀ {m k a : ℕ}, Odd m → Even a → 5 * (m * oddTotientSum (k+1)) < a →
    ∃ J : ℕ, 2*J ≤ weightDegree (k+1) m ∧ ∃ z : Fin (J+1) → ℤ,
      ∀ c, IsPoleExpansion (k+1) m a 1 (lifted z 1) c →
        (∀ b : Fin k, rowConstant m (oddBase b.castSucc) c = 0) ∧
        rowConstant m (oddBase (Fin.last k)) c ≠ 0

/-- The analytic estimate only requires a bound on finite partial sums.
Their convergence, including the case m = 1, is proved separately. -/
def GridDecay : Prop :=
  ∀ {m B a b J : ℕ} {u e : ℝ}, Odd m → 0 < B → Even a → 5 * (m * oddTotientSum B) < a →
    0 < u → Real.exp 1 < e → saddle m B a u < 1 →
    rate m B a (normalizer B) e u < 1 → Odd b → b ≤ 2*B-1 →
    2*J ≤ weightDegree B m → ∀ z : Fin (J+1) → ℤ,
    ∃ g : ℕ → ℝ, Tendsto g atTop (𝓝 0) ∧ ∀ᶠ n in atTop, Odd n → ∀ c,
      IsPoleExpansion B m a n (lifted z n) c → ∀ N : ℕ,
      |(clearing (a+m-1) n : ℝ) * ∑ l ∈ Finset.range N, gridTerm m b c l| ≤ g n

theorem oddBase_odd {k : ℕ} (b : Fin (k+1)) : Odd (oddBase b) := ⟨b.val, rfl⟩

theorem oddBase_le {k : ℕ} (b : Fin (k+1)) : oddBase b ≤ 2*(k+1)-1 := by
  unfold oddBase
  omega

theorem forms_of_seed_and_decay (seed : SeedConstruction) (decay : GridDecay) :
    FormsConstruction := by
  intro m B a u e hm hB ha hdeg hu he hf hU
  cases B with
  | zero => omega
  | succ k =>
    obtain ⟨J, hJ, z, hz⟩ := seed hm ha hdeg
    have hE := hJ.trans_lt (weightDegree_lt hdeg)
    have hex (n : ℕ) : ∃ c, IsPoleExpansion (k+1) m a n (lifted z n) c :=
      exists_poleExpansion hdeg _ (natDegree_map_le.trans
        ((homogeneousMultiplier_natDegree J z n).trans hJ))
    choose A hA using hex
    obtain ⟨hs₀, hs₁⟩ := hz _ (hA 1)
    let P := 2*(2*(k+1)-1)+1
    have data (p : ℕ) [Fact p.Prime] (hp : P ≤ p) (hmod : p ≡ 1 [MOD modulus (k+1)]) :
        ∃ v, DilationData p a (2*J) (A p) (A 1) v := by
      unfold P at hp
      exact dilation_data hB hm hdeg (by omega) (by omega) hmod z hE (hA p) (hA 1)
    refine ⟨{ q := fun n b ↦ rowConstant m (oddBase b) (A n)
              rho := fun n j ↦ rho m (A n) (2*j)
              δ := clearing (a+m-1)
              tau := a-2*J+(m-1)
              cutoff := P
              modulus := modulus (k+1)
              modulus_ne := by unfold modulus; positivity
              δ_pos := fun n _ ↦ clearing_pos _ n
              q_integral := fun n _ b ↦ rowConstant_integral hm (oddBase_odd b) (oddBase_le b) hdeg (hA n)
              rho_integral := fun n _ _ hi ↦ rho_integral hm hdeg (hA n) hi
              seed_zero := hs₀, seed_ne := hs₁, small := ?_, prime_q := ?_, prime_rho := ?_ }⟩
    · intro b
      obtain ⟨g, hg, hg'⟩ := decay hm hB ha hdeg hu he hf hU (oddBase_odd b) (oddBase_le b) hJ z
      apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ (tendsto_inf_left hg)
      apply eventually_inf_principal.mpr
      filter_upwards [hg'] with n hn ho
      have hw (t : ℚ) : (lifted z n).eval (-2*(n:ℚ)-t) = (lifted z n).eval t := by
        rw [lifted, eval_map, eval_map, homogeneousMultiplier_reflect]
      have ht := tendsto_gridTerm hB hm ho (oddBase_odd b) hw (hA n)
      exact le_of_tendsto ((ht.const_mul (clearing (a+m-1) n : ℝ)).abs)
        (Eventually.of_forall (hn ho _ (hA n)))
    · intro p _ hp hmod
      obtain ⟨v, hv⟩ := data p hp hmod
      refine ⟨(v : ℚ_[p]), hv.unit, ?_⟩
      intro b
      unfold P at hp
      have hmod' : p ≡ 1 [MOD 4] := hmod.of_dvd (dvd_mul_right _ _)
      have hh := hv.row hE.le m (b := oddBase b) (by omega) (by have := oddBase_le b; omega) hmod'
      simpa only [localNorm, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast] using hh
    · intro p _ hp hmod i _
      obtain ⟨v, hv⟩ := data p hp hmod
      simpa only [localNorm, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast] using
        hv.rho_small hE.le hm.pos (2*i)

end ShiftedEvenBeta
