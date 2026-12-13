module

/- Adapted from beta-4-22-irrationality, Beta22/Rank/PearsonAssembly.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Rank.PearsonOutline

@[expose] public section

noncomputable section

namespace Beta38.Rank

open Polynomial

theorem pearsonRel_of (h1 : CPartPearsonAllProp) (h2 : RPartPearsonProp) : PearsonRelProp := by
  intro n hn j hj
  refine ⟨h2 ℝ n hn (X ^ j) (by simpa using hj), ?_⟩
  intro k hk
  exact h1 ℝ n hn k (Finset.mem_Icc.mp hk).1 (X ^ j)

theorem complex_linearIndependent_of_real {ι κ : Type*} [Fintype ι] (v : ι → κ → ℝ)
    (hv : LinearIndependent ℝ v) :
    LinearIndependent ℂ (fun i j => ((v i j : ℝ) : ℂ)) := by
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro g hg i
  have hre : ∑ i, (g i).re • v i = 0 := by
    funext j
    have h := congrFun hg j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h ⊢
    have h' := congrArg Complex.re h
    simpa [Complex.re_sum, Complex.mul_re] using h'
  have him : ∑ i, (g i).im • v i = 0 := by
    funext j
    have h := congrFun hg j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h ⊢
    have h' := congrArg Complex.im h
    simpa [Complex.im_sum, Complex.mul_im] using h'
  apply Complex.ext
  · simpa using hv _ hre i
  · simpa using hv _ him i

def liftedMap (V : Submodule ℂ (ℂ[X] →ₗ[ℂ] ℂ)) : V →ₗ[ℂ] (Fin 20 → ℂ) where
  toFun U j := U.val (X * expand ℂ 2 (X ^ j.val))
  map_add' U W := by ext j; simp
  map_smul' c U := by ext j; simp

theorem classify_of (hI : IndepProp) (h3 : CPartFinitePearsonProp) (h4 : ComplexifyProp)
    (h5 : FinitePearsonComplexDimProp) : ClassifyProp := by
  intro n hn U hU
  obtain ⟨V, f, hf, hV⟩ := h5 n hn
  have : FiniteDimensional ℂ V := FiniteDimensional.of_injective f hf
  let v : Fin 17 → Fin 20 → ℝ := fun i => initialMoments (physL (cPart n (i.val + 3) : ℝ[X] →ₗ[ℝ] ℝ))
  have hvR : LinearIndependent ℝ v := by
    have h := (hI n hn).comp Fin.succ (Fin.succ_injective _)
    convert h using 1
    funext i
    simp [pieceVectors, v]
  let vc : Fin 17 → Fin 20 → ℂ := fun i j => ((v i j : ℝ) : ℂ)
  have hvc : LinearIndependent ℂ vc := complex_linearIndependent_of_real v hvR
  let R := liftedMap V
  -- each complexified β piece is in the range of the restriction
  have hmem : ∀ i, vc i ∈ LinearMap.range R := by
    intro i
    obtain ⟨Ui, hUi, hlift⟩ := h3 n hn (i.val + 3) (by omega)
    obtain ⟨Uc, hUc, hcl⟩ := h4 n Ui hUi
    refine ⟨⟨Uc, hV Uc hUc⟩, ?_⟩
    funext j
    have h := hcl j
    simp only [liftedInitialMoments] at h
    simp only [R, liftedMap, LinearMap.coe_mk, AddHom.coe_mk, vc, v]
    rw [h, ← hlift]
    rfl
  have hle : Submodule.span ℂ (Set.range vc) ≤ LinearMap.range R := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hmem i
  have hspan : Module.finrank ℂ (Submodule.span ℂ (Set.range vc)) = 17 := by
    simpa using finrank_span_eq_card hvc
  have hrange : Module.finrank ℂ (LinearMap.range R) ≤ 17 := by
    calc Module.finrank ℂ (LinearMap.range R) ≤ Module.finrank ℂ V := LinearMap.finrank_range_le R
      _ ≤ Module.finrank ℂ (Fin 17 → ℂ) := LinearMap.finrank_le_finrank_of_injective hf
      _ = 17 := by simp
  have heq : Submodule.span ℂ (Set.range vc) = LinearMap.range R :=
    Submodule.eq_of_le_of_finrank_le hle (by omega)
  -- the complexified restriction of `U` is in the range, hence in the span
  obtain ⟨Uc, hUc, hcl⟩ := h4 n U hU
  have hw : (fun j => ((liftedInitialMoments U j : ℝ) : ℂ)) ∈ LinearMap.range R := by
    refine ⟨⟨Uc, hV Uc hUc⟩, ?_⟩
    funext j
    rw [← hcl j]
    rfl
  rw [← heq] at hw
  obtain ⟨γ, hγ⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hw
  refine ⟨fun i => (γ i).re, ?_⟩
  funext j
  have h := congrArg Complex.re (congrFun hγ j)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, vc] at h
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← h]

end Beta38.Rank
