module

public import EvenBetaCounts.MidpointWeight

@[expose] public section

namespace EvenBetaCounts

open Complex Filter MeasureTheory Finset Polynomial
open scoped Topology

noncomputable section

theorem LineLimit.pos {f : ℝ → ℝ} {v : ℝ} (h : LineLimit f v)
    (hn : ∀ x, 0 ≤ f x) {y : ℝ} (hy : 0 < y) (hp : 0 < f y) : 0 < v := by
  let U := {x | 0 < f x} ∩ Set.Ioo 0 (y+1)
  have hU : IsOpen U := (isOpen_lt continuous_const h.continuous).inter isOpen_Ioo
  have hne : U.Nonempty := ⟨y, hp, hy, by linarith⟩
  have hsub : U ⊆ Function.support f ∩ Set.Ioc 0 (y+1) :=
    fun _ hx ↦ ⟨(show 0 < f _ from hx.1).ne', Set.Ioo_subset_Ioc_self hx.2⟩
  have hpos : 0 < ∫ x in (0 : ℝ)..y+1, f x := by
    rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall hn) (h.continuous.intervalIntegrable _ _)]
    exact ⟨by linarith, (hU.measure_pos volume hne).trans_le (measure_mono hsub)⟩
  refine hpos.trans_le (ge_of_tendsto h.tendsto ?_)
  filter_upwards [eventually_ge_atTop (y+1)] with T hT
  exact intervalIntegral.integral_mono_interval (by linarith : -T ≤ 0)
    (by linarith : 0 ≤ y+1) hT (Eventually.of_forall hn) (h.continuous.intervalIntegrable _ _)

variable {B r S : ℕ}

def gramRows (c : Fin B → Pole 1 → Fin S → ℚ) : Matrix (Fin B) (Fin B) ℚ :=
  fun i j ↦ rowConstant (i.val+1) (c j)

/-- The integral of the square of a nonzero combination has a strict sign.
Only symmetric finite intervals are needed to pass to the limit. -/
theorem gramRows_nondegenerate (c : Fin B → Pole 1 → Fin S → ℚ)
    (hc : ∀ j : Fin B, IsPoleExpansion B r S 1
      ((kernelMultiplier B (j.val+1) 1).map (Int.castRingHom ℚ)) (c j))
    (v : Fin B → ℝ) (hv : v ≠ 0) :
    (∑ i, ∑ j, v i * v j * (gramRows c i j : ℝ)) ≠ 0 := by
  let p := ∑ i, v i • kernelPoly B i
  have hli : LinearIndependent ℝ (kernelPoly B) := kernelNumerators_linearIndependent B
  have hp : p ≠ 0 := fun hz ↦ hv (funext ((Fintype.linearIndependent_iff.mp hli) v hz))
  obtain ⟨t, ht, hr⟩ := (Set.Ioi_infinite (0 : ℝ)).exists_notMem_finite (finite_setOfPred_isRoot hp)
  have ht' : 0 < t := ht
  have hr' : p.eval t ≠ 0 := hr
  let w := midpointWeight B r S
  have h : LineLimit (fun y ↦ w 1 * w y * (p.eval (y^2))^2)
      (w 1 * (2 * Real.pi) * ∑ i, ∑ j, v i * v j * (gramRows c i j : ℝ)) := by
    refine ((LineLimit.sum univ fun i _ ↦ LineLimit.sum univ fun j _ ↦
      (gram_lineLimit i j (hc j)).const_mul (v i * v j)).const_mul (w 1)).congr ?_ ?_
    · intro y
      have hev : p.eval (y^2) = ∑ i, v i * (kernelPoly B i).eval (y^2) := by
        change evalRingHom (y^2) (∑ i, v i • kernelPoly B i) = _
        simp only [map_sum, coe_evalRingHom, eval_smul, smul_eq_mul]
      rw [pow_two (p.eval (y^2)), hev, sum_mul_sum]
      simp only [mul_sum]
      refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
      dsimp [w]
      ring
    · simp only [mul_sum, gramRows]
      exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  have hpos := h.pos (fun y ↦ mul_nonneg (midpointWeight_nonneg B r S y) (sq_nonneg _))
    (Real.sqrt_pos.mpr ht') (by
      rw [Real.sq_sqrt ht'.le]
      exact mul_pos (midpointWeight_same_sign B r S (Real.sqrt_pos.mpr ht')) (sq_pos_of_ne_zero hr'))
  exact right_ne_zero_of_mul hpos.ne'

def seedCoefficients (B : ℕ) (z : Fin B → ℤ)
    (k : Fin ((kernelDistances B).card - 1 + 1)) : ℤ :=
  ∑ j, z j * (kernelNumerator B (j.val+1)).coeff k.val

theorem seedMultiplier_eq (B : ℕ) (z : Fin B → ℤ) (n : ℕ) :
    homogeneousMultiplier ((kernelDistances B).card - 1) (seedCoefficients B z) n =
      ∑ j, C (z j) * kernelMultiplier B (j.val+1) n := by
  simp only [kernelMultiplier, homogeneousMultiplier, seedCoefficients, sum_mul,
    map_sum, mul_sum, map_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ ?_
  ring

theorem seedExpansion {n : ℕ} (z : Fin B → ℤ) (c : Fin B → Pole n → Fin S → ℚ)
    (hc : ∀ j : Fin B, IsPoleExpansion B r S n
      ((kernelMultiplier B (j.val+1) n).map (Int.castRingHom ℚ)) (c j)) :
    IsPoleExpansion B r S n
      ((homogeneousMultiplier ((kernelDistances B).card - 1) (seedCoefficients B z) n).map
        (Int.castRingHom ℚ)) (fun i k ↦ ∑ j, (z j : ℚ) * c j i k) := by
  rw [seedMultiplier_eq]
  unfold IsPoleExpansion
  have he : weightedNumerator B r S n
      ((∑ j, C (z j) * kernelMultiplier B (j.val+1) n).map (Int.castRingHom ℚ)) =
      ∑ j, C (z j : ℚ) * weightedNumerator B r S n
        ((kernelMultiplier B (j.val+1) n).map (Int.castRingHom ℚ)) := by
    simp only [weightedNumerator, Polynomial.map_sum, Polynomial.map_mul, map_C,
      Int.coe_castRingHom, mul_sum, sum_mul]
    exact sum_congr rfl fun _ _ ↦ by ring
  unfold IsPoleExpansion at hc
  rw [he]
  simp only [hc, mul_sum, smul_eq_C_mul, map_sum, map_mul, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

theorem seed_rowConstant (z : Fin B → ℤ) (c : Fin B → Pole 1 → Fin S → ℚ)
    (i : Fin B) :
    rowConstant (i.val+1) (fun h k ↦ ∑ j, (z j : ℚ) * c j h k) =
      (gramRows c).mulVec (fun j ↦ (z j : ℚ)) i := by
  simp only [Matrix.mulVec, dotProduct, gramRows, rowConstant, packetConstant,
    mul_sum, sum_mul, neg_mul, sum_neg_distrib]
  apply congrArg Neg.neg
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun h _ ↦ ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun k _ ↦ ?_
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun _ _ ↦ ?_
  ring

/-- The homogeneous multiplier can be chosen integrally so that just the final
row constant survives at index one. The same vector defines the multiplier
for every later index. -/
theorem exists_homogeneous_seed {k r s : ℕ} (hr : 3 ≤ r)
    (hdeg : (2*r+4)*totientSum (k+1) < s+1) :
    ∃ z : Fin ((kernelDistances (k+1)).card - 1 + 1) → ℤ,
      ∀ c : Pole 1 → Fin (s+1) → ℚ, IsPoleExpansion (k+1) r (s+1) 1
        ((homogeneousMultiplier ((kernelDistances (k+1)).card - 1) z 1).map
          (Int.castRingHom ℚ)) c →
        (∀ i : Fin k, rowConstant (i.val+1) c = 0) ∧ rowConstant (k+1) c ≠ 0 := by
  classical
  have hm := kernelMultiplier_degree_margin (B := k+1) (Nat.succ_pos k) hr hdeg
  have hex (j : Fin (k+1)) : ∃ c : Pole 1 → Fin (s+1) → ℚ, IsPoleExpansion (k+1) r (s+1) 1
      ((kernelMultiplier (k+1) (j.val+1) 1).map (Int.castRingHom ℚ)) c :=
    exists_poleExpansion (Nat.succ_pos k) hdeg.le
      (show 2*((kernelDistances (k+1)).card-1)+1+1 < s+1 by omega) _
      (natDegree_map_le.trans (homogeneousMultiplier_natDegree _ _ _))
  choose d hd using hex
  obtain ⟨z, hz, hn⟩ := exists_integer_gram_seed (gramRows d) (gramRows_nondegenerate d hd)
  refine ⟨seedCoefficients (k+1) z, fun c hc ↦ ?_⟩
  rw [poleExpansion_unique hc (seedExpansion z d hd)]
  constructor
  · intro i
    exact (seed_rowConstant z d i.castSucc).trans (hz i)
  · exact fun h ↦ hn ((seed_rowConstant z d (Fin.last k)).symm.trans h)

end

end EvenBetaCounts
