module

public import EvenBeta.OrdinaryLocalFamily
public import EvenBeta.HomogeneousLocal

@[expose] public section

/-! The quadratic change of variable at the two ordinary points. The
factor `w` in the high coordinates cancels their diagonal derivative. -/

namespace EvenBeta

open PowerSeries

noncomputable def ordinarySubstitution (t : ℂ) (ht : t ^ 2 = -1) :
    PowerSeries ℚ →+* PowerSeries ℂ :=
  (substituteSquare t (-1) ht).toRingHom.comp (map (Rat.castHom ℂ))

@[simp] theorem ordinarySubstitution_X (t : ℂ) (ht : t ^ 2 = -1) :
    ordinarySubstitution t ht X = localW t ^ 2 + 1 := by
  change substituteSquare t (-1) ht (map (Rat.castHom ℂ) X) = _
  rw [map_X, substituteSquare_X]
  simp

@[simp] theorem ordinarySubstitution_C (t : ℂ) (ht : t ^ 2 = -1) (q : ℚ) :
    ordinarySubstitution t ht (C q) = C (q : ℂ) := by
  change substituteSquare t (-1) ht (map (Rat.castHom ℂ) (C q)) = _
  rw [map_C, substituteSquare_C]
  rfl

theorem derivative_ordinarySubstitution (t : ℂ) (ht : t ^ 2 = -1) (f : PowerSeries ℚ) :
    derivative (ordinarySubstitution t ht f) =
      ordinarySubstitution t ht (derivative f) * (2 * localW t) := by
  have he : derivative (map (Rat.castHom ℂ) f) = map (Rat.castHom ℂ) (derivative f) := by
    ext k
    simp [coeff_derivative]
  exact (derivative_substituteSquare t (-1) ht _).trans (by rw [he]; rfl)

@[simp] theorem constantCoeff_ordinarySubstitution (t : ℂ) (ht : t ^ 2 = -1) (f : PowerSeries ℚ) :
    constantCoeff (ordinarySubstitution t ht f) = ((constantCoeff (R := ℚ) f : ℚ) : ℂ) := by
  change constantCoeff (substituteSquare t (-1) ht (map (Rat.castHom ℂ) f)) = _
  rw [constantCoeff_substituteSquare, ← coeff_zero_eq_constantCoeff, coeff_map,
    coeff_zero_eq_constantCoeff]
  rfl

private theorem ordinarySubstitution_log_factor (t : ℂ) (ht : t ^ 2 = -1) :
    localW t ^ 2 * ordinarySubstitution t ht (derivative shiftedLog) = -1 := by
  have h := congrArg (ordinarySubstitution t ht) (mk_one_mul_one_sub_eq_one ℚ)
  simp only [map_mul, map_sub, map_one, ordinarySubstitution_X, ← derivative_shiftedLog] at h
  rw [show 1 - (localW t ^ 2 + 1) = -(localW t ^ 2) by ring, mul_neg] at h
  calc
    _ = -(-(ordinarySubstitution t ht (derivative shiftedLog) * localW t ^ 2)) := by ring
    _ = _ := by rw [h]

private theorem ordinarySubstitution_geom_factor (t : ℂ) (ht : t ^ 2 = -1) :
    (1 - localW t ^ 2) * ordinarySubstitution t ht geomHalf = 2 := by
  have he : ((2 : ℂ⟦X⟧) * C (1 / 2 : ℂ)) = 1 := by
    rw [← map_ofNat (C : ℂ →+* PowerSeries ℂ), ← map_mul]
    norm_num
  have hg := congrArg (ordinarySubstitution t ht) geomHalf_inverse
  simp only [map_mul, map_sub, map_one, ordinarySubstitution_C, ordinarySubstitution_X,
    Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hg
  calc
    _ = 2 * ((1 - C (1 / 2 : ℂ) * (localW t ^ 2 + 1)) *
        ordinarySubstitution t ht geomHalf) := by
      linear_combination ((localW t ^ 2 + 1) * ordinarySubstitution t ht geomHalf) * he
    _ = _ := by rw [hg, mul_one]

/-- The (j)-th local column, with the upper coordinates rescaled after
the quadratic substitution. -/
noncomputable def liftedOrdinaryColumn {d : ℕ} (h : ℕ) (x : Fin d → ℚ)
    (t : ℂ) (ht : t ^ 2 = -1) (i j : ℕ) : PowerSeries ℂ :=
  (if i ≤ h then 1 else localW t) * ordinarySubstitution t ht (ordinaryLocalFamily h x i j)

theorem constantCoeff_liftedOrdinaryColumn {d : ℕ} (h : ℕ) (x : Fin d → ℚ)
    (t : ℂ) (ht : t ^ 2 = -1) {i j : ℕ} (hi : i ≤ h) :
    constantCoeff (liftedOrdinaryColumn h x t ht i j) = if i = j then 1 else 0 := by
  rw [liftedOrdinaryColumn, ite_eq_left hi, one_mul, constantCoeff_ordinarySubstitution,
    initial_ordinaryLocalFamily h x hi]
  split <;> simp

theorem localChainSolution_liftedOrdinaryColumn {d l : ℕ} [NeZero l] (h : ℕ)
    (x : Fin l → ℚ) (hx : x 0 = 1) (t : ℂ) (ht : t ^ 2 = -1) {j : ℕ} (hj : j ≤ h) :
    LocalChainSolution (seriesAt t liftedMultiplier) (fun i : Fin d ↦ seriesAt t (liftedLinks h i))
      (fun i ↦ liftedOrdinaryColumn h x t ht i.val j) := by
  have htwo : ((2 : ℂ⟦X⟧) * C (1 / 2 : ℂ)) = 1 := by
    rw [← map_ofNat (C : ℂ →+* PowerSeries ℂ), ← map_mul]
    norm_num
  have hhalf : ordinarySubstitution t ht (C (1 / 2 : ℚ)) = C (1 / 2 : ℂ) := by
    rw [ordinarySubstitution_C]
    congr 1
    norm_num
  have hneg2 : C (-2 : ℂ) = (-2 : PowerSeries ℂ) := by rw [map_neg, map_ofNat]
  have hfour : C (4 : ℂ) = (4 : PowerSeries ℂ) := map_ofNat _ _
  have hlog := ordinarySubstitution_log_factor t ht
  let φ := ordinarySubstitution t ht
  let W := localW t
  let g (i : ℕ) := ordinaryLocalFamily h x i j
  constructor
  · simp [liftedOrdinaryColumn, derivative_ordinarySubstitution, derivative_ordinaryLocalFamily_zero]
  · intro i
    have h₁ : seriesAt t (liftedLinks h i) =
        if i.val = h then (4 * W) else (-2 * (1 - W ^ 2)) := by
      rw [seriesAt_liftedLinks, hneg2, hfour]
    simp only [h₁, seriesAt_liftedMultiplier, Fin.val_succ, Fin.val_castSucc]
    rcases lt_trichotomy i.val h with hi | hi | hi
    · have hlow : i.val + 1 ≤ h := by omega
      have hle : i.val ≤ h := hi.le
      simp only [liftedOrdinaryColumn, hlow, hle, ite_true, one_mul, hi.ne, ite_false]
      rw [derivative_ordinarySubstitution, derivative_ordinaryLocalFamily_low h x hlow, map_mul]
      change W * (1 - W ^ 2) * (φ (derivative shiftedLog) * φ (g i.val) * (2 * W)) =
        -2 * (1 - W ^ 2) * φ (g i.val)
      linear_combination (2 * (1 - W ^ 2) * φ (g i.val)) * hlog
    · simp only [liftedOrdinaryColumn, hi, show ¬h + 1 ≤ h by omega, le_refl, ite_true,
        ite_false, one_mul]
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_localW, mul_one,
        derivative_ordinarySubstitution, derivative_ordinaryLocalFamily_first h x hx hj,
        map_add, map_mul, map_mul, map_mul, map_neg, map_mul, hhalf]
      change W * (1 - W ^ 2) * (W * ((-(φ (derivative shiftedLog) * φ geomHalf) * φ (g h) +
        C (1 / 2 : ℂ) * φ (derivative shiftedLog) * φ (g (h + 1))) * (2 * W)) +
          φ (g (h + 1))) = 4 * W * φ (g h)
      have hgeom := ordinarySubstitution_geom_factor t ht
      linear_combination
        (W * (1 - W ^ 2) * (-(2 * φ geomHalf) * φ (g h) +
          2 * C (1 / 2 : ℂ) * φ (g (h + 1)))) * hlog -
        (W * (1 - W ^ 2) * φ (g (h + 1))) * htwo +
        (2 * W * φ (g h)) * hgeom
    · have hi₀ : ¬i.val ≤ h := by omega
      have hi₁ : ¬i.val + 1 ≤ h := by omega
      simp only [liftedOrdinaryColumn, hi₀, hi₁, ite_false, Ne.symm (ne_of_lt hi)]
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_localW, mul_one,
        derivative_ordinarySubstitution, derivative_ordinaryLocalFamily_high h x hi,
        map_add, map_mul, map_mul, map_mul, hhalf]
      change W * (1 - W ^ 2) * (W * ((φ (derivative shiftedLog) * φ (g i.val) +
        C (1 / 2 : ℂ) * φ (derivative shiftedLog) * φ (g (i.val + 1))) * (2 * W)) +
          φ (g (i.val + 1))) = -2 * (1 - W ^ 2) * (W * φ (g i.val))
      linear_combination
        (2 * W * (1 - W ^ 2) * (φ (g i.val) + C (1 / 2 : ℂ) * φ (g (i.val + 1)))) * hlog -
        (W * (1 - W ^ 2) * φ (g (i.val + 1))) * htwo

end EvenBeta
