module

/- Adapted from beta-4-22-irrationality, Beta22/Arith/LocalClassSum.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Arith.LocalOutline

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Beta38.Arith.LO

open Polynomial Finset

theorem halfPt_ne_int (c m : ℤ) : (m : ℚ) ≠ halfPt c := by
  intro h
  simp only [halfPt] at h
  have h2 : ((2 * (m - c) : ℤ) : ℚ) = 1 := by push_cast; linarith
  have h3 : 2 * (m - c) = 1 := by exact_mod_cast h2
  omega

theorem X_add_C_eq (j : ℤ) :
    algebraMap ℚ[X] (RatFunc ℚ) (X + C (j : ℚ)) = algebraMap ℚ[X] (RatFunc ℚ) (X - C ((-j : ℤ) : ℚ)) := by
  congr 1; simp [sub_eq_add_neg]

theorem testRat_ordGe_five (n : ℕ) (P : ℚ[X]) (m : ℤ) (hm : m ∈ Icc (-(bN n : ℤ)) (bN n)) :
    OrdGe (m : ℚ) 5 (testRat n P) := by
  rw [testRat_factor]
  have hnum : OrdGe (m : ℚ) 1
      (∏ j ∈ Icc (-(bN n : ℤ)) (bN n), algebraMap ℚ[X] (RatFunc ℚ) (X + C (j : ℚ))) := by
    have h := OrdGe.prod (a := (m : ℚ)) (Icc (-(bN n : ℤ)) (bN n)) (fun j => if j = -m then 1 else 0)
      (fun j => algebraMap ℚ[X] (RatFunc ℚ) (X + C (j : ℚ))) (by
        intro j _
        split_ifs with hj
        · rw [X_add_C_eq, hj, neg_neg]; exact OrdGe.linear_self _
        · exact OrdGe.polynomial _ _)
    rw [Finset.sum_ite_eq' _ (-m), ite_eq_left (by simp at hm ⊢; omega)] at h
    exact h
  have hden : OrdGe (m : ℚ) 0 (∏ i, ∏ c ∈ Ico (-(aN n i : ℤ)) (aN n i),
      (algebraMap ℚ[X] (RatFunc ℚ) (X - C (halfPt c)))⁻¹) := by
    have h := OrdGe.prod (a := (m : ℚ)) univ (fun _ => 0) _ (fun i _ => by
      simpa using OrdGe.prod (a := (m : ℚ)) (Ico (-(aN n i : ℤ)) (aN n i)) (fun _ => 0) _
        (fun c _ => OrdGe.inv_linear _ _ (halfPt_ne_int c m).symm))
    simpa using h
  have h := (((OrdGe.const (m : ℚ) (normConst n : ℚ)).mul (hnum.pow 5)).mul
    (OrdGe.polynomial (m : ℚ) (P.comp (X ^ 2)))).mul hden
  simpa using h

theorem zero_identity (n : ℕ) (hn : 1 ≤ n) (P : ℚ[X]) (hP : P.natDegree ≤ 2 * Nn n) (m : ℤ)
    (hm : m ∈ Icc (-(bN n : ℤ)) (bN n)) :
    ∑ c ∈ win n, ∑ l ∈ Icc 1 34, ((l + 3).choose 4 : ℚ) * kap n P c l / ((m : ℚ) - halfPt c) ^ (l + 4) = 0 := by
  have h0 : coeffAt (m : ℚ) ((4 : ℕ) : ℤ) (testRat n P) = 0 :=
    testRat_ordGe_five n P m hm _ (by norm_num)
  rw [testRat_partialFractions n hn P hP] at h0
  simp only [map_sum, map_smul, smul_eq_mul] at h0
  rw [← h0]
  apply sum_congr rfl; intro c _
  apply sum_congr rfl; intro l hl
  rw [coeffAt_four_pole _ _ (halfPt_ne_int c m) l (by simp at hl; omega)]
  ring

theorem mem_swapSet {p n : ℕ} {m : ℤ} : m ∈ swapSet p n ↔ m ∈ Icc (-(bN n : ℤ)) (bN n) ∧
    ∃ c ∈ Ico (-(aN n 0 : ℤ)) (aN n 0), c < m ∧ (p : ℤ) ∣ 2 * m - (2 * c + 1) ∧ good p n c := by
  unfold swapSet
  exact @Finset.mem_filter _ _ (Classical.decPred _) _ _

theorem Lam_eq_W (n p : ℕ) (z : Fin 17 → ℚ) (hn : 1 ≤ n) (P : ℚ[X]) (hP : P.natDegree ≤ 2 * Nn n) :
    Lam n z P = ∑ c ∈ win n, ∑ l ∈ Icc 1 34, ((l + 3).choose 4 : ℚ) * kap n P c l * W p n z c l := by
  have hS : ∀ m ∈ swapSet p n, m ∈ Icc (-(bN n : ℤ)) (bN n) := fun m hm => (mem_swapSet.mp hm).1
  have hz : ∑ c ∈ win n, ∑ l ∈ Icc 1 34, ((l + 3).choose 4 : ℚ) * kap n P c l *
      ∑ m ∈ swapSet p n, (-1 : ℚ) ^ m.natAbs / ((m : ℚ) - halfPt c) ^ (l + 4) = 0 := by
    have : ∑ c ∈ win n, ∑ l ∈ Icc 1 34, ((l + 3).choose 4 : ℚ) * kap n P c l *
        ∑ m ∈ swapSet p n, (-1 : ℚ) ^ m.natAbs / ((m : ℚ) - halfPt c) ^ (l + 4) =
        ∑ m ∈ swapSet p n, (-1 : ℚ) ^ m.natAbs * ∑ c ∈ win n, ∑ l ∈ Icc 1 34,
          ((l + 3).choose 4 : ℚ) * kap n P c l / ((m : ℚ) - halfPt c) ^ (l + 4) := by
      calc _ = ∑ c ∈ win n, ∑ l ∈ Icc 1 34, ∑ m ∈ swapSet p n, (-1 : ℚ) ^ m.natAbs *
              (((l + 3).choose 4 : ℚ) * kap n P c l / ((m : ℚ) - halfPt c) ^ (l + 4)) := by
            apply sum_congr rfl; intro c _; apply sum_congr rfl; intro l _
            rw [mul_sum]; apply sum_congr rfl; intro m _; ring
        _ = ∑ c ∈ win n, ∑ m ∈ swapSet p n, ∑ l ∈ Icc 1 34, (-1 : ℚ) ^ m.natAbs *
              (((l + 3).choose 4 : ℚ) * kap n P c l / ((m : ℚ) - halfPt c) ^ (l + 4)) := by
            apply sum_congr rfl; intro c _; exact Finset.sum_comm
        _ = ∑ m ∈ swapSet p n, ∑ c ∈ win n, ∑ l ∈ Icc 1 34, (-1 : ℚ) ^ m.natAbs *
              (((l + 3).choose 4 : ℚ) * kap n P c l / ((m : ℚ) - halfPt c) ^ (l + 4)) := Finset.sum_comm
        _ = _ := by
            apply sum_congr rfl; intro m _; rw [mul_sum]; apply sum_congr rfl; intro c _; rw [mul_sum]
    rw [this]
    apply Finset.sum_eq_zero
    intro m hm
    rw [zero_identity n hn P hP m (hS m hm), mul_zero]
  rw [Lam, ← sub_eq_zero, ← sum_sub_distrib, ← neg_eq_zero, ← hz, ← sum_neg_distrib]
  apply sum_congr rfl; intro c _
  rw [← sum_sub_distrib, ← sum_neg_distrib]
  apply sum_congr rfl; intro l _
  simp only [W]; ring

theorem res_lt (p : ℕ) (hp : 0 < p) (c : ℤ) : res p c < p := by
  unfold res
  have h1 := Int.emod_nonneg ((2 * c + 1) * (((p + 1) / 2 : ℕ) : ℤ)) (by omega : (p : ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos ((2 * c + 1) * (((p + 1) / 2 : ℕ) : ℤ)) (by omega : (0 : ℤ) < p)
  omega

theorem res_spec (p : ℕ) (hp : p % 2 = 1) (c : ℤ) : (p : ℤ) ∣ 2 * (res p c : ℤ) - (2 * c + 1) := by
  have hp0 : 0 < p := by omega
  unfold res
  have h1 := Int.emod_nonneg ((2 * c + 1) * (((p + 1) / 2 : ℕ) : ℤ)) (by omega : (p : ℤ) ≠ 0)
  rw [Int.toNat_of_nonneg h1]
  have hk : (((p + 1) / 2 : ℕ) : ℤ) * 2 = p + 1 := by omega
  rw [Int.emod_def]
  exact Dvd.intro ((2 * c + 1) - 2 * ((2 * c + 1) * (((p + 1) / 2 : ℕ) : ℤ) / (p : ℤ)))
    (by linear_combination (-(2 * c + 1)) * hk)

theorem res_eq_of_dvd (p : ℕ) (hp : p % 2 = 1) (c : ℤ) (u : ℕ) (hu : u < p)
    (h : (p : ℤ) ∣ 2 * (u : ℤ) - (2 * c + 1)) : res p c = u := by
  have h1 := res_spec p hp c
  have h2 := res_lt p (by omega) c
  have h3 : (p : ℤ) ∣ 2 * ((res p c : ℤ) - u) := by
    have := dvd_sub h1 h; rw [show 2 * (res p c : ℤ) - (2 * c + 1) - (2 * u - (2 * c + 1)) =
      2 * ((res p c : ℤ) - u) by ring] at this; exact this
  have hk : (((p + 1) / 2 : ℕ) : ℤ) * 2 = p + 1 := by omega
  have h4 : (p : ℤ) ∣ (res p c : ℤ) - u := by
    have h5 : (res p c : ℤ) - u = (((p + 1) / 2 : ℕ) : ℤ) * (2 * ((res p c : ℤ) - u)) - p * ((res p c : ℤ) - u) := by
      linear_combination (-(res p c : ℤ) + u) * hk
    rw [h5]
    exact dvd_sub (Dvd.dvd.mul_left h3 _) (dvd_mul_right _ _)
  obtain ⟨k, hk'⟩ := h4
  have : k = 0 := by
    rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
    · have : (p : ℤ) * k ≤ -p := by nlinarith
      omega
    · exact hk0
    · have : (p : ℤ) ≤ p * k := by nlinarith
      omega
  subst this
  omega

theorem key_le (p : ℕ) (hp : p % 2 = 1) (c : ℤ) : key p c ≤ (p - 1) / 2 := by
  have := res_lt p (by omega) c
  unfold key
  omega

theorem classSum : ClassSumProp := by
  intro n p z hn hp hp2 P hP
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  rw [Lam_eq_W n p z hn P hP]
  rw [← Finset.sum_fiberwise_of_maps_to (g := key p) (t := range ((p - 1) / 2 + 1))
    (fun c _ => by have := key_le p hodd c; simp; omega)]
  apply sum_congr rfl
  intro ρ _
  simp only [PhiL, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    smul_eq_mul, classSet]
  apply sum_congr rfl; intro c _
  apply sum_congr rfl; intro l _
  ring

end Beta38.Arith.LO
