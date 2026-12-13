module

/- Adapted from beta-4-22-irrationality, Beta22/Arith/Assembly.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Arith.Interfaces

@[expose] public section

noncomputable section

namespace Beta38.Arith

open Filter Topology

lemma log_nat_eq_sum_over {n : ℕ} (T : Finset ℕ) (hT : n.primeFactors ⊆ T) :
    Real.log n = ∑ p ∈ T, (n.factorization p : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  apply Finset.sum_subset hT
  intro p _ hp
  have : n.factorization p = 0 := by
    rwa [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
  simp [this]

lemma log_abs_rat_eq (q : ℚ) (hq : q ≠ 0) :
    Real.log |(q : ℝ)| = (padicValRat 2 q : ℝ) * Real.log 2 +
      ∑ p ∈ (q.num.natAbs * q.den).primeFactors.filter (· ≠ 2),
        (padicValRat p q : ℝ) * Real.log p := by
  set S := (q.num.natAbs * q.den).primeFactors.filter (· ≠ 2) with hS
  set T := insert 2 S with hT
  have hnum : q.num.natAbs ≠ 0 := by simpa using hq
  have hden : q.den ≠ 0 := q.den_nz
  have hprod : q.num.natAbs * q.den ≠ 0 := Nat.mul_ne_zero hnum hden
  have hsub : ∀ m, m ∣ q.num.natAbs * q.den → m.primeFactors ⊆ T := by
    intro m hm p hp
    have hp' := Nat.primeFactors_mono hm hprod hp
    by_cases h2 : p = 2
    · simp [hT, h2]
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hp', h2⟩)
  have hTp : ∀ p ∈ T, p.Prime := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact Nat.prime_two
    · exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hval : ∀ p ∈ T, (q.num.natAbs.factorization p : ℝ) * Real.log p -
      (q.den.factorization p : ℝ) * Real.log p = (padicValRat p q : ℝ) * Real.log p := by
    intro p hp
    rw [padicValRat_def, padicValInt, Nat.factorization_def _ (hTp p hp),
      Nat.factorization_def _ (hTp p hp), Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    ring
  have habs : |(q : ℝ)| = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
    rw [Rat.cast_def, abs_div, Nat.cast_natAbs, Int.cast_abs]
    congr 1
    exact abs_of_pos (by exact_mod_cast q.pos)
  rw [habs, Real.log_div (by exact_mod_cast hnum) (by exact_mod_cast hden),
    log_nat_eq_sum_over T (hsub _ (dvd_mul_right _ _)),
    log_nat_eq_sum_over T (hsub _ (dvd_mul_left _ _)), ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl hval, hT, Finset.sum_insert (by simp [hS]), Nat.cast_ofNat]

lemma exists_z (hrat : ∀ j ∈ Finset.Icc 3 19, ∃ q : ℚ, BetaIrr.dirichletBeta (2 * j) = q) :
    ∃ z : Fin 17 → ℚ, ∀ k : Fin 17, BetaIrr.dirichletBeta (2 * (k.val + 3)) = z k := by
  choose z hz using fun k : Fin 17 =>
    hrat (k.val + 3) (Finset.mem_Icc.mpr ⟨by omega, by have := k.isLt; omega⟩)
  exact ⟨z, hz⟩

theorem arithProp_of {Q P : ℝ} (hP : P < Q - 20 * Analytic.Cc * Real.log 2)
    (hR : RatIdentProp) (h2 : TwoAdicProp) (hO : OddSumProp Q) : ArithProp P := by
  intro hrat
  obtain ⟨z, hz⟩ := exists_z hrat
  obtain ⟨E2, hE2, hb2⟩ := h2 z
  obtain ⟨EO, hEO, hbO⟩ := hO z
  set g := Q - 20 * Analytic.Cc * Real.log 2 - P with hg
  have hgpos : 0 < g := by linarith
  have hlim : Tendsto (fun n : ℕ => (E2 n * Real.log 2 + EO n) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    have := (hE2.mul_const (Real.log 2)).add hEO
    rw [zero_mul, zero_add] at this
    refine this.congr fun n => ?_
    ring
  have hev : ∀ᶠ n : ℕ in atTop, (E2 n * Real.log 2 + EO n) / (n : ℝ) ^ 2 < g * 10 ^ 6 :=
    hlim.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hev, hbO, eventually_ge_atTop 1] with n hn hO' hn1 rows cols hdet
  have hdetEq : ((Hmat n).submatrix rows cols).det =
      ((((ratMat n z).submatrix rows cols).det : ℚ) : ℝ) := by
    rw [hR z hz n hn1, Matrix.submatrix_map]
    exact ((Rat.castHom ℝ).map_det _).symm
  set d := ((ratMat n z).submatrix rows cols).det with hd
  have hd0 : d ≠ 0 := by
    intro h0
    apply hdet
    rw [hdetEq, h0, Rat.cast_zero]
  rw [hdetEq, log_abs_rat_eq d hd0]
  have hb2' := hb2 n hn1 rows cols hd0
  have hO'' := hO' rows cols hd0
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    positivity
  have hEsum : E2 n * Real.log 2 + EO n < g * 10 ^ 6 * (n : ℝ) ^ 2 := by
    rwa [div_lt_iff₀ hn2] at hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h2term : (-(20 * Analytic.Cc) * (1000 * (n : ℝ)) ^ 2 - E2 n) * Real.log 2 ≤
      (padicValRat 2 d : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_right hb2' hlog2.le
  have hM : (1000 * (n : ℝ)) ^ 2 = 10 ^ 6 * (n : ℝ) ^ 2 := by ring
  rw [hM] at h2term hO'' ⊢
  nlinarith

end Beta38.Arith
