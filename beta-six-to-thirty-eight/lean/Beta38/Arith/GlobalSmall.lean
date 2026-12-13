module

/- Adapted from beta-4-22-irrationality, Beta22/Arith/GlobalSmall.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Arith.GlobalAsm

@[expose] public section

namespace Beta38.Arith.GL

open Beta38.Arith Finset Filter BetaIrr.PNT
open scoped Chebyshev

theorem padicValRat_eq_zero_of_not_mem {q : ℚ} {p : ℕ} (hp : p.Prime)
    (h : p ∉ (q.num.natAbs * q.den).primeFactors) (hq : q ≠ 0) : padicValRat p q = 0 := by
  have hne : q.num.natAbs * q.den ≠ 0 :=
    Nat.mul_ne_zero (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq)) q.den_nz
  rw [Nat.mem_primeFactors] at h
  push Not at h
  have hnd : ¬ p ∣ q.num.natAbs * q.den := fun hd => hne (h hp hd)
  have h1 : ¬ p ∣ q.num.natAbs := fun hd => hnd (dvd_mul_of_dvd_left hd _)
  have h2 : ¬ p ∣ q.den := fun hd => hnd (dvd_mul_of_dvd_right hd _)
  rw [padicValRat, padicValInt, multiplicity_eq_zero_of_not_dvd h1, multiplicity_eq_zero_of_not_dvd h2]
  simp

theorem denZ_pos (z : Fin 17 → ℚ) : 0 < denZ z :=
  Finset.prod_pos fun k _ => (z k).den_pos

theorem vp_nonneg_large (hS : SmallPrimeProp) (z : Fin 17 → ℚ) {n p : ℕ} (hn : 1 ≤ n)
    (hD : denZ z ≤ 10000 * n) (hp : p.Prime) (hp2 : p ≠ 2) (hpn : 10000 * n < p)
    (rows cols : Fin (Kn n) ↪ Fin (Nn n)) (hdet : ((ratMat n z).submatrix rows cols).det ≠ 0) :
    0 ≤ padicValRat p ((ratMat n z).submatrix rows cols).det := by
  have := hS z n hn p hp hp2 rows cols hdet
  rw [Nat.log_of_lt hpn] at this
  have hv : multiplicity p (denZ z) = 0 := by
    apply multiplicity_eq_zero_of_not_dvd
    intro hd
    have := Nat.le_of_dvd (denZ_pos z) hd
    omega
  rw [hv] at this
  simpa using this

theorem floor_two_n (n : ℕ) : ⌊(n : ℝ) * 200000 / 100000⌋₊ = 2 * n := by
  have : (n : ℝ) * 200000 / 100000 = ((2 * n : ℕ) : ℝ) := by push_cast; ring
  rw [this, Nat.floor_natCast]

theorem sum_ge_primeSum (hS : SmallPrimeProp) (z : Fin 17 → ℚ) {n : ℕ} (hn : 1 ≤ n)
    (hD : denZ z ≤ 10000 * n) (rows cols : Fin (Kn n) ↪ Fin (Nn n))
    (hdet : ((ratMat n z).submatrix rows cols).det ≠ 0) :
    primeSum (fun p => (padicValRat p ((ratMat n z).submatrix rows cols).det : ℝ)) 2
        ((n : ℝ) * 1000000000 / 100000) ≤
      ∑ p ∈ (((ratMat n z).submatrix rows cols).det.num.natAbs *
          ((ratMat n z).submatrix rows cols).det.den).primeFactors.filter (· ≠ 2),
        (padicValRat p ((ratMat n z).submatrix rows cols).det : ℝ) * Real.log p := by
  set q := ((ratMat n z).submatrix rows cols).det with hq
  set f : ℕ → ℝ := fun p => (padicValRat p q : ℝ) * Real.log p with hf
  set S := (q.num.natAbs * q.den).primeFactors.filter (· ≠ 2) with hSdef
  have hfl : ⌊(n : ℝ) * 1000000000 / 100000⌋₊ = 10000 * n := by
    have : (n : ℝ) * 1000000000 / 100000 = ((10000 * n : ℕ) : ℝ) := by push_cast; ring
    rw [this, Nat.floor_natCast]
  unfold primeSum
  rw [hfl]
  set U := (Ioc 0 (10000 * n)).filter (fun p : ℕ => p.Prime ∧ (2 : ℝ) < (p : ℝ)) with hU
  change ∑ p ∈ U, f p ≤ ∑ p ∈ S, f p
  rw [← Finset.sum_filter_of_ne (p := fun p => p ∈ S) (s := U)]
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      exact (Finset.mem_filter.mp hp).2
    · intro p hpS hpU
      have hpS' := hpS
      rw [hSdef, Finset.mem_filter, Nat.mem_primeFactors] at hpS'
      obtain ⟨⟨hpp, -, -⟩, hp2⟩ := hpS'
      have hpn : 10000 * n < p := by
        by_contra hc
        push Not at hc
        apply hpU
        rw [Finset.mem_filter, hU, Finset.mem_filter, Finset.mem_Ioc]
        refine ⟨⟨⟨hpp.pos, hc⟩, hpp, ?_⟩, hpS⟩
        have : 2 < p := lt_of_le_of_ne hpp.two_le (Ne.symm hp2)
        exact_mod_cast this
      have := vp_nonneg_large hS z hn hD hpp hp2 hpn rows cols hdet
      exact mul_nonneg (by exact_mod_cast this) (Real.log_natCast_nonneg p)
  · intro p hpU hne
    by_contra hpS
    apply hne
    have hpp := ((Finset.mem_filter.mp hpU).2).1
    have hnot : p ∉ (q.num.natAbs * q.den).primeFactors := by
      intro hmem
      apply hpS
      rw [hSdef, Finset.mem_filter]
      refine ⟨hmem, ?_⟩
      have := ((Finset.mem_filter.mp hpU).2).2
      intro h2
      rw [h2] at this
      norm_num at this
    simp [hf, padicValRat_eq_zero_of_not_mem hpp hnot hdet]

noncomputable def cD (z : Fin 17 → ℚ) : ℝ :=
  ∑ p ∈ range (denZ z + 1), (multiplicity p (denZ z) : ℝ) * Real.log p

theorem cD_nonneg (z : Fin 17 → ℚ) : 0 ≤ cD z :=
  Finset.sum_nonneg fun p _ => mul_nonneg (by positivity) (Real.log_natCast_nonneg p)

theorem small_bound (hS : SmallPrimeProp) (z : Fin 17 → ℚ) {n : ℕ} (hn : 1 ≤ n)
    (rows cols : Fin (Kn n) ↪ Fin (Nn n)) (hdet : ((ratMat n z).submatrix rows cols).det ≠ 0) :
    -((Kn n : ℝ) * (38 * (θ (2 * (n : ℝ)) + (ψ ((10000 * n : ℕ) : ℝ) - θ ((10000 * n : ℕ) : ℝ))) + cD z)) ≤
      primeSum (fun p => (padicValRat p ((ratMat n z).submatrix rows cols).det : ℝ)) 2
        ((n : ℝ) * 200000 / 100000) := by
  set q := ((ratMat n z).submatrix rows cols).det with hq
  set X := 10000 * n with hX
  set D := denZ z with hDdef
  unfold primeSum
  rw [floor_two_n]
  set U := (Ioc 0 (2 * n)).filter (fun p : ℕ => p.Prime ∧ (2 : ℝ) < (p : ℝ)) with hU
  have hmemU : ∀ p ∈ U, p.Prime ∧ 2 < p ∧ p ≤ 2 * n := by
    intro p hp
    rw [hU, Finset.mem_filter, Finset.mem_Ioc] at hp
    exact ⟨hp.2.1, by exact_mod_cast hp.2.2, hp.1.2⟩
  have hK0 : (0 : ℝ) ≤ Kn n := by positivity
  -- pointwise Lemma 7
  have hpt : ∀ p ∈ U, -((Kn n : ℝ) * (38 * ((Nat.log p X : ℝ) * Real.log p) +
      (multiplicity p D : ℝ) * Real.log p)) ≤ (padicValRat p q : ℝ) * Real.log p := by
    intro p hp
    obtain ⟨hpp, hp2, -⟩ := hmemU p hp
    have := hS z n hn p hpp (by omega) rows cols hdet
    have h' : -((Kn n : ℝ) * (38 * (Nat.log p X : ℝ) + (multiplicity p D : ℝ))) ≤ (padicValRat p q : ℝ) := by
      exact_mod_cast this
    have hl := Real.log_natCast_nonneg p
    convert mul_le_mul_of_nonneg_right h' hl using 1; ring
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  -- the `v_p(D)` part
  have hB : ∑ p ∈ U, (multiplicity p D : ℝ) * Real.log p ≤ cD z := by
    unfold cD
    rw [← Finset.sum_filter_of_ne (p := fun p => p ≤ D) (s := U)]
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        rw [Finset.mem_filter] at hp
        exact Finset.mem_range.mpr (by omega)
      · intro p _ _
        exact mul_nonneg (by positivity) (Real.log_natCast_nonneg p)
    · intro p hp hne
      by_contra hc
      apply hne
      have : multiplicity p D = 0 := by
        apply multiplicity_eq_zero_of_not_dvd
        intro hd
        have := Nat.le_of_dvd (denZ_pos z) hd
        omega
      simp [this]
  -- the `⌊log_p X⌋` part
  have hA : ∑ p ∈ U, (Nat.log p X : ℝ) * Real.log p ≤
      θ (2 * (n : ℝ)) + (ψ (X : ℝ) - θ (X : ℝ)) := by
    have split : ∑ p ∈ U, (Nat.log p X : ℝ) * Real.log p =
        ∑ p ∈ U, Real.log p + ∑ p ∈ U, ((Nat.log p X : ℝ) - 1) * Real.log p := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _; ring
    rw [split]
    have h1 : ∑ p ∈ U, Real.log p ≤ θ (2 * (n : ℝ)) := by
      have e : (2 * (n : ℝ)) = ((2 * n : ℕ) : ℝ) := by push_cast; ring
      rw [e, Chebyshev.theta_eq_sum_primesLE_log]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hpp, -, hle⟩ := hmemU p hp
        simp [Nat.primesLE, Nat.mem_primesBelow]
        exact ⟨by omega, hpp⟩
      · intro p _ _
        exact Real.log_natCast_nonneg p
    have h2 : ∑ p ∈ U, ((Nat.log p X : ℝ) - 1) * Real.log p ≤ ψ (X : ℝ) - θ (X : ℝ) := by
      rw [Chebyshev.psi_eq_sum_mul_log_prime, Chebyshev.theta_eq_sum_primesLE_log, ← Finset.sum_sub_distrib]
      have e : ∀ p ∈ Nat.primesLE X, (Nat.log p X : ℝ) * Real.log p - Real.log p =
          ((Nat.log p X : ℝ) - 1) * Real.log p := fun p _ => by ring
      rw [Finset.sum_congr rfl e]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hpp, -, hle⟩ := hmemU p hp
        simp [Nat.primesLE, Nat.mem_primesBelow]
        exact ⟨by omega, hpp⟩
      · intro p hp _
        simp [Nat.primesLE, Nat.mem_primesBelow] at hp
        have hpos : 0 < Nat.log p X := Nat.log_pos hp.2.one_lt (by omega)
        have : (1 : ℝ) ≤ Nat.log p X := by exact_mod_cast hpos
        exact mul_nonneg (by linarith) (Real.log_natCast_nonneg p)
    linarith
  have hfin : (Kn n : ℝ) * (38 * ∑ p ∈ U, (Nat.log p X : ℝ) * Real.log p +
      ∑ p ∈ U, (multiplicity p D : ℝ) * Real.log p) ≤
      (Kn n : ℝ) * (38 * (θ (2 * (n : ℝ)) + (ψ (X : ℝ) - θ (X : ℝ))) + cD z) := by
    apply mul_le_mul_of_nonneg_left _ hK0
    linarith
  linarith

end Beta38.Arith.GL
