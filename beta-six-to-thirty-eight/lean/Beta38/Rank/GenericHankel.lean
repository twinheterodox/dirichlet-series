module

/- Adapted from beta-4-22-irrationality, Beta22/Rank/GenericHankel.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Rank.GenericOddLift

@[expose] public section

noncomputable section

namespace Beta38.Rank

open Polynomial

variable {K : Type*} [Field K]

def HasShortAnnihilator (L : K[X] →ₗ[K] K) (m r : ℕ) : Prop :=
  ∃ p : K[X], p.Monic ∧ p.natDegree ≤ r ∧ ∀ j ≤ 2 * m - r, L (p * X ^ j) = 0

theorem hankel_kernel_polynomial (L : K[X] →ₗ[K] K) (m r : ℕ) (hr : r ≤ m)
    (hrank : (momentHankel L m).rank ≤ r) :
    ∃ p : K[X], p ≠ 0 ∧ p.natDegree ≤ r ∧ ∀ j ≤ m, L (p * X ^ j) = 0 := by
  classical
  let A := momentHankel L m
  let S := Submodule.span K (Set.range A.col)
  let idx (i : Fin (r + 1)) : Fin (m + 1) := ⟨i.val, by omega⟩
  let v (i : Fin (r + 1)) : S := ⟨A.col (idx i), Submodule.subset_span ⟨idx i, rfl⟩⟩
  have hdep : ¬ LinearIndependent K v := by
    intro hi
    have h := hi.fintype_card_le_finrank
    have hdim : Module.finrank K S ≤ r := by
      change Module.finrank K (Submodule.span K (Set.range A.col)) ≤ r
      rw [← Matrix.rank_eq_finrank_span_cols]
      exact hrank
    simp only [Fintype.card_fin] at h
    omega
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨c, hc, i, hi⟩ := hdep
  let p : K[X] := ∑ k : Fin (r + 1), c k • X ^ k.val
  have hcoeff (k : Fin (r + 1)) : p.coeff k.val = c k := by
    simp only [p, Polynomial.finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    have heq (j : Fin (r + 1)) : k.val = j.val ↔ j = k := by
      constructor
      · intro h
        exact Fin.ext h.symm
      · rintro rfl
        rfl
    simp_rw [heq]
    simp
  have hp : p ≠ 0 := by
    intro hz
    apply hi
    rw [← hcoeff i, hz, Polynomial.coeff_zero]
  refine ⟨p, hp, ?_, ?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro k _
    exact (Polynomial.natDegree_smul_le (c k) (X ^ k.val)).trans (by simp; omega)
  · intro j hj
    have h := congrArg (fun z : S => (z : Fin (m + 1) → K) ⟨j, by omega⟩) hc
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      Submodule.coe_zero, Pi.zero_apply, v, A, Matrix.col, Matrix.transpose_apply, momentHankel, idx,
      smul_eq_mul] at h
    change L ((∑ k : Fin (r + 1), c k • X ^ k.val) * X ^ j) = 0
    rw [Finset.sum_mul, map_sum]
    simpa only [smul_mul_assoc, map_smul, smul_eq_mul, ← pow_add, add_comm] using h

theorem hankel_monic_kernel_polynomial (L : K[X] →ₗ[K] K) (m r : ℕ) (hr : r ≤ m)
    (hrank : (momentHankel L m).rank ≤ r) :
    ∃ p : K[X], p.Monic ∧ p.natDegree ≤ r ∧ ∀ j ≤ m, L (p * X ^ j) = 0 := by
  obtain ⟨p, hp, hdeg, hann⟩ := hankel_kernel_polynomial L m r hr hrank
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  refine ⟨C (p.leadingCoeff⁻¹) * p,
    Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hlc), ?_, ?_⟩
  · rw [← Polynomial.smul_eq_C_mul]
    exact (Polynomial.natDegree_smul_le _ p).trans hdeg
  · intro j hj
    rw [mul_assoc, ← Polynomial.smul_eq_C_mul, map_smul, hann j hj, smul_zero]

theorem hankel_minimal_monic_kernel (L : K[X] →ₗ[K] K) (m r : ℕ) (hr : r ≤ m)
    (hrank : (momentHankel L m).rank ≤ r) :
    ∃ p : K[X], p.Monic ∧ p.natDegree ≤ r ∧
      (∀ j ≤ m, L (p * X ^ j) = 0) ∧
      (∀ q : K[X], q.Monic → (∀ j ≤ m, L (q * X ^ j) = 0) → p.natDegree ≤ q.natDegree) := by
  classical
  obtain ⟨q, hq, hqdeg, hqann⟩ := hankel_monic_kernel_polynomial L m r hr hrank
  have hex : ∃ d : ℕ, ∃ p : K[X], p.Monic ∧ p.natDegree = d ∧ ∀ j ≤ m, L (p * X ^ j) = 0 :=
    ⟨q.natDegree, q, hq, rfl, hqann⟩
  obtain ⟨p, hp, hpdeg, hpann⟩ := Nat.find_spec hex
  have hmin (f : K[X]) (hf : f.Monic) (hann : ∀ j ≤ m, L (f * X ^ j) = 0) :
      p.natDegree ≤ f.natDegree := by
    rw [hpdeg]
    exact Nat.find_min' hex ⟨f, hf, rfl, hann⟩
  exact ⟨p, hp, (hmin q hq hqann).trans hqdeg, hpann, hmin⟩

theorem leading_kernel_relation_propagates (L : K[X] →ₗ[K] K) (m : ℕ)
    (p : K[X]) (hp : p.Monic) (hsize : p.natDegree ≤ m + 1)
    (hpann : ∀ j ≤ m, L (p * X ^ j) = 0) (q : K[X]) (hq : q.natDegree < p.natDegree)
    (hinit : ∀ j < p.natDegree, L (q * X ^ j) = 0) :
    ∀ j ≤ m, L (q * X ^ j) = 0 := by
  let E := recurrenceExtension L p
  have hE : ∀ f : K[X], E (p * f) = 0 := recurrenceExtension_annihilates L hp
  have hi : ∀ j < p.natDegree, E (q * X ^ j) = 0 := by
    intro j hj
    rw [recurrenceExtension_agrees L hp m hpann]
    · exact hinit j hj
    · have hd := Polynomial.natDegree_mul_le (p := q) (q := X ^ j)
      simp only [Polynomial.natDegree_X_pow] at hd
      omega
  have hall := annihilator_propagates_tests E hp hE q X hi
  intro j hj
  have hagree : E (q * X ^ j) = L (q * X ^ j) := by
    apply recurrenceExtension_agrees L hp m hpann
    have hd := Polynomial.natDegree_mul_le (p := q) (q := X ^ j)
    simp only [Polynomial.natDegree_X_pow] at hd
    omega
  rw [← hagree]
  exact hall j

theorem minimal_kernel_leading_nondegenerate (L : K[X] →ₗ[K] K) (m : ℕ)
    (p : K[X]) (hp : p.Monic) (hsize : p.natDegree ≤ m + 1)
    (hpann : ∀ j ≤ m, L (p * X ^ j) = 0)
    (hmin : ∀ f : K[X], f.Monic → (∀ j ≤ m, L (f * X ^ j) = 0) → p.natDegree ≤ f.natDegree)
    (q : K[X]) (hq : q.natDegree < p.natDegree)
    (hinit : ∀ j < p.natDegree, L (q * X ^ j) = 0) : q = 0 := by
  by_contra hq0
  have hann := leading_kernel_relation_propagates L m p hp hsize hpann q hq hinit
  have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
  let f := C (q.leadingCoeff⁻¹) * q
  have hf : f.Monic := Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
    (inv_mul_cancel₀ hlc)
  have hfann : ∀ j ≤ m, L (f * X ^ j) = 0 := by
    intro j hj
    dsimp [f]
    rw [mul_assoc, ← Polynomial.smul_eq_C_mul, map_smul, hann j hj, smul_zero]
  have hfd : f.natDegree ≤ q.natDegree := by
    dsimp [f]
    rw [← Polynomial.smul_eq_C_mul]
    exact Polynomial.natDegree_smul_le _ q
  have h := hmin f hf hfann
  omega

def polynomialFromVector (m : ℕ) : (Fin (m + 1) → K) →ₗ[K] K[X] :=
  (Polynomial.degreeLT K (m + 1)).subtype.comp
    (Polynomial.degreeLTEquiv K (m + 1)).symm.toLinearMap

theorem polynomialFromVector_coeff (m : ℕ) (c : Fin (m + 1) → K) (i : Fin (m + 1)) :
    (polynomialFromVector m c).coeff i.val = c i := by
  exact congrFun ((Polynomial.degreeLTEquiv K (m + 1)).apply_symm_apply c) i

theorem polynomialFromVector_degree (m : ℕ) (c : Fin (m + 1) → K) :
    (polynomialFromVector m c).natDegree ≤ m := by
  have h := ((Polynomial.degreeLTEquiv K (m + 1)).symm c).property
  have hd : (polynomialFromVector m c).degree < m + 1 := Polynomial.mem_degreeLT.mp h
  by_cases hz : polynomialFromVector m c = 0
  · simp [hz]
  · have hn : (polynomialFromVector m c).natDegree < m + 1 :=
      (Polynomial.natDegree_lt_iff_degree_lt hz).mpr (by simpa using hd)
    omega

theorem polynomialFromVector_of_coeffs (m : ℕ) (q : K[X]) (hq : q.natDegree ≤ m) :
    polynomialFromVector m (fun i => q.coeff i.val) = q := by
  have hmem : q ∈ Polynomial.degreeLT K (m + 1) := by
    rw [Polynomial.degreeLT_succ_eq_degreeLE, Polynomial.mem_degreeLE]
    exact Polynomial.natDegree_le_iff_degree_le.mp hq
  exact congrArg (fun z : Polynomial.degreeLT K (m + 1) => z.val)
    ((Polynomial.degreeLTEquiv K (m + 1)).symm_apply_apply ⟨q, hmem⟩)

theorem hankel_mulVec_polynomialFromVector (L : K[X] →ₗ[K] K) (m : ℕ)
    (c : Fin (m + 1) → K) (j : Fin (m + 1)) :
    (momentHankel L m).mulVec c j = L (polynomialFromVector m c * X ^ j.val) := by
  change (∑ i, L (X ^ (j.val + i.val)) * c i) =
    L ((∑ i : Fin (m + 1), Polynomial.monomial i.val (c i)) * X ^ j.val)
  rw [Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, ← pow_add,
    ← Polynomial.smul_eq_C_mul, map_smul]
  simp [smul_eq_mul, add_comm, mul_comm]

theorem hankel_mulVec_coeffs (L : K[X] →ₗ[K] K) (m : ℕ)
    (q : K[X]) (hq : q.natDegree ≤ m) (j : Fin (m + 1)) :
    (momentHankel L m).mulVec (fun i => q.coeff i.val) j = L (q * X ^ j.val) := by
  rw [hankel_mulVec_polynomialFromVector, polynomialFromVector_of_coeffs m q hq]

theorem degreeLT_natDegree_lt {b : ℕ} (hb : 0 < b) (q : Polynomial.degreeLT K b) :
    q.val.natDegree < b := by
  by_cases hz : q.val = 0
  · simpa [hz] using hb
  · exact (Polynomial.natDegree_lt_iff_degree_lt hz).mpr (Polynomial.mem_degreeLT.mp q.property)

theorem degreeLT_finrank (b : ℕ) : Module.finrank K (Polynomial.degreeLT K b) = b := by
  have h := (Polynomial.degreeLTEquiv K b).finrank_eq
  simpa using h

theorem minimal_kernel_divides (L : K[X] →ₗ[K] K) (m : ℕ)
    (p : K[X]) (hp : p.Monic) (hsize : p.natDegree ≤ m + 1)
    (hpann : ∀ j ≤ m, L (p * X ^ j) = 0)
    (hmin : ∀ f : K[X], f.Monic → (∀ j ≤ m, L (f * X ^ j) = 0) → p.natDegree ≤ f.natDegree)
    (q : K[X]) (hq : q.natDegree ≤ m) (hqann : ∀ j ≤ m, L (q * X ^ j) = 0) : p ∣ q := by
  by_cases hp1 : p = 1
  · simp [hp1]
  apply (Polynomial.modByMonic_eq_zero_iff_dvd hp).mp
  apply minimal_kernel_leading_nondegenerate L m p hp hsize hpann hmin
    (q %ₘ p) (Polynomial.natDegree_modByMonic_lt q hp hp1)
  intro j hj
  have hdivdeg : ((q /ₘ p) * X ^ j).natDegree ≤ m := by
    have h := Polynomial.natDegree_mul_le (p := q /ₘ p) (q := X ^ j)
    rw [Polynomial.natDegree_divByMonic q hp, Polynomial.natDegree_X_pow] at h
    omega
  have hzero := recurrence_relations_span L p m hpann ((q /ₘ p) * X ^ j) hdivdeg
  have heq := congrArg (fun f : K[X] => L (f * X ^ j)) (Polynomial.modByMonic_add_div q p)
  rw [add_mul, map_add, mul_assoc, hzero, add_zero, hqann j (by omega)] at heq
  exact heq

theorem first_nonzero_moment_detects_top (F : K[X] →ₗ[K] K) (t : ℕ)
    (hzero : ∀ k < t, F (X ^ k) = 0) (q : K[X]) (hq : q.natDegree ≤ t) :
    F (q * X ^ (t - q.natDegree)) = q.leadingCoeff * F (X ^ t) := by
  nth_rw 1 [q.as_sum_range_C_mul_X_pow]
  rw [Finset.sum_mul, map_sum, Finset.sum_range_succ]
  have hlow : (∑ i ∈ Finset.range q.natDegree,
      F (C (q.coeff i) * X ^ i * X ^ (t - q.natDegree))) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [mul_assoc, ← pow_add, ← Polynomial.smul_eq_C_mul, map_smul,
      hzero _ (by have := Finset.mem_range.mp hi; omega), smul_zero]
  rw [hlow, zero_add, mul_assoc, ← pow_add, Nat.add_sub_of_le hq,
    ← Polynomial.smul_eq_C_mul, map_smul, Polynomial.coeff_natDegree]
  rfl

def mulFunctional (a : K[X]) (U : K[X] →ₗ[K] K) : K[X] →ₗ[K] K where
  toFun f := U (a * f)
  map_add' f g := by simp [mul_add]
  map_smul' c f := by simp

theorem kernel_quotient_degree_bound (L : K[X] →ₗ[K] K) (m t : ℕ)
    (p q : K[X]) (hp : p ≠ 0) (hq : q ≠ 0) (hdegree : (p * q).natDegree ≤ m)
    (ht : m < t) (hzero : ∀ j < t, L (p * X ^ j) = 0) (hfail : L (p * X ^ t) ≠ 0)
    (hann : ∀ j ≤ m, L ((p * q) * X ^ j) = 0) : q.natDegree < t - m := by
  have hqdeg : q.natDegree ≤ m := by
    rw [Polynomial.natDegree_mul hp hq] at hdegree
    omega
  by_contra hbound
  have hj : t - q.natDegree ≤ m := by omega
  have h := first_nonzero_moment_detects_top (mulFunctional p L) t hzero q (by omega)
  change L (p * (q * X ^ (t - q.natDegree))) = q.leadingCoeff * L (p * X ^ t) at h
  rw [← mul_assoc, hann _ hj] at h
  exact (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq) hfail) h.symm

theorem hankel_first_failure_impossible (L : K[X] →ₗ[K] K) (m r t : ℕ)
    (hr : r ≤ m) (hrank : (momentHankel L m).rank ≤ r)
    (p : K[X]) (hp : p.Monic) (hpdeg : p.natDegree ≤ r)
    (hpann : ∀ j ≤ m, L (p * X ^ j) = 0)
    (hmin : ∀ f : K[X], f.Monic → (∀ j ≤ m, L (f * X ^ j) = 0) → p.natDegree ≤ f.natDegree)
    (ht : m < t) (htop : t ≤ 2 * m - r)
    (hzero : ∀ j < t, L (p * X ^ j) = 0) (hfail : L (p * X ^ t) ≠ 0) : False := by
  let D := Polynomial.degreeLT K (t - m)
  let H := (momentHankel L m).mulVecLin
  let : FiniteDimensional K D := FiniteDimensional.of_injective
    (Polynomial.degreeLTEquiv K (t - m)).toLinearMap (Polynomial.degreeLTEquiv K (t - m)).injective
  have hproddeg (q : D) : (p * q.val).natDegree ≤ m := by
    have hqd := degreeLT_natDegree_lt (K := K) (by omega : 0 < t - m) q
    have hmul := Polynomial.natDegree_mul_le (p := p) (q := q.val)
    omega
  have hann (q : D) : (fun i : Fin (m + 1) => (p * q.val).coeff i.val) ∈ LinearMap.ker H := by
    apply LinearMap.mem_ker.mpr
    funext j
    change (momentHankel L m).mulVec (fun i => (p * q.val).coeff i.val) j = 0
    rw [hankel_mulVec_coeffs L m _ (hproddeg q), mul_assoc]
    apply recurrence_relations_span L p (t - 1) (fun k hk => hzero k (by omega))
    have hqd := degreeLT_natDegree_lt (K := K) (by omega : 0 < t - m) q
    have hmul := Polynomial.natDegree_mul_le (p := q.val) (q := X ^ j.val)
    simp only [Polynomial.natDegree_X_pow] at hmul
    have := j.isLt
    omega
  let T : D →ₗ[K] LinearMap.ker H := {
    toFun := fun q => ⟨fun i => (p * q.val).coeff i.val, hann q⟩
    map_add' := by
      intro q q'
      apply Subtype.ext
      funext i
      simp [mul_add]
    map_smul' := by
      intro c q
      apply Subtype.ext
      funext i
      simp }
  have hsurj : Function.Surjective T := by
    intro c
    let q := polynomialFromVector m c.val
    have hqdeg : q.natDegree ≤ m := polynomialFromVector_degree m c.val
    have hqann : ∀ j ≤ m, L (q * X ^ j) = 0 := by
      intro j hj
      have h := congrFun (LinearMap.mem_ker.mp c.property) (⟨j, by omega⟩ : Fin (m + 1))
      change (momentHankel L m).mulVec c.val ⟨j, by omega⟩ = 0 at h
      rwa [hankel_mulVec_polynomialFromVector] at h
    obtain ⟨a, ha⟩ := minimal_kernel_divides L m p hp (by omega) hpann hmin q hqdeg hqann
    have haD : a ∈ D := by
      apply Polynomial.mem_degreeLT.mpr
      by_cases ha0 : a = 0
      · simp [ha0]
      · apply (Polynomial.natDegree_lt_iff_degree_lt ha0).mp
        apply kernel_quotient_degree_bound L m t p a hp.ne_zero ha0
        · rwa [← ha]
        · exact ht
        · exact hzero
        · exact hfail
        · intro j hj
          rw [← ha]
          exact hqann j hj
    refine ⟨⟨a, haD⟩, ?_⟩
    apply Subtype.ext
    funext i
    change (p * a).coeff i.val = c.val i
    rw [← ha]
    exact polynomialFromVector_coeff m c.val i
  have hdim : Module.finrank K (LinearMap.ker H) ≤ t - m := by
    have h := LinearMap.finrank_le_finrank_of_surjective hsurj
    simpa only [D, degreeLT_finrank] using h
  have hnull : (momentHankel L m).rank + Module.finrank K (LinearMap.ker H) = m + 1 := by
    simpa [H, Matrix.rank] using LinearMap.finrank_range_add_finrank_ker H
  omega

theorem hankel_short_annihilator (L : K[X] →ₗ[K] K) (m r : ℕ) (hr : r ≤ m)
    (hrank : (momentHankel L m).rank ≤ r) : HasShortAnnihilator L m r := by
  classical
  obtain ⟨p, hp, hpdeg, hpann, hmin⟩ := hankel_minimal_monic_kernel L m r hr hrank
  refine ⟨p, hp, hpdeg, ?_⟩
  intro j hj
  by_contra hfailj
  have hex : ∃ t : ℕ, L (p * X ^ t) ≠ 0 := ⟨j, hfailj⟩
  let t := Nat.find hex
  have htj : t ≤ j := Nat.find_min' hex hfailj
  have hfail : L (p * X ^ t) ≠ 0 := Nat.find_spec hex
  have hzero : ∀ k < t, L (p * X ^ k) = 0 := by
    intro k hk
    exact not_not.mp (Nat.find_min hex hk)
  have ht : m < t := by
    by_contra h
    exact hfail (hpann t (by omega))
  exact hankel_first_failure_impossible L m r t hr hrank p hp hpdeg hpann hmin
    ht (by omega) hzero hfail

end Beta38.Rank
