module

/- Adapted from beta-4-22-irrationality, Beta22/Rank/GenericOddLift.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Rank.Interfaces

@[expose] public section

noncomputable section

namespace Beta38.Rank

open Polynomial

variable {K : Type*} [Field K]

@[simp] theorem oddCompress_coeff (f : K[X]) (j : ℕ) :
    (oddCompress f).coeff j = f.coeff (2 * j + 1) := by
  simp [oddCompress, Polynomial.coeff_contract, Polynomial.coeff_divX, mul_comm]

theorem oddCompress_expand (p : K[X]) : oddCompress (expand K 2 p) = 0 := by
  ext j
  rw [oddCompress_coeff, Polynomial.coeff_expand (by decide)]
  have h : ¬ 2 ∣ 2 * j + 1 := by omega
  simp [h]

theorem divX_X_mul (p : K[X]) : (X * p).divX = p := by
  ext j
  simp [Polynomial.coeff_divX]

theorem divX_mul_formula (f g : K[X]) :
    (f * g).divX = f.divX * g + C (f.coeff 0) * g.divX := by
  conv_lhs => rw [← f.X_mul_divX_add]
  rw [add_mul, Polynomial.divX_add]
  simp [mul_assoc, divX_X_mul, Polynomial.divX_C_mul]

theorem contract_two_smul (a : K) (f : K[X]) :
    contract 2 (a • f) = a • contract 2 f := by
  ext j
  simp [Polynomial.coeff_contract]

theorem oddCompress_mul_expand (f p : K[X]) :
    oddCompress (f * expand K 2 p) = oddCompress f * p := by
  change contract 2 (f * expand K 2 p).divX = contract 2 f.divX * p
  rw [divX_mul_formula, Polynomial.contract_add (by decide),
    Polynomial.contract_mul_expand (by decide)]
  have hz : contract 2 (C (f.coeff 0) * (expand K 2 p).divX) = 0 := by
    rw [← Polynomial.smul_eq_C_mul, contract_two_smul]
    change f.coeff 0 • oddCompress (expand K 2 p) = 0
    rw [oddCompress_expand, smul_zero]
  rw [hz, add_zero]

theorem oddCompress_X_expand (p : K[X]) :
    oddCompress (X * expand K 2 p) = p := by
  change contract 2 (X * expand K 2 p).divX = p
  rw [divX_X_mul]
  exact Polynomial.contract_expand (R := K) (p := 2) (by decide)

def oddLift (L : K[X] →ₗ[K] K) : K[X] →ₗ[K] K := L.comp oddCompress

@[simp] theorem oddLift_apply (L : K[X] →ₗ[K] K) (f : K[X]) :
    oddLift L f = L (oddCompress f) := rfl

theorem oddLift_X_expand (L : K[X] →ₗ[K] K) (p : K[X]) :
    oddLift L (X * expand K 2 p) = L p := by
  simp [oddCompress_X_expand]

theorem oddLift_annihilator (L : K[X] →ₗ[K] K) (p : K[X])
    (hp : ∀ q : K[X], L (p * q) = 0) (f : K[X]) :
    oddLift L (expand K 2 p * f) = 0 := by
  rw [oddLift_apply, mul_comm, oddCompress_mul_expand, mul_comm]
  exact hp _

theorem oddCompress_reflect (f : K[X]) :
    oddCompress (f.comp (-X)) = -oddCompress f := by
  ext j
  rw [oddCompress_coeff]
  have hx : (-X : K[X]) = C (-1) * X := by simp
  rw [hx, Polynomial.comp_C_mul_X_coeff]
  simp [oddCompress_coeff, pow_add, pow_mul]

theorem oddLift_reflect (L : K[X] →ₗ[K] K) (f : K[X]) :
    oddLift L (f.comp (-X)) = -oddLift L f := by
  simp [oddCompress_reflect]

theorem oddCompress_degree_bound (f : K[X]) (d : ℕ)
    (h : f.natDegree ≤ 2 * d + 2) : (oddCompress f).natDegree ≤ d := by
  by_cases hz : oddCompress f = 0
  · simp [hz]
  · have hc : (oddCompress f).coeff (oddCompress f).natDegree ≠ 0 := by
      simpa only [Polynomial.coeff_natDegree] using
        (Polynomial.leadingCoeff_ne_zero.mpr hz)
    rw [oddCompress_coeff] at hc
    have hd := Polynomial.le_natDegree_of_ne_zero hc
    omega

theorem pearsonOp_apply (B q : K[X]) :
    pearsonOp B q = (2 : K) • oddCompress (B * q.comp ((X + 1) ^ 2)) := rfl

theorem pearsonOp_degree (B q : K[X]) (hB : B.natDegree ≤ 41) :
    (pearsonOp B q).natDegree ≤ q.natDegree + 20 := by
  rw [pearsonOp_apply]
  apply (Polynomial.natDegree_smul_le _ _).trans
  apply oddCompress_degree_bound
  have h1 := Polynomial.natDegree_mul_le (p := B) (q := q.comp ((X + 1) ^ 2))
  have h2 := Polynomial.natDegree_comp_le (p := q) (q := (X + 1) ^ 2)
  have h3 : (((X : K[X]) + 1) ^ 2).natDegree = 2 := by
    simp
  rw [h3] at h2
  omega

theorem pearsonOp_monomial_degree (B : K[X]) (hB : B.natDegree ≤ 41) (k : ℕ) :
    (pearsonOp B (X ^ k)).natDegree ≤ k + 20 := by
  simpa using pearsonOp_degree B (X ^ k) hB

theorem pearsonOp_observation (B q : K[X]) (L : K[X] →ₗ[K] K) :
    L (pearsonOp B q) = 2 * oddLift L (B * q.comp ((X + 1) ^ 2)) := by
  simp [pearsonOp_apply, smul_eq_mul]

theorem pearsonOp_test_zero [CharZero K] (B : K[X]) (L : K[X] →ₗ[K] K) (j : ℕ)
    (h : L (pearsonOp B (X ^ j)) = 0) :
    oddLift L (B * ((X + 1) ^ 2) ^ j) = 0 := by
  rw [pearsonOp_observation] at h
  have h2 : (2 : K) ≠ 0 := by norm_num
  simpa using (mul_eq_zero.mp h).resolve_left h2

section Orbit

variable {V : Type*} [AddCommGroup V] [Module K V]

theorem observe_aeval (T : Module.End K V) (v : V) (L : V →ₗ[K] K) (p : K[X]) :
    L ((aeval T p) v) =
      ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * L ((T ^ j) v) := by
  rw [Polynomial.aeval_eq_sum_range]
  simp [LinearMap.sum_apply]

theorem observe_powers_zero [FiniteDimensional K V]
    (T : Module.End K V) (v : V) (L : V →ₗ[K] K)
    (h : ∀ j < Module.finrank K V, L ((T ^ j) v) = 0) :
    ∀ j : ℕ, L ((T ^ j) v) = 0 := by
  intro j
  by_cases hd : Module.finrank K V = 0
  · have : Subsingleton V := (Module.finrank_zero_iff).mp hd
    have hv : (T ^ j) v = 0 := Subsingleton.elim _ _
    simp [hv]
  · rw [T.pow_eq_aeval_mod_charpoly j, observe_aeval]
    apply Finset.sum_eq_zero
    intro i hi
    have hcp : T.charpoly ≠ 1 := by
      intro heq
      have heq' := T.charpoly_natDegree
      rw [heq, Polynomial.natDegree_one] at heq'
      exact hd heq'.symm
    have hdeg := Polynomial.natDegree_modByMonic_lt (X ^ j) T.charpoly_monic hcp
    rw [T.charpoly_natDegree] at hdeg
    have hi' : i < Module.finrank K V := by
      have := Finset.mem_range.mp hi
      omega
    simp [h i hi']

end Orbit

def recurrenceExtension (L : K[X] →ₗ[K] K) (p : K[X]) : K[X] →ₗ[K] K :=
  L.comp (Polynomial.modByMonicHom p)

@[simp] theorem recurrenceExtension_apply (L : K[X] →ₗ[K] K) (p q : K[X]) :
    recurrenceExtension L p q = L (q %ₘ p) := rfl

theorem recurrenceExtension_annihilates (L : K[X] →ₗ[K] K)
    {p : K[X]} (hp : p.Monic) (q : K[X]) :
    recurrenceExtension L p (p * q) = 0 := by
  rw [recurrenceExtension_apply, (Polynomial.modByMonic_eq_zero_iff_dvd hp).2
    (dvd_mul_right p q), map_zero]

theorem recurrence_relations_span (L : K[X] →ₗ[K] K) (p : K[X]) (b : ℕ)
    (h : ∀ j ≤ b, L (p * X ^ j) = 0) (q : K[X])
    (hq : q.natDegree ≤ b) : L (p * q) = 0 := by
  conv_lhs => rw [q.as_sum_range_C_mul_X_pow]
  rw [Finset.mul_sum, map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  have hi' : i ≤ b := by
    have := Finset.mem_range.mp hi
    omega
  rw [show p * (C (q.coeff i) * X ^ i) =
    q.coeff i • (p * X ^ i) by simp [Polynomial.smul_eq_C_mul, mul_left_comm]]
  simp [h i hi']

theorem recurrenceExtension_agrees (L : K[X] →ₗ[K] K)
    {p : K[X]} (hp : p.Monic) (b : ℕ)
    (h : ∀ j ≤ b, L (p * X ^ j) = 0) (q : K[X])
    (hq : q.natDegree ≤ b + p.natDegree) :
    recurrenceExtension L p q = L q := by
  have hdiv : (q /ₘ p).natDegree ≤ b := by
    rw [Polynomial.natDegree_divByMonic q hp]
    omega
  have hz := recurrence_relations_span L p b h (q /ₘ p) hdiv
  have heq := congrArg L (Polynomial.modByMonic_add_div q p)
  simpa [recurrenceExtension_apply, map_add, hz] using heq

def quotientObservation (L : K[X] →ₗ[K] K) {p : K[X]} (hp : p.Monic) :
    AdjoinRoot p →ₗ[K] K := L.comp (AdjoinRoot.modByMonicHom hp)

theorem quotientObservation_mk (L : K[X] →ₗ[K] K) {p : K[X]} (hp : p.Monic)
    (hann : ∀ q : K[X], L (p * q) = 0) (f : K[X]) :
    quotientObservation L hp (AdjoinRoot.mk p f) = L f := by
  change L (f %ₘ p) = L f
  have heq := congrArg L (Polynomial.modByMonic_add_div f p)
  simpa [map_add, hann] using heq

theorem annihilator_propagates_tests (L : K[X] →ₗ[K] K) {p : K[X]}
    (hp : p.Monic) (hann : ∀ f : K[X], L (p * f) = 0)
    (A q : K[X]) (h : ∀ j < p.natDegree, L (A * q ^ j) = 0) :
    ∀ j : ℕ, L (A * q ^ j) = 0 := by
  let := hp.finite_adjoinRoot
  let T : Module.End K (AdjoinRoot p) :=
    Algebra.lmul K (AdjoinRoot p) (AdjoinRoot.mk p q)
  let v : AdjoinRoot p := AdjoinRoot.mk p A
  let obs : AdjoinRoot p →ₗ[K] K := quotientObservation L hp
  have hdim : Module.finrank K (AdjoinRoot p) = p.natDegree := by
    exact (AdjoinRoot.powerBasis' hp).finrank
  have hformula (j : ℕ) : obs ((T ^ j) v) = L (A * q ^ j) := by
    change quotientObservation L hp
      (((Algebra.lmul K (AdjoinRoot p) (AdjoinRoot.mk p q)) ^ j)
        (AdjoinRoot.mk p A)) = _
    rw [← map_pow]
    change quotientObservation L hp
      ((AdjoinRoot.mk p q) ^ j * AdjoinRoot.mk p A) = _
    rw [← map_pow, ← map_mul, quotientObservation_mk L hp hann, mul_comm]
  have hzero : ∀ j < Module.finrank K (AdjoinRoot p), obs ((T ^ j) v) = 0 := by
    intro j hj
    rw [hformula]
    exact h j (by simpa [hdim] using hj)
  intro j
  rw [← hformula]
  exact observe_powers_zero T v obs hzero j

theorem oddLift_propagates_tests (L : K[X] →ₗ[K] K) {p : K[X]}
    (hp : p.Monic) (hann : ∀ f : K[X], L (p * f) = 0)
    (A q : K[X])
    (h : ∀ j < 2 * p.natDegree, oddLift L (A * q ^ j) = 0) :
    ∀ j : ℕ, oddLift L (A * q ^ j) = 0 := by
  apply annihilator_propagates_tests (oddLift L)
    (hp.expand (by decide : 0 < 2)) (oddLift_annihilator L p hann) A q
  intro j hj
  apply h j
  simpa [Polynomial.natDegree_expand, mul_comm] using hj

end Beta38.Rank
