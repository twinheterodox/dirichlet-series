module

/- Adapted from beta-4-22-irrationality, Beta22/Rank/ClassifyJets.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Rank.Interfaces
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

noncomputable section

namespace Beta38.Rank.PE

open Polynomial

section Field

variable {K : Type*} [Field K]

theorem linearFunctional_zero_of_powers (L : K[X] →ₗ[K] K)
    (h : ∀ j : ℕ, L (X ^ j) = 0) : L = 0 := by
  apply LinearMap.ext
  intro q
  rw [q.as_sum_range_C_mul_X_pow, map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [← Polynomial.smul_eq_C_mul, map_smul, h j, smul_zero]

def JetBound (U : K[X] →ₗ[K] K) (d : ℕ) : Prop :=
  ∀ k : ℕ, d < k → U (X ^ k) = 0

def jetMultiply (a : K[X]) (U : K[X] →ₗ[K] K) : K[X] →ₗ[K] K where
  toFun f := U (a * f)
  map_add' f g := by simp [mul_add]
  map_smul' c f := by simp

@[simp] theorem jetMultiply_apply (a : K[X]) (U : K[X] →ₗ[K] K) (f : K[X]) :
    jetMultiply a U f = U (a * f) := rfl

theorem jetBound_vanishes_multiple (U : K[X] →ₗ[K] K) (d : ℕ)
    (hU : JetBound U d) (b : K[X]) (k : ℕ) (hk : d < k) :
    U (b * X ^ k) = 0 := by
  conv_lhs => rw [b.as_sum_range_C_mul_X_pow]
  rw [Finset.sum_mul, map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [mul_assoc, ← pow_add, ← Polynomial.smul_eq_C_mul, map_smul]
  rw [hU (j + k) (by omega), smul_zero]

theorem jetBound_top_multiply (U : K[X] →ₗ[K] K) (d : ℕ)
    (hU : JetBound U d) (b : K[X]) :
    U (b * X ^ d) = b.coeff 0 * U (X ^ d) := by
  have hz : U ((X * b.divX) * X ^ d) = 0 := by
    have heq : (X * b.divX) * X ^ d = b.divX * X ^ (d + 1) := by
      rw [pow_succ]
      ring
    simp only [heq]
    exact jetBound_vanishes_multiple U d hU b.divX (d + 1) (by omega)
  conv_lhs => rw [← b.X_mul_divX_add]
  rw [add_mul, map_add, hz, zero_add, ← Polynomial.smul_eq_C_mul, map_smul]
  rfl

theorem odd_functional_even_moment [CharZero K] (U : K[X] →ₗ[K] K)
    (hreflect : ∀ f : K[X], U (f.comp (-X)) = -U f)
    (j : ℕ) (hj : Even j) : U (X ^ j) = 0 := by
  have href := hreflect (X ^ j)
  have heq : (X ^ j : K[X]).comp (-X) = X ^ j := by
    simp [Polynomial.pow_comp, hj.neg_pow]
  rw [heq] at href
  have hz : (2 : K) * U (X ^ j) = 0 := by
    rw [two_mul, add_eq_zero_iff_eq_neg]
    exact href
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

theorem jetMultiply_unit_kernel (d : ℕ) (U : K[X] →ₗ[K] K)
    (hU : JetBound U d) (b : K[X]) (hb : b.coeff 0 ≠ 0)
    (hzero : jetMultiply b U = 0) : U = 0 := by
  have htop : U (X ^ d) = 0 := by
    have h := LinearMap.congr_fun hzero (X ^ d)
    change U (b * X ^ d) = 0 at h
    rw [jetBound_top_multiply U d hU b] at h
    exact (mul_eq_zero.mp h).resolve_left hb
  induction d generalizing U with
  | zero =>
      apply linearFunctional_zero_of_powers
      intro j
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · exact htop
      · exact hU j hj
  | succ d ih =>
      have hsmall : JetBound U d := by
        intro j hj
        by_cases h : j = d + 1
        · simpa [h] using htop
        · exact hU j (by omega)
      have htop' : U (X ^ d) = 0 := by
        have h := LinearMap.congr_fun hzero (X ^ d)
        change U (b * X ^ d) = 0 at h
        rw [jetBound_top_multiply U d hsmall b] at h
        exact (mul_eq_zero.mp h).resolve_left hb
      exact ih U hsmall hzero htop'

def jetAt (a : K) (U : K[X] →ₗ[K] K) : K[X] →ₗ[K] K :=
  U.comp (Polynomial.taylor a)

@[simp] theorem jetAt_apply (a : K) (U : K[X] →ₗ[K] K) (f : K[X]) :
    jetAt a U f = U (Polynomial.taylor a f) := rfl

theorem jetAt_zero_iff (a : K) (U : K[X] →ₗ[K] K) : jetAt a U = 0 ↔ U = 0 := by
  constructor
  · intro h
    apply LinearMap.ext
    intro f
    have h' := LinearMap.congr_fun h (Polynomial.taylor (-a) f)
    simpa [jetAt, Polynomial.taylor_taylor] using h'
  · rintro rfl
    simp [jetAt]

theorem jetAt_multiply (a : K) (U : K[X] →ₗ[K] K) (q : K[X]) :
    jetMultiply q (jetAt a U) = jetAt a (jetMultiply (Polynomial.taylor a q) U) := by
  apply LinearMap.ext
  intro f
  simp [jetMultiply_apply]

theorem jetAt_annihilates (a : K) (U : K[X] →ₗ[K] K) (d : ℕ)
    (hU : JetBound U d) (f : K[X]) :
    jetAt a U ((X - C a) ^ (d + 1) * f) = 0 := by
  simp only [jetAt_apply, Polynomial.taylor_mul, Polynomial.taylor_pow,
    map_sub, Polynomial.taylor_X, Polynomial.taylor_C, add_sub_cancel_right]
  rw [mul_comm]
  exact jetBound_vanishes_multiple U d hU (Polynomial.taylor a f) (d + 1) (by omega)

theorem jetAt_vanishes_divisible (a : K) (U : K[X] →ₗ[K] K) (d : ℕ)
    (hU : JetBound U d) (f : K[X]) (hdiv : (X - C a) ^ (d + 1) ∣ f) :
    jetAt a U f = 0 := by
  obtain ⟨g, rfl⟩ := hdiv
  exact jetAt_annihilates a U d hU g

theorem finite_jets_sum_zero (s : Finset K) (U : K → K[X] →ₗ[K] K) (d : K → ℕ)
    (hU : ∀ a ∈ s, JetBound (U a) (d a))
    (hsum : ∑ a ∈ s, jetAt a (U a) = 0) : ∀ a ∈ s, U a = 0 := by
  classical
  intro a ha
  let q : K[X] := ∏ b ∈ s.erase a, (X - C b) ^ (d b + 1)
  have hq (b : K) (hb : b ∈ s) (hne : b ≠ a) : (X - C b) ^ (d b + 1) ∣ q := by
    exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hne, hb⟩)
  have hpoint : jetMultiply q (jetAt a (U a)) = 0 := by
    apply LinearMap.ext
    intro f
    have h := LinearMap.congr_fun hsum (q * f)
    simp only [LinearMap.sum_apply, LinearMap.zero_apply] at h
    rw [Finset.sum_eq_single a] at h
    · exact h
    · intro b hb hne
      exact jetAt_vanishes_divisible b (U b) (d b) (hU b hb) (q * f)
        (dvd_mul_of_dvd_left (hq b hb hne) f)
    · exact fun hnot => False.elim (hnot ha)
  rw [jetAt_multiply, jetAt_zero_iff] at hpoint
  have hconstant : (Polynomial.taylor a q).coeff 0 ≠ 0 := by
    rw [Polynomial.taylor_coeff_zero]
    simp only [q, Polynomial.eval_prod, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    apply Finset.prod_ne_zero_iff.mpr
    intro b hb
    exact pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hb).1))
  exact jetMultiply_unit_kernel (d a) (U a) (hU a ha) _ hconstant hpoint

def Annihilates (L : K[X] →ₗ[K] K) (p : K[X]) : Prop :=
  ∀ f : K[X], L (p * f) = 0

theorem annihilator_coprime_split (L : K[X] →ₗ[K] K) (a b : K[X])
    (hab : IsCoprime a b) (hL : Annihilates L (a * b)) :
    ∃ L₁ L₂ : K[X] →ₗ[K] K,
      L = L₁ + L₂ ∧ Annihilates L₁ a ∧ Annihilates L₂ b := by
  obtain ⟨r, s, hrs⟩ := hab
  refine ⟨jetMultiply (s * b) L, jetMultiply (r * a) L, ?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro f
    simp only [LinearMap.add_apply, jetMultiply_apply]
    rw [← map_add, ← add_mul, add_comm (s * b) (r * a), hrs, one_mul]
  · intro f
    change L (s * b * (a * f)) = 0
    rw [show s * b * (a * f) = (a * b) * (s * f) by ring]
    exact hL (s * f)
  · intro f
    change L (r * a * (b * f)) = 0
    rw [show r * a * (b * f) = (a * b) * (r * f) by ring]
    exact hL (r * f)

theorem annihilator_product_decomposition {ι : Type*} (s : Finset ι)
    (p : ι → K[X])
    (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → IsCoprime (p a) (p b))
    (L : K[X] →ₗ[K] K) (hL : Annihilates L (∏ a ∈ s, p a)) :
    ∃ V : ι → K[X] →ₗ[K] K,
      L = ∑ a ∈ s, V a ∧ ∀ a ∈ s, Annihilates (V a) (p a) := by
  classical
  induction s using Finset.induction_on generalizing L with
  | empty =>
      refine ⟨fun _ => 0, ?_, by simp⟩
      simp only [Finset.sum_empty]
      apply LinearMap.ext
      intro f
      simpa [Annihilates] using hL f
  | @insert a s ha ih =>
      have hcop' : IsCoprime (p a) (∏ b ∈ s, p b) := by
        apply IsCoprime.prod_right
        intro b hb
        exact hcop a (by simp) b (by simp [hb]) (by aesop)
      have hL' : Annihilates L (p a * ∏ b ∈ s, p b) := by
        simpa [Finset.prod_insert ha] using hL
      obtain ⟨L₁, L₂, hadd, h₁, h₂⟩ := annihilator_coprime_split L _ _ hcop' hL'
      obtain ⟨V, hV, hann⟩ := ih (fun b hb c hc hbc =>
        hcop b (by simp [hb]) c (by simp [hc]) hbc) L₂ h₂
      refine ⟨Function.update V a L₁, ?_, ?_⟩
      · rw [Finset.sum_insert ha]
        simp only [Function.update_self]
        rw [hadd, hV]
        congr 1
        apply Finset.sum_congr rfl
        intro b hb
        simp [Function.update_of_ne (show b ≠ a by aesop)]
      · intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb
        · simpa using h₁
        · simpa [Function.update_of_ne (show b ≠ a by aesop)] using hann b hb

theorem annihilator_root_power_jet (a : K) (n : ℕ) (L : K[X] →ₗ[K] K)
    (hL : Annihilates L ((X - C a) ^ n)) :
    JetBound (jetAt (-a) L) n ∧ L = jetAt a (jetAt (-a) L) := by
  constructor
  · intro j hj
    simp only [jetAt_apply, Polynomial.taylor_X_pow, map_neg, ← sub_eq_add_neg]
    have hn : n ≤ j := by omega
    have heq : (X - C a) ^ j = (X - C a) ^ n * (X - C a) ^ (j - n) := by
      rw [← pow_add, Nat.add_sub_of_le hn]
    rw [heq]
    exact hL _
  · apply LinearMap.ext
    intro f
    simp [Polynomial.taylor_taylor]

theorem root_product_jet_decomposition (s : Finset K) (n : K → ℕ)
    (L : K[X] →ₗ[K] K)
    (hL : Annihilates L (∏ a ∈ s, (X - C a) ^ (n a))) :
    ∃ V : K → K[X] →ₗ[K] K,
      L = ∑ a ∈ s, jetAt a (V a) ∧ ∀ a ∈ s, JetBound (V a) (n a) := by
  have hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b →
      IsCoprime ((X - C a) ^ (n a)) ((X - C b) ^ (n b)) := by
    intro a _ b _ hab
    exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (sub_ne_zero.mpr hab).isUnit).pow
  obtain ⟨W, hW, hann⟩ := annihilator_product_decomposition s _ hcop L hL
  refine ⟨fun a => jetAt (-a) (W a), ?_, ?_⟩
  · rw [hW]
    apply Finset.sum_congr rfl
    intro a ha
    exact (annihilator_root_power_jet a (n a) (W a) (hann a ha)).2
  · intro a ha
    exact (annihilator_root_power_jet a (n a) (W a) (hann a ha)).1

theorem finite_functional_jet_decomposition (p : K[X]) (hp : p ≠ 0)
    (hsplit : p.Splits) (L : K[X] →ₗ[K] K) (hL : Annihilates L p) :
    ∃ (s : Finset K) (d : K → ℕ) (V : K → K[X] →ₗ[K] K),
      L = ∑ a ∈ s, jetAt a (V a) ∧ ∀ a ∈ s, JetBound (V a) (d a) := by
  classical
  have hprod : Annihilates L (∏ a ∈ p.roots.toFinset,
      (X - C a) ^ (p.rootMultiplicity a)) := by
    intro f
    have h := hL f
    conv_lhs at h => rw [hsplit.eq_prod_roots, Polynomial.prod_multiset_root_eq_finset_root]
    rw [mul_assoc, ← Polynomial.smul_eq_C_mul, map_smul] at h
    exact (smul_eq_zero.mp h).resolve_left (Polynomial.leadingCoeff_ne_zero.mpr hp)
  obtain ⟨V, hV, hbound⟩ := root_product_jet_decomposition p.roots.toFinset
    (fun a => p.rootMultiplicity a) L hprod
  exact ⟨p.roots.toFinset, (fun a => p.rootMultiplicity a), V, hV, hbound⟩

theorem jetMultiply_mul (a b : K[X]) (U : K[X] →ₗ[K] K) :
    jetMultiply a (jetMultiply b U) = jetMultiply (a * b) U := by
  apply LinearMap.ext
  intro f
  simp only [jetMultiply_apply]
  congr 1
  ring

theorem jetMultiply_comm (a b : K[X]) (U : K[X] →ₗ[K] K) :
    jetMultiply a (jetMultiply b U) = jetMultiply b (jetMultiply a U) := by
  rw [jetMultiply_mul, jetMultiply_mul, mul_comm]

theorem jetBound_multiply (U : K[X] →ₗ[K] K) (d : ℕ)
    (hU : JetBound U d) (a : K[X]) : JetBound (jetMultiply a U) d := by
  intro k hk
  exact jetBound_vanishes_multiple U d hU a k hk

theorem jetBound_sub (U V : K[X] →ₗ[K] K) (d : ℕ)
    (hU : JetBound U d) (hV : JetBound V d) : JetBound (U - V) d := by
  intro k hk
  simp [hU k hk, hV k hk]

theorem jet_transport_chain (V : ℕ → K[X] →ₗ[K] K) (a b : ℕ → K[X]) (N : ℕ)
    (hstep : ∀ j < N, jetMultiply (a j) (V j) = jetMultiply (b j) (V (j + 1))) :
    jetMultiply (∏ j ∈ Finset.range N, a j) (V 0) =
      jetMultiply (∏ j ∈ Finset.range N, b j) (V N) := by
  induction N with
  | zero => simp [jetMultiply]
  | succ N ih =>
      have hi := ih (fun j hj => hstep j (by omega))
      rw [Finset.prod_range_succ, Finset.prod_range_succ,
        ← jetMultiply_mul, jetMultiply_comm, hi, jetMultiply_comm,
        hstep N (by omega), jetMultiply_comm, jetMultiply_mul, mul_comm]

theorem jet_annihilator_order_bound (U : K[X] →ₗ[K] K) (d t : ℕ)
    (hU : JetBound U d) (u : K[X]) (hu : u.coeff 0 ≠ 0)
    (hkill : jetMultiply (X ^ t * u) U = 0) :
    ∀ k : ℕ, t ≤ k → U (X ^ k) = 0 := by
  have hz : jetMultiply (X ^ t) U = 0 := by
    apply jetMultiply_unit_kernel d _ (jetBound_multiply U d hU (X ^ t)) u hu
    rw [jetMultiply_mul, mul_comm]
    exact hkill
  intro k hk
  have h := LinearMap.congr_fun hz (X ^ (k - t))
  simpa [jetMultiply_apply, ← pow_add, Nat.add_sub_of_le hk] using h

abbrev JetFamily (K : Type*) [Field K] := K →₀ (K[X] →ₗ[K] K)

def realizeJets : JetFamily K →ₗ[K] (K[X] →ₗ[K] K) :=
  Finsupp.lsum K (fun a => LinearMap.lcomp K K (Polynomial.taylor a))

@[simp] theorem realizeJets_single (a : K) (U : K[X] →ₗ[K] K) :
    realizeJets (Finsupp.single a U) = jetAt a U := by
  rw [realizeJets, Finsupp.lsum_single]
  rfl

def JetsBound (J : JetFamily K) (d : ℕ) : Prop := ∀ a : K, JetBound (J a) d

theorem realizeJets_zero (J : JetFamily K) (d : ℕ) (hJ : JetsBound J d)
    (hz : realizeJets J = 0) : J = 0 := by
  classical
  have hsum : ∑ a ∈ J.support, jetAt a (J a) = 0 := hz
  have hall := finite_jets_sum_zero J.support (fun a => J a) (fun _ => d)
    (fun a _ => hJ a) hsum
  apply Finsupp.ext
  intro a
  by_cases ha : a ∈ J.support
  · exact hall a ha
  · exact Finsupp.notMem_support_iff.mp ha

theorem realizeJets_injective (J J' : JetFamily K) (d : ℕ)
    (hJ : JetsBound J d) (hJ' : JetsBound J' d)
    (heq : realizeJets J = realizeJets J') : J = J' := by
  apply sub_eq_zero.mp
  apply realizeJets_zero (J - J') d
  · intro a
    exact jetBound_sub (J a) (J' a) d (hJ a) (hJ' a)
  · rw [show realizeJets (J - J') = realizeJets J - realizeJets J' from
      (realizeJets (K := K)).map_sub J J', heq, sub_self]

def jetMulMap (p : K[X]) : (K[X] →ₗ[K] K) →ₗ[K] (K[X] →ₗ[K] K) where
  toFun := jetMultiply p
  map_add' U V := by ext f; simp [jetMultiply_apply]
  map_smul' c U := by ext f; simp [jetMultiply_apply]

def weightedJets (A : K[X]) : JetFamily K →ₗ[K] JetFamily K :=
  Finsupp.lsum K (fun a => (Finsupp.lsingle a).comp
    (jetMulMap (Polynomial.taylor a A)))

@[simp] theorem weightedJets_single (A : K[X]) (a : K) (U : K[X] →ₗ[K] K) :
    weightedJets A (Finsupp.single a U) =
      Finsupp.single a (jetMultiply (Polynomial.taylor a A) U) := by
  simp [weightedJets, Finsupp.lsum_single, jetMulMap]

@[simp] theorem weightedJets_apply (A : K[X]) (J : JetFamily K) (a : K) :
    weightedJets A J a = jetMultiply (Polynomial.taylor a A) (J a) := by
  classical
  have h : (Finsupp.lapply a).comp (weightedJets A) =
      (jetMulMap (Polynomial.taylor a A)).comp (Finsupp.lapply a) := by
    apply Finsupp.lhom_ext
    intro b U
    by_cases hab : a = b
    · subst b
      simp [jetMulMap]
    · simp [hab, jetMulMap]
      rfl
  exact LinearMap.congr_fun h J

theorem weightedJets_bound (A : K[X]) (J : JetFamily K) (d : ℕ)
    (hJ : JetsBound J d) : JetsBound (weightedJets A J) d := by
  intro a
  rw [weightedJets_apply]
  exact jetBound_multiply (J a) d (hJ a) _

theorem realizeJets_weighted (A : K[X]) (J : JetFamily K) :
    realizeJets (weightedJets A J) = jetMultiply A (realizeJets J) := by
  have h : realizeJets.comp (weightedJets A) = (jetMulMap A).comp realizeJets := by
    apply Finsupp.lhom_ext
    intro a U
    simp only [LinearMap.comp_apply, weightedJets_single, realizeJets_single]
    exact (jetAt_multiply a U A).symm
  exact LinearMap.congr_fun h J

def shiftJets (c : K) : JetFamily K →ₗ[K] JetFamily K :=
  Finsupp.lmapDomain _ K (fun a => a + c)

@[simp] theorem shiftJets_single (c a : K) (U : K[X] →ₗ[K] K) :
    shiftJets c (Finsupp.single a U) = Finsupp.single (a + c) U := by
  simp [shiftJets]

@[simp] theorem shiftJets_apply (c : K) (J : JetFamily K) (a : K) :
    shiftJets c J a = J (a - c) := by
  have h := Finsupp.mapDomain_apply_of_injective (fun x y (h : x + c = y + c) => add_right_cancel h) J (a - c)
  simpa [shiftJets, Finsupp.lmapDomain_apply] using h

theorem shiftJets_bound (c : K) (J : JetFamily K) (d : ℕ)
    (hJ : JetsBound J d) : JetsBound (shiftJets c J) d := by
  intro a
  rw [shiftJets_apply]
  exact hJ _

theorem realizeJets_shift (c : K) (J : JetFamily K) :
    realizeJets (shiftJets c J) = (realizeJets J).comp (Polynomial.taylor c) := by
  have h : realizeJets.comp (shiftJets c) =
      (LinearMap.lcomp K K (Polynomial.taylor c)).comp realizeJets := by
    apply Finsupp.lhom_ext
    intro a U
    simp only [LinearMap.comp_apply, shiftJets_single, realizeJets_single,
      LinearMap.lcomp_apply']
    apply LinearMap.ext
    intro f
    simp [jetAt, Polynomial.taylor_taylor]
  exact LinearMap.congr_fun h J

def polynomialReflect : K[X] →ₗ[K] K[X] where
  toFun f := f.comp (-X)
  map_add' _ _ := Polynomial.add_comp
  map_smul' _ _ := by simp

def reflectJetMap : (K[X] →ₗ[K] K) →ₗ[K] (K[X] →ₗ[K] K) :=
  LinearMap.lcomp K K polynomialReflect

@[simp] theorem reflectJetMap_apply (U : K[X] →ₗ[K] K) (f : K[X]) :
    reflectJetMap U f = U (f.comp (-X)) := rfl

def reflectedJets : JetFamily K →ₗ[K] JetFamily K :=
  (Finsupp.lmapDomain _ K (fun a : K => -a)).comp
    (Finsupp.mapRange.linearMap reflectJetMap)

@[simp] theorem reflectedJets_single (a : K) (U : K[X] →ₗ[K] K) :
    reflectedJets (Finsupp.single a U) = Finsupp.single (-a) (reflectJetMap U) := by
  simp [reflectedJets]

@[simp] theorem reflectedJets_apply (J : JetFamily K) (a : K) :
    reflectedJets J a = reflectJetMap (J (-a)) := by
  have h := Finsupp.mapDomain_apply_of_injective (neg_injective : Function.Injective (fun a : K => -a))
    ((Finsupp.mapRange.linearMap reflectJetMap) J) (-a)
  simpa [reflectedJets, Finsupp.lmapDomain_apply] using h

theorem reflectJetMap_bound (U : K[X] →ₗ[K] K) (d : ℕ) (hU : JetBound U d) :
    JetBound (reflectJetMap U) d := by
  intro k hk
  rw [reflectJetMap_apply]
  rcases Nat.even_or_odd k with heven | hodd
  · simp [Polynomial.pow_comp, heven.neg_pow, hU k hk]
  · simp [Polynomial.pow_comp, hodd.neg_pow, hU k hk]

theorem reflectedJets_bound (J : JetFamily K) (d : ℕ) (hJ : JetsBound J d) :
    JetsBound (reflectedJets J) d := by
  intro a
  rw [reflectedJets_apply]
  exact reflectJetMap_bound _ d (hJ _)

theorem realizeJets_reflected (J : JetFamily K) :
    realizeJets (reflectedJets J) = reflectJetMap (realizeJets J) := by
  have h : (realizeJets (K := K)).comp reflectedJets = reflectJetMap.comp realizeJets := by
    apply Finsupp.lhom_ext
    intro a U
    simp only [LinearMap.comp_apply, reflectedJets_single, realizeJets_single]
    apply LinearMap.ext
    intro f
    simp only [jetAt_apply, reflectJetMap_apply, Polynomial.taylor_apply,
      Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp,
      Polynomial.C_comp, Polynomial.neg_comp]
    congr 2
    simp [add_comm]
  exact LinearMap.congr_fun h J

theorem finite_functional_jet_family (p : K[X]) (hp : p ≠ 0) (hsplit : p.Splits)
    (U : K[X] →ₗ[K] K) (hU : Annihilates U p) :
    ∃ (J : JetFamily K) (d : ℕ), realizeJets J = U ∧ JetsBound J d := by
  classical
  obtain ⟨s, b, V, hV, hbound⟩ := finite_functional_jet_decomposition p hp hsplit U hU
  let J : JetFamily K := ∑ a ∈ s, Finsupp.single a (V a)
  have hJ (a : K) : J a = if a ∈ s then V a else 0 := by
    simp [J, Finsupp.single_apply]
  refine ⟨J, s.sup b, ?_, ?_⟩
  · dsimp [J]
    rw [map_sum]
    simp only [realizeJets_single]
    exact hV.symm
  · intro a k hk
    rw [hJ]
    split_ifs with ha
    · exact hbound a ha k (lt_of_le_of_lt (Finset.le_sup ha) hk)
    · rfl

end Field

section Pearson

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem _root_.Beta38.Rank.IsFinitePearson.sub (A : K[X]) (U V : K[X] →ₗ[K] K)
    (hU : IsFinitePearson A U) (hV : IsFinitePearson A V) :
    IsFinitePearson A (U - V) := by
  obtain ⟨p, hp, hpU⟩ := hU.1
  obtain ⟨q, hq, hqV⟩ := hV.1
  refine ⟨⟨p * q, mul_ne_zero hp hq, ?_⟩, ?_, ?_⟩
  · intro f
    change U ((p * q) * f) - V ((p * q) * f) = 0
    have h₁ : U ((p * q) * f) = 0 := by rw [mul_assoc]; exact hpU _
    have h₂ : V ((p * q) * f) = 0 := by rw [mul_comm p q, mul_assoc]; exact hqV _
    rw [h₁, h₂, sub_self]
  · intro f
    simp only [LinearMap.sub_apply, hU.2.1, hV.2.1]
    ring
  · intro f
    simp [hU.2.2 f, hV.2.2 f]

omit [CharZero K] in
theorem _root_.Beta38.Rank.IsFinitePearson.smul (A : K[X]) (U : K[X] →ₗ[K] K)
    (hU : IsFinitePearson A U) (c : K) : IsFinitePearson A (c • U) := by
  obtain ⟨p, hp, hann⟩ := hU.1
  refine ⟨⟨p, hp, ?_⟩, ?_, ?_⟩
  · intro f
    simp [hann f]
  · intro f
    simp [hU.2.1 f]
  · intro f
    simp [hU.2.2 f]

omit [CharZero K] in
theorem _root_.Beta38.Rank.IsFinitePearson.add (A : K[X]) (U V : K[X] →ₗ[K] K)
    (hU : IsFinitePearson A U) (hV : IsFinitePearson A V) :
    IsFinitePearson A (U + V) := by
  have h := IsFinitePearson.sub A U ((-1 : K) • V) hU (hV.smul A V (-1))
  have heq : U - (-1 : K) • V = U + V := by
    apply LinearMap.ext
    intro f
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
    ring
  rwa [heq] at h

def finitePearsonSpace (A : K[X]) : Submodule K (K[X] →ₗ[K] K) where
  carrier := {U | IsFinitePearson A U}
  zero_mem' := by exact ⟨⟨1, one_ne_zero, by simp⟩, by simp, by simp⟩
  add_mem' := fun hU hV => IsFinitePearson.add A _ _ hU hV
  smul_mem' := fun c _ hU => IsFinitePearson.smul A _ hU c

theorem even_tests_iff_odd_reflection (W : K[X] →ₗ[K] K) :
    (∀ q : K[X], W (q.comp (X ^ 2)) = 0) ↔
      (∀ f : K[X], W (f.comp (-X)) = -W f) := by
  constructor
  · intro h f
    conv_lhs => rw [f.as_sum_range_C_mul_X_pow]
    conv_rhs => rw [f.as_sum_range_C_mul_X_pow]
    simp only [Polynomial.sum_comp, ← Polynomial.smul_eq_C_mul,
      map_sum, map_smul, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rcases Nat.even_or_odd j with hj | hj
    · obtain ⟨a, ha⟩ := hj
      have hz := h (X ^ a)
      have heq : (X ^ a : K[X]).comp (X ^ 2) = X ^ j := by
        simp only [Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul]
        congr 1
        omega
      rw [heq] at hz
      have heven : Even j := ⟨a, ha⟩
      simp [heven.neg_pow, hz]
    · simp [hj.neg_pow]
  · intro h q
    have href := h (q.comp (X ^ 2))
    have heq : (q.comp (X ^ 2)).comp (-X) = q.comp (X ^ 2) := by
      rw [Polynomial.comp_assoc]
      congr 1
      simp
    rw [heq] at href
    have hz : (2 : K) * W (q.comp (X ^ 2)) = 0 := by
      rw [two_mul, add_eq_zero_iff_eq_neg]
      exact href
    exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

def translatedFunctional (W : K[X] →ₗ[K] K) : K[X] →ₗ[K] K where
  toFun f := W (f.comp (X + 1))
  map_add' f g := by simp
  map_smul' c f := by simp

theorem shifted_even_tests_iff_affine_reflection (W : K[X] →ₗ[K] K) :
    (∀ q : K[X], W (q.comp ((X + 1) ^ 2)) = 0) ↔
      (∀ f : K[X], W (f.comp (-X - 2)) = -W f) := by
  have ht (q : K[X]) :
      translatedFunctional W (q.comp (X ^ 2)) = W (q.comp ((X + 1) ^ 2)) := by
    change W ((q.comp (X ^ 2)).comp (X + 1)) = _
    simp [Polynomial.comp_assoc]
  constructor
  · intro h f
    have hT : ∀ q : K[X], translatedFunctional W (q.comp (X ^ 2)) = 0 := by
      intro q
      rw [ht]
      exact h q
    have href := (even_tests_iff_odd_reflection (translatedFunctional W)).mp hT
      (f.comp (X - 1))
    change W (((f.comp (X - 1)).comp (-X)).comp (X + 1)) =
      -W ((f.comp (X - 1)).comp (X + 1)) at href
    have hleft : ((f.comp (X - 1)).comp (-X)).comp (X + 1) = f.comp (-X - 2) := by
      simp only [Polynomial.comp_assoc, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.one_comp, Polynomial.neg_comp]
      congr 1
      ring
    have hright : (f.comp (X - 1)).comp (X + 1) = f := by
      simp [Polynomial.comp_assoc]
    rwa [hleft, hright] at href
  · intro h q
    have href := h (q.comp ((X + 1) ^ 2))
    have heq : (q.comp ((X + 1) ^ 2)).comp (-X - 2) = q.comp ((X + 1) ^ 2) := by
      rw [Polynomial.comp_assoc]
      congr 1
      simp only [Polynomial.pow_comp, Polynomial.add_comp, Polynomial.X_comp,
        Polynomial.one_comp]
      ring
    rw [heq] at href
    have hz : (2 : K) * W (q.comp ((X + 1) ^ 2)) = 0 := by
      rw [two_mul, add_eq_zero_iff_eq_neg]
      exact href
    exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

theorem finitePearson_affine_reflection (A : K[X]) (U : K[X] →ₗ[K] K)
    (hU : IsFinitePearson A U) (f : K[X]) :
    U (A * f.comp (-X - 2)) = -U (A * f) := by
  let W : K[X] →ₗ[K] K := {
    toFun := fun f => U (A * f)
    map_add' := by intros; simp [mul_add]
    map_smul' := by intros; simp }
  exact (shifted_even_tests_iff_affine_reflection W).mp hU.2.2 f

theorem finitePearson_translation (A : K[X]) (U : K[X] →ₗ[K] K)
    (hU : IsFinitePearson A U) (f : K[X]) :
    U (A * f) = U (A.comp (-X) * f.comp (X - 2)) := by
  have hτ := finitePearson_affine_reflection A U hU f
  have hσ := hU.2.1 (A * f.comp (-X - 2))
  have heq : (A * f.comp (-X - 2)).comp (-X) =
      A.comp (-X) * f.comp (X - 2) := by
    simp [Polynomial.mul_comp, Polynomial.comp_assoc]
  rw [heq, hτ, neg_neg] at hσ
  exact hσ.symm

theorem finitePearson_local_transport (A : K[X]) (J : JetFamily K)
    (d : ℕ) (hJ : JetsBound J d) (hU : IsFinitePearson A (realizeJets J)) (a : K) :
    jetMultiply (Polynomial.taylor a A) (J a) =
      jetMultiply (Polynomial.taylor (a + 2) (A.comp (-X))) (J (a + 2)) := by
  have heq : weightedJets A J = shiftJets (-2) (weightedJets (A.comp (-X)) J) := by
    apply realizeJets_injective _ _ d (weightedJets_bound A J d hJ)
      (shiftJets_bound _ _ d (weightedJets_bound _ J d hJ))
    rw [realizeJets_shift, realizeJets_weighted, realizeJets_weighted]
    apply LinearMap.ext
    intro f
    change realizeJets J (A * f) = realizeJets J
      (A.comp (-X) * Polynomial.taylor (-2) f)
    have hC : (C (2 : K) : K[X]) = 2 := by
      rw [show (2 : K) = 1 + 1 by ring, map_add, map_one]
      ring
    simpa [Polynomial.taylor_apply, sub_eq_add_neg, hC] using
      finitePearson_translation A (realizeJets J) hU f
  have h := congrArg (fun F : JetFamily K => F a) heq
  simpa using h

omit [CharZero K] in
theorem finitePearson_reflected (A : K[X]) (J : JetFamily K) (d : ℕ)
    (hJ : JetsBound J d) (hU : IsFinitePearson A (realizeJets J)) :
    reflectedJets J = -J := by
  apply realizeJets_injective _ _ d (reflectedJets_bound J d hJ)
  · intro a k hk
    simp [hJ a k hk]
  · rw [realizeJets_reflected, (realizeJets (K := K)).map_neg J]
    apply LinearMap.ext
    intro f
    exact hU.2.1 f

theorem jetFamily_ray_has_zero (J : JetFamily K) (a c : K) (hc : c ≠ 0) :
    ∃ k : ℕ, J (a + c * k) = 0 := by
  classical
  by_contra h
  push Not at h
  have hinj : Function.Injective (fun k : ℕ => a + c * (k : K)) := by
    intro j k heq
    apply Nat.cast_injective (R := K)
    exact mul_left_cancel₀ hc (add_left_cancel heq)
  have hsub : Set.range (fun k : ℕ => a + c * (k : K)) ⊆ (J.support : Set K) := by
    rintro x ⟨k, rfl⟩
    exact Finsupp.mem_support_iff.mpr (h k)
  exact (Set.infinite_range_of_injective hinj) (J.support.finite_toSet.subset hsub)

theorem finitePearson_terminal_root (A : K[X]) (J : JetFamily K) (d : ℕ)
    (hJ : JetsBound J d) (hU : IsFinitePearson A (realizeJets J))
    (a : K) (ha : J a ≠ 0) (hnext : J (a + 2) = 0) : A.eval a = 0 := by
  by_contra hA
  apply ha
  have hstep := finitePearson_local_transport A J d hJ hU a
  have hz : jetMultiply (Polynomial.taylor a A) (J a) = 0 := by
    rw [hnext] at hstep
    rw [hstep]
    ext f
    simp
  apply jetMultiply_unit_kernel d (J a) (hJ a) _ _ hz
  simpa [Polynomial.taylor_coeff_zero] using hA

theorem finitePearson_initial_root (A : K[X]) (J : JetFamily K) (d : ℕ)
    (hJ : JetsBound J d) (hU : IsFinitePearson A (realizeJets J))
    (a : K) (ha : J a ≠ 0) (hprev : J (a - 2) = 0) : A.eval (-a) = 0 := by
  by_contra hA
  apply ha
  have hstep := finitePearson_local_transport A J d hJ hU (a - 2)
  rw [sub_add_cancel, hprev] at hstep
  have hz : jetMultiply (Polynomial.taylor a (A.comp (-X))) (J a) = 0 := by
    rw [← hstep]
    ext f
    simp
  apply jetMultiply_unit_kernel d (J a) (hJ a) _ _ hz
  simpa [Polynomial.taylor_coeff_zero] using hA

theorem finitePearson_forward_endpoint (A : K[X]) (J : JetFamily K) (d : ℕ)
    (hJ : JetsBound J d) (hU : IsFinitePearson A (realizeJets J))
    (a : K) (ha : J a ≠ 0) :
    ∃ k : ℕ, A.eval (a + 2 * k) = 0 ∧ (∀ j ≤ k, J (a + 2 * j) ≠ 0) ∧
      J (a + 2 * ((k + 1 : ℕ) : K)) = 0 := by
  classical
  have hex := jetFamily_ray_has_zero J a 2 (by norm_num)
  let N := Nat.find hex
  have hN : 0 < N := by
    apply (Nat.find_pos hex).mpr
    simpa using ha
  have hz : J (a + 2 * (N : K)) = 0 := Nat.find_spec hex
  have hbefore : ∀ j < N, J (a + 2 * (j : K)) ≠ 0 := fun j hj => Nat.find_min hex hj
  refine ⟨N - 1, ?_, fun j hj => hbefore j (by omega), ?_⟩
  · apply finitePearson_terminal_root A J d hJ hU _ (hbefore (N - 1) (by omega))
    have hcast : ((N - 1 : ℕ) : K) + 1 = (N : K) := by exact_mod_cast (Nat.sub_add_cancel hN)
    have heq : a + 2 * ((N - 1 : ℕ) : K) + 2 = a + 2 * (N : K) := by rw [← hcast]; ring
    rwa [heq]
  · rwa [Nat.sub_add_cancel hN]

theorem finitePearson_backward_endpoint (A : K[X]) (J : JetFamily K) (d : ℕ)
    (hJ : JetsBound J d) (hU : IsFinitePearson A (realizeJets J))
    (a : K) (ha : J a ≠ 0) :
    ∃ k : ℕ, A.eval (-a + 2 * k) = 0 ∧ ∀ j ≤ k, J (a - 2 * j) ≠ 0 := by
  classical
  have hex : ∃ k : ℕ, J (a - 2 * (k : K)) = 0 := by
    simpa [sub_eq_add_neg] using jetFamily_ray_has_zero J a (-2) (by norm_num)
  let N := Nat.find hex
  have hN : 0 < N := by
    apply (Nat.find_pos hex).mpr
    simpa using ha
  have hz : J (a - 2 * (N : K)) = 0 := Nat.find_spec hex
  have hbefore : ∀ j < N, J (a - 2 * (j : K)) ≠ 0 := fun j hj => Nat.find_min hex hj
  refine ⟨N - 1, ?_, fun j hj => hbefore j (by omega)⟩
  have hroot := finitePearson_initial_root A J d hJ hU (a - 2 * ((N - 1 : ℕ) : K))
    (hbefore (N - 1) (by omega))
  have hcast : ((N - 1 : ℕ) : K) + 1 = (N : K) := by exact_mod_cast (Nat.sub_add_cancel hN)
  have heq : a - 2 * ((N - 1 : ℕ) : K) - 2 = a - 2 * (N : K) := by rw [← hcast]; ring
  have hp : J (a - 2 * ((N - 1 : ℕ) : K) - 2) = 0 := by rwa [heq]
  have harg : -(a - 2 * ((N - 1 : ℕ) : K)) = -a + 2 * ((N - 1 : ℕ) : K) := by ring
  rw [harg] at hroot
  exact hroot hp

end Pearson

theorem complex_finitePearson_jet_family (A : ℂ[X]) (U : ℂ[X] →ₗ[ℂ] ℂ)
    (hU : IsFinitePearson A U) :
    ∃ (J : JetFamily ℂ) (d : ℕ), realizeJets J = U ∧ JetsBound J d := by
  obtain ⟨p, hp, hann⟩ := hU.1
  exact finite_functional_jet_family p hp (IsAlgClosed.splits p) U hann

end Beta38.Rank.PE
