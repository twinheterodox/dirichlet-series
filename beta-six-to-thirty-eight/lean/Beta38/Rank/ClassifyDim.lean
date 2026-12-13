module

/- Adapted from beta-4-22-irrationality, Beta22/Rank/ClassifyDim.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Rank.ClassifyJets
public import Beta38.Rank.PearsonRel

@[expose] public section

noncomputable section

namespace Beta38.Rank.PE

open Polynomial Beta38

section Roots

variable {K : Type*} [Field K] [CharZero K]

theorem aN_ge (n : ℕ) (i : Fin 34) : 443 * n ≤ aN n i := by
  simp only [aN]
  apply Nat.mul_le_mul_right
  fin_cases i <;> simp [profileA]

omit [CharZero K] in
theorem Bpoly_monic (n : ℕ) : (Bpoly n : K[X]).Monic := by
  rw [Bpoly]
  refine (((monic_X.mul ?_).mul ((monic_X_add_C _).pow 5)).mul
    (monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)))
  simpa using monic_X_add_C (1 : K)

omit [CharZero K] in
theorem Bpoly_root (n : ℕ) (hn : 1 ≤ n) (x : K) (hx : (Bpoly n : K[X]).eval x = 0) :
    ∃ t : ℤ, x = t ∧ (t = 0 ∨ t = -1 ∨ t = -(2 * (bN n : ℤ) + 2) ∨
      (1 ≤ t ∧ t ≤ 2 * (557 * n : ℕ) - 1 ∧ t % 2 = 1)) := by
  simp only [Bpoly, eval_mul, eval_pow, eval_add, eval_X, eval_one, eval_C, eval_prod,
    eval_sub] at hx
  rcases mul_eq_zero.mp hx with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact ⟨0, by simpa using h, Or.inl rfl⟩
      · exact ⟨-1, by push_cast; linear_combination h, Or.inr (Or.inl rfl)⟩
    · have h := pow_eq_zero_iff (n := 5) (by norm_num) |>.mp h
      exact ⟨-(2 * (bN n : ℤ) + 2), by push_cast; linear_combination h,
        Or.inr (Or.inr (Or.inl rfl))⟩
  · obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp h
    refine ⟨2 * (aN n i : ℤ) - 1, by push_cast; linear_combination hi, Or.inr (Or.inr (Or.inr ?_))⟩
    have h1 := aN_le n i
    have h2 := aN_ge n i
    push_cast
    omega

theorem Bt_eval_zero_ne (n : ℕ) (hn : 1 ≤ n) : (Bt n : K[X]).eval 0 ≠ 0 := by
  simp only [Bt, eval_mul, eval_pow, eval_add, eval_X, eval_one, eval_C, eval_prod, eval_sub,
    zero_add, zero_sub, one_mul]
  refine mul_ne_zero (pow_ne_zero _ ?_) ?_
  · have : ((2 * bN n + 2 : ℕ) : K) ≠ 0 := by exact_mod_cast (by omega : 2 * bN n + 2 ≠ 0)
    simpa using this
  · rw [Finset.prod_ne_zero_iff]
    intro i _
    have h2 := aN_ge n i
    have : ((2 * aN n i - 1 : ℕ) : K) ≠ 0 := by exact_mod_cast (by omega : 2 * aN n i - 1 ≠ 0)
    rw [neg_ne_zero]
    have hc : ((2 * aN n i - 1 : ℕ) : K) = 2 * (aN n i : K) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rwa [hc] at this

theorem Bpoly_reflect_factor (n : ℕ) (hn : 1 ≤ n) :
    ∃ W' : K[X], (Bpoly n : K[X]).comp (-X - C 1) = X * W' ∧ W'.coeff 0 ≠ 0 := by
  refine ⟨(X + 1) * ((-X - C 1 + C (2 * (bN n : K) + 2)) ^ 5 *
    ∏ i, (-X - C 1 - C (2 * (aN n i : K) - 1))), ?_, ?_⟩
  · rw [Bpoly_eq, Polynomial.mul_comp, Polynomial.X_comp, Bt_comp, map_one]
    ring
  · rw [Polynomial.coeff_zero_eq_eval_zero]
    simp only [eval_mul, eval_pow, eval_add, eval_X, eval_one, eval_C, eval_prod, eval_sub,
      eval_neg, zero_add, one_mul, neg_zero]
    refine mul_ne_zero (pow_ne_zero _ ?_) ?_
    · have : ((2 * bN n + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast (by omega : 2 * bN n + 1 ≠ 0)
      intro h; apply this; push_cast; linear_combination h
    · rw [Finset.prod_ne_zero_iff]
      intro i _
      have h2 := aN_ge n i
      have : ((2 * aN n i : ℕ) : K) ≠ 0 := by exact_mod_cast (by omega : 2 * aN n i ≠ 0)
      push_cast at this
      intro h
      apply this
      linear_combination -h

theorem rootMultiplicity_finset_prod {ι : Type*} (s : Finset ι) (p : ι → K[X])
    (hp : ∀ i ∈ s, p i ≠ 0) (x : K) :
    (∏ i ∈ s, p i).rootMultiplicity x = ∑ i ∈ s, (p i).rootMultiplicity x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      have hprod : ∏ j ∈ s, p j ≠ 0 := Finset.prod_ne_zero_iff.mpr
        (fun j hj => hp j (by simp [hj]))
      rw [Finset.prod_insert hi, Finset.sum_insert hi,
        Polynomial.rootMultiplicity_mul (mul_ne_zero (hp i (by simp)) hprod),
        ih (fun j hj => hp j (by simp [hj]))]

theorem Bpoly_rootMultiplicity_odd (n j : ℕ) :
    (Bpoly n : K[X]).rootMultiplicity (2 * (j : K) + 1) =
      ∑ i, if j + 1 = aN n i then 1 else 0 := by
  classical
  have hne : ∀ (c : K), c ≠ 0 → ¬ IsRoot (X - C (-c) : K[X]) 0 := by
    intro c hc h; simp [IsRoot] at h; exact hc h
  rw [Bpoly]
  have hm := (Bpoly_monic (K := K) n).ne_zero
  rw [Bpoly] at hm
  rw [Polynomial.rootMultiplicity_mul hm]
  have hm2 := left_ne_zero_of_mul hm
  rw [Polynomial.rootMultiplicity_mul hm2]
  have hm3 := left_ne_zero_of_mul hm2
  rw [Polynomial.rootMultiplicity_mul hm3]
  have h0 : (X : K[X]).rootMultiplicity (2 * (j : K) + 1) = 0 := by
    apply Polynomial.rootMultiplicity_eq_zero
    simp only [IsRoot, eval_X]
    have : ((2 * j + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast (by omega : 2 * j + 1 ≠ 0)
    push_cast at this
    exact this
  have h1 : (X + 1 : K[X]).rootMultiplicity (2 * (j : K) + 1) = 0 := by
    apply Polynomial.rootMultiplicity_eq_zero
    simp only [IsRoot, eval_add, eval_X, eval_one]
    have : ((2 * j + 2 : ℕ) : K) ≠ 0 := by exact_mod_cast (by omega : 2 * j + 2 ≠ 0)
    intro h; apply this; push_cast; linear_combination h
  have h3 : ((X + C (2 * (bN n : K) + 2)) ^ 5 : K[X]).rootMultiplicity (2 * (j : K) + 1) = 0 := by
    apply Polynomial.rootMultiplicity_eq_zero
    simp only [IsRoot, eval_pow, eval_add, eval_X, eval_C]
    apply pow_ne_zero
    have : ((2 * j + 1 + 2 * bN n + 2 : ℕ) : K) ≠ 0 := by
      exact_mod_cast (by omega : 2 * j + 1 + 2 * bN n + 2 ≠ 0)
    intro h; apply this; push_cast; linear_combination h
  rw [h0, h1, h3, rootMultiplicity_finset_prod _ _ (fun i _ => X_sub_C_ne_zero _)]
  simp only [zero_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.rootMultiplicity_X_sub_C]
  congr 1
  apply propext
  constructor
  · intro h
    have : ((j + 1 : ℕ) : K) = (aN n i : K) := by push_cast; linear_combination h / 2
    exact_mod_cast this
  · intro h
    rw [← h]
    push_cast
    ring

def transportProd (n : ℕ) : K[X] :=
  ∏ j ∈ Finset.range (557 * n), Polynomial.taylor (2 * (j : K) + 1) (Bpoly n)

omit [CharZero K] in
theorem transportProd_ne_zero (n : ℕ) : (transportProd (K := K) n) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  exact (Polynomial.taylor_eq_zero _ _).not.mpr (Bpoly_monic n).ne_zero

theorem transportProd_order (n : ℕ) (hn : 1 ≤ n) :
    (transportProd (K := K) n).rootMultiplicity 0 = 34 := by
  classical
  rw [transportProd, rootMultiplicity_finset_prod]
  · have ht (j : ℕ) :
        (Polynomial.taylor (2 * (j : K) + 1) (Bpoly n)).rootMultiplicity 0 =
          (Bpoly n : K[X]).rootMultiplicity (2 * (j : K) + 1) := by
      simpa [Polynomial.taylor_apply] using Polynomial.rootMultiplicity_comp_C_mul_X_add_C
        (Bpoly n : K[X]) 1 (2 * (j : K) + 1) 0 isUnit_one
    simp_rw [ht, Bpoly_rootMultiplicity_odd]
    rw [Finset.sum_comm]
    have hi : ∀ i : Fin 34, (∑ j ∈ Finset.range (557 * n), if j + 1 = aN n i then 1 else 0) = 1 := by
      intro i
      have h1 := aN_le n i
      have h2 := aN_ge n i
      rw [Finset.sum_eq_single (aN n i - 1)]
      · rw [ite_eq_left (by omega)]
      · intro j _ hj
        rw [ite_eq_right (by omega)]
      · intro h
        exfalso
        apply h
        simp only [Finset.mem_range]
        omega
    simp [hi]
  · intro j _
    exact (Polynomial.taylor_eq_zero _ _).not.mpr (Bpoly_monic n).ne_zero

theorem transportProd_factor (n : ℕ) (hn : 1 ≤ n) :
    ∃ u : K[X], u.coeff 0 ≠ 0 ∧ transportProd n = X ^ 34 * u := by
  obtain ⟨u, hu, hndiv⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    (transportProd (K := K) n) (transportProd_ne_zero n) 0
  simp only [map_zero, sub_zero, transportProd_order n hn] at hu hndiv
  exact ⟨u, fun h => hndiv (Polynomial.X_dvd_iff.mpr h), hu⟩

end Roots

section Center

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem reflectJetMap_injective (U : K[X] →ₗ[K] K) (h : reflectJetMap U = 0) : U = 0 := by
  apply LinearMap.ext
  intro f
  have h' := LinearMap.congr_fun h (f.comp (-X))
  simpa [Polynomial.comp_neg_X_comp_neg_X] using h'

omit [CharZero K] in
theorem jet_neg_one (A : K[X]) (J : JetFamily K) (d : ℕ) (hJ : JetsBound J d)
    (hU : IsFinitePearson A (realizeJets J)) : J (-1) = -reflectJetMap (J 1) := by
  have h := congrArg (fun F : JetFamily K => F (-1)) (finitePearson_reflected A J d hJ hU)
  simp only [reflectedJets_apply, neg_neg, Finsupp.neg_apply] at h
  rw [h, neg_neg]

theorem center_injective (n : ℕ) (hn : 1 ≤ n) (J : JetFamily K) (d : ℕ) (hJ : JetsBound J d)
    (hU : IsFinitePearson (Bpoly n) (realizeJets J)) (h1 : J 1 = 0) : J = 0 := by
  have hm1 : J (-1) = 0 := by rw [jet_neg_one _ J d hJ hU, h1, map_zero, neg_zero]
  apply Finsupp.ext
  intro a
  by_contra ha
  obtain ⟨k, hk, hfwd, hnext⟩ := finitePearson_forward_endpoint _ J d hJ hU a ha
  obtain ⟨l, hl, hbwd⟩ := finitePearson_backward_endpoint _ J d hJ hU a ha
  obtain ⟨t₁, ht₁, hr₁⟩ := Bpoly_root n hn _ hk
  obtain ⟨t₂, ht₂, hr₂⟩ := Bpoly_root n hn _ hl
  have hsumK : ((t₁ + t₂ : ℤ) : K) = ((2 * k + 2 * l : ℕ) : K) := by
    push_cast; linear_combination -(ht₁ + ht₂)
  have hsum : t₁ + t₂ = 2 * k + 2 * l := by exact_mod_cast hsumK
  have haK : a = ((t₁ - 2 * k : ℤ) : K) := by push_cast; linear_combination ht₁
  have hcase : (t₁ = 0 ∧ t₂ = 0) ∨ t₁ = -1 ∨ (1 ≤ t₁ ∧ t₁ % 2 = 1 ∧ -1 ≤ t₂) := by omega
  rcases hcase with ⟨h0, h0'⟩ | hneg | ⟨hpos, hodd, ht2⟩
  · -- an isolated jet at `0`: killed by `B = X · Bt` and oddness
    have hk0 : k = 0 := by omega
    subst hk0
    have ha0 : a = 0 := by rw [haK, h0]; simp
    subst ha0
    have hJ2 : J 2 = 0 := by simpa using hnext
    have hstep := finitePearson_local_transport _ J d hJ hU 0
    rw [zero_add, hJ2] at hstep
    have hkill : jetMultiply (X ^ 1 * Bt n) (J 0) = 0 := by
      have ht0 : Polynomial.taylor (0 : K) (Bpoly n) = Bpoly n := by simp
      rw [pow_one, ← Bpoly_eq, ← ht0, hstep]
      ext f; simp
    have hbt : (Bt n : K[X]).coeff 0 ≠ 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]; exact Bt_eval_zero_ne n hn
    have hhigh := jet_annihilator_order_bound (J 0) d 1 (hJ 0) _ hbt hkill
    have hodd0 : ∀ f : K[X], J 0 (f.comp (-X)) = -J 0 f := by
      have h := congrArg (fun F : JetFamily K => F 0) (finitePearson_reflected _ J d hJ hU)
      simp only [reflectedJets_apply, neg_zero, Finsupp.neg_apply] at h
      intro f
      exact LinearMap.congr_fun h f
    apply ha
    apply linearFunctional_zero_of_powers
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact odd_functional_even_moment _ hodd0 0 (by decide)
    · exact hhigh j hj
  · -- the chain ends at `−1`
    apply hfwd k le_rfl
    rw [ht₁, hneg]
    simpa using hm1
  · -- the chain passes through `1`
    by_cases hs : t₁ - 2 * k ≤ 1
    · have hj : ((1 - (t₁ - 2 * k)) / 2).toNat ≤ k := by omega
      apply hfwd _ hj
      have hcast : (((1 - (t₁ - 2 * k)) / 2).toNat : K) = (((1 - (t₁ - 2 * k)) / 2 : ℤ) : K) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      have heq : a + 2 * (((1 - (t₁ - 2 * k)) / 2).toNat : K) = 1 := by
        rw [hcast, haK]
        have : 2 * ((1 - (t₁ - 2 * k)) / 2) = 1 - (t₁ - 2 * k) := by omega
        have hc : ((2 * ((1 - (t₁ - 2 * k)) / 2) : ℤ) : K) = ((1 - (t₁ - 2 * k) : ℤ) : K) := by
          rw [this]
        push_cast at hc ⊢
        linear_combination hc
      rw [heq, h1]
    · have hj : (((t₁ - 2 * k) - 1) / 2).toNat ≤ l := by omega
      apply hbwd _ hj
      have hcast : ((((t₁ - 2 * k) - 1) / 2).toNat : K) = ((((t₁ - 2 * k) - 1) / 2 : ℤ) : K) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      have heq : a - 2 * ((((t₁ - 2 * k) - 1) / 2).toNat : K) = 1 := by
        rw [hcast, haK]
        have : 2 * (((t₁ - 2 * k) - 1) / 2) = (t₁ - 2 * k) - 1 := by omega
        have hc : ((2 * (((t₁ - 2 * k) - 1) / 2) : ℤ) : K) = (((t₁ - 2 * k) - 1 : ℤ) : K) := by
          rw [this]
        push_cast at hc ⊢
        linear_combination -hc
      rw [heq, h1]

theorem center_order_bound (n : ℕ) (hn : 1 ≤ n) (J : JetFamily K) (d : ℕ) (hJ : JetsBound J d)
    (hU : IsFinitePearson (Bpoly n) (realizeJets J)) : JetBound (J 1) 33 := by
  have hend : J (2 * ((557 * n : ℕ) : K) + 1) = 0 := by
    by_contra hz
    obtain ⟨k, hk, -, -⟩ := finitePearson_forward_endpoint _ J d hJ hU _ hz
    obtain ⟨t, ht, hr⟩ := Bpoly_root n hn _ hk
    have htK : ((t : ℤ) : K) = ((2 * (557 * n) + 1 + 2 * k : ℕ) : K) := by
      rw [← ht]; push_cast; ring
    have ht' : t = 2 * (557 * n) + 1 + 2 * k := by exact_mod_cast htK
    have := bN n
    simp only [bN] at hr
    omega
  have hstep : ∀ j < 557 * n,
      jetMultiply (Polynomial.taylor (2 * (j : K) + 1) (Bpoly n)) (J (2 * (j : K) + 1)) =
      jetMultiply (Polynomial.taylor (2 * ((j + 1 : ℕ) : K) + 1) ((Bpoly n).comp (-X)))
        (J (2 * ((j + 1 : ℕ) : K) + 1)) := by
    intro j _
    have h := finitePearson_local_transport (Bpoly n) J d hJ hU (2 * (j : K) + 1)
    have he : 2 * (j : K) + 1 + 2 = 2 * ((j + 1 : ℕ) : K) + 1 := by push_cast; ring
    rwa [he] at h
  have hchain := jet_transport_chain (fun j => J (2 * (j : K) + 1))
    (fun j => Polynomial.taylor (2 * (j : K) + 1) (Bpoly n))
    (fun j => Polynomial.taylor (2 * ((j + 1 : ℕ) : K) + 1) ((Bpoly n).comp (-X)))
    (557 * n) hstep
  have hkill : jetMultiply (transportProd n) (J 1) = 0 := by
    apply LinearMap.ext
    intro f
    have h := LinearMap.congr_fun hchain f
    simp only [Nat.cast_zero, mul_zero, zero_add, hend, jetMultiply_apply] at h
    simpa [transportProd] using h
  obtain ⟨u, hu, hfactor⟩ := transportProd_factor (K := K) n hn
  rw [hfactor] at hkill
  intro k hk
  exact jet_annihilator_order_bound (J 1) d 34 (hJ 1) u hu hkill k (by omega)

theorem center_reflection (n : ℕ) (J : JetFamily K) (d : ℕ) (hJ : JetsBound J d)
    (hU : IsFinitePearson (Bpoly n) (realizeJets J)) (f : K[X]) :
    jetMultiply ((Bpoly n).comp (-X - C 1)) (J 1) (f.comp (-X)) =
      -jetMultiply ((Bpoly n).comp (-X - C 1)) (J 1) f := by
  have e : (-1 : K) + 2 = 1 := by norm_num
  have hc1 : ((X + C (-1 : K)).comp (-X)) = -X - C 1 := by
    rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, map_neg]; ring
  have hc2 : ((-X : K[X]).comp (X + C 1)) = -X - C 1 := by
    simp only [Polynomial.neg_comp, Polynomial.X_comp]; ring
  have hA : ∀ g : K[X], (Polynomial.taylor (-1 : K) (Bpoly n) * g).comp (-X) =
      (Bpoly n).comp (-X - C 1) * g.comp (-X) := by
    intro g
    rw [Polynomial.mul_comp, Polynomial.taylor_apply, Polynomial.comp_assoc, hc1]
  have hB : Polynomial.taylor (1 : K) ((Bpoly n).comp (-X)) = (Bpoly n).comp (-X - C 1) := by
    rw [Polynomial.taylor_apply, Polynomial.comp_assoc, hc2]
  have key : -(J 1) ((Bpoly n).comp (-X - C 1) * f.comp (-X)) =
      J 1 ((Bpoly n).comp (-X - C 1) * f) := by
    have h := LinearMap.congr_fun (finitePearson_local_transport (Bpoly n) J d hJ hU (-1)) f
    rw [jet_neg_one _ J d hJ hU, e] at h
    simp only [jetMultiply_apply, LinearMap.neg_apply, reflectJetMap_apply] at h
    rwa [hA, hB] at h
  simp only [jetMultiply_apply]
  linear_combination -key

theorem center_zero_of_coords (Λ : K[X] →ₗ[K] K) (W' : K[X]) (hW : W'.coeff 0 ≠ 0)
    (hΛ : JetBound Λ 33) (hodd : ∀ f : K[X], jetMultiply (X * W') Λ (f.comp (-X)) =
      -jetMultiply (X * W') Λ f)
    (h0 : Λ 1 = 0) (hmom : ∀ i : Fin 16, jetMultiply (X * W') Λ (X ^ (2 * i.val + 1)) = 0) :
    Λ = 0 := by
  have hΨ : jetMultiply (X * W') Λ = 0 := by
    apply linearFunctional_zero_of_powers
    intro j
    rcases Nat.even_or_odd j with he | ⟨i, hi⟩
    · exact odd_functional_even_moment _ hodd j he
    · by_cases hj : j ≤ 32
      · have := hmom ⟨i, by omega⟩
        rw [hi]
        exact this
      · rw [jetMultiply_apply, show X * W' * X ^ j = W' * X ^ (j + 1) by ring]
        exact jetBound_vanishes_multiple Λ 33 hΛ W' (j + 1) (by omega)
  have hkill : jetMultiply (X ^ 1 * W') Λ = 0 := by rw [pow_one]; exact hΨ
  have hhigh := jet_annihilator_order_bound Λ 33 1 hΛ W' hW hkill
  apply linearFunctional_zero_of_powers
  intro j
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simpa using h0
  · exact hhigh j hj

end Center

section Complex

def chosenJets (A : ℂ[X]) (U : finitePearsonSpace A) : JetFamily ℂ :=
  Classical.choose (complex_finitePearson_jet_family A U U.property)

theorem chosenJets_spec (A : ℂ[X]) (U : finitePearsonSpace A) :
    ∃ d : ℕ, realizeJets (chosenJets A U) = U.val ∧ JetsBound (chosenJets A U) d :=
  Classical.choose_spec (complex_finitePearson_jet_family A U U.property)

theorem JetsBound.mono {J : JetFamily ℂ} {d e : ℕ} (hJ : JetsBound J d) (hde : d ≤ e) :
    JetsBound J e := fun a k hk => hJ a k (by omega)

theorem JetsBound.add {J J' : JetFamily ℂ} {d : ℕ}
    (hJ : JetsBound J d) (hJ' : JetsBound J' d) : JetsBound (J + J') d := by
  intro a k hk
  simp [hJ a k hk, hJ' a k hk]

theorem JetsBound.smul {J : JetFamily ℂ} {d : ℕ}
    (hJ : JetsBound J d) (c : ℂ) : JetsBound (c • J) d := by
  intro a k hk
  simp [hJ a k hk]

def centerMap (A : ℂ[X]) : finitePearsonSpace A →ₗ[ℂ] (ℂ[X] →ₗ[ℂ] ℂ) where
  toFun U := chosenJets A U 1
  map_add' U V := by
    obtain ⟨d, hUV, bUV⟩ := chosenJets_spec A (U + V)
    obtain ⟨e, hU, bU⟩ := chosenJets_spec A U
    obtain ⟨f, hV, bV⟩ := chosenJets_spec A V
    have heq := realizeJets_injective (chosenJets A (U + V))
      (chosenJets A U + chosenJets A V) (max d (max e f))
      (bUV.mono (by omega)) ((bU.mono (by omega)).add (bV.mono (by omega)))
      (by rw [(realizeJets (K := ℂ)).map_add, hUV, hU, hV]; rfl)
    exact congrArg (fun J : JetFamily ℂ => J 1) heq
  map_smul' c U := by
    obtain ⟨d, hcU, bcU⟩ := chosenJets_spec A (c • U)
    obtain ⟨e, hU, bU⟩ := chosenJets_spec A U
    have heq := realizeJets_injective (chosenJets A (c • U))
      (c • chosenJets A U) (max d e)
      (bcU.mono (by omega)) ((bU.mono (by omega)).smul c)
      (by rw [(realizeJets (K := ℂ)).map_smul, hcU, hU]; rfl)
    exact congrArg (fun J : JetFamily ℂ => J 1) heq

def pearsonCoords (n : ℕ) :
    finitePearsonSpace (Bpoly n : ℂ[X]) →ₗ[ℂ] (Fin 17 → ℂ) where
  toFun U i := Fin.cases (centerMap _ U 1)
    (fun i : Fin 16 => centerMap _ U ((Bpoly n).comp (-X - C 1) * X ^ (2 * i.val + 1))) i
  map_add' U V := by
    ext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  map_smul' c U := by
    ext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp

theorem pearsonCoords_injective (n : ℕ) (hn : 1 ≤ n) : Function.Injective (pearsonCoords n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro U hU
  obtain ⟨d, hreal, hb⟩ := chosenJets_spec _ U
  have hu : IsFinitePearson (Bpoly n) (realizeJets (chosenJets _ U)) := hreal ▸ U.property
  obtain ⟨W', hW, hW0⟩ := Bpoly_reflect_factor (K := ℂ) n hn
  have hΛ : chosenJets _ U 1 = 0 := by
    apply center_zero_of_coords _ W' hW0 (center_order_bound n hn _ d hb hu)
    · intro f
      rw [← hW]
      exact center_reflection n _ d hb hu f
    · have := congrFun hU 0
      simpa [pearsonCoords, centerMap] using this
    · intro i
      have := congrFun hU i.succ
      rw [← hW]
      simpa [pearsonCoords, centerMap] using this
  have hJ := center_injective n hn _ d hb hu hΛ
  apply Subtype.ext
  rw [← hreal, hJ, map_zero]
  rfl

theorem finitePearson_complex_dim : FinitePearsonComplexDimProp := by
  intro n hn
  exact ⟨finitePearsonSpace (Bpoly n : ℂ[X]), pearsonCoords n, pearsonCoords_injective n hn,
    fun U hU => hU⟩

end Complex

end Beta38.Rank.PE
