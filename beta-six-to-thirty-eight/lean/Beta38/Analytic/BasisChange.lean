module

/- Adapted from beta-4-22-irrationality, Beta22/Analytic/BasisChange.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.RootBasisAlg

@[expose] public section

noncomputable section

namespace Beta38.Analytic.CO

open Complex Polynomial

theorem norm_multiset_prod_le_pow (t : Multiset ℂ) {R : ℝ} (hR : 0 ≤ R)
    (ht : ∀ z ∈ t, ‖z‖ ≤ R) : ‖t.prod‖ ≤ R ^ Multiset.card t := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
    exact mul_le_mul (ht a (Multiset.mem_cons_self a t))
      (ih fun z hz => ht z (Multiset.mem_cons_of_mem hz)) (norm_nonneg _) hR

theorem norm_esymm_le (S : Multiset ℂ) {R : ℝ} (hR : 0 ≤ R) (hS : ∀ z ∈ S, ‖z‖ ≤ R) (k : ℕ) :
    ‖S.esymm k‖ ≤ ((Multiset.card S).choose k : ℝ) * R ^ k := by
  unfold Multiset.esymm
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_map]
  have h := Multiset.sum_le_card_nsmul ((S.powersetCard k).map ((fun x => ‖x‖) ∘ Multiset.prod))
    (R ^ k) ?_
  · simpa [Multiset.card_powersetCard, nsmul_eq_mul] using h
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hx
    rw [Multiset.mem_powersetCard] at ht
    rw [Function.comp_apply, ← ht.2]
    exact norm_multiset_prod_le_pow t hR (fun z hz => hS z (Multiset.mem_of_le ht.1 hz))

theorem LinProd.norm_coeff_le {R : ℝ} (hR : 0 ≤ R) {p : ℂ[X]} (hp : LinProd R p) (m : ℕ) :
    ‖p.coeff m‖ ≤ ((p.natDegree : ℝ) * R) ^ (p.natDegree - m) := by
  obtain ⟨S, hS, rfl⟩ := hp
  rw [natDegree_multiset_prod_X_sub_C_eq_card]
  by_cases hm : m ≤ Multiset.card S
  · rw [Multiset.prod_X_sub_C_coeff S hm, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    refine (norm_esymm_le S hR hS _).trans ?_
    rw [mul_pow]
    gcongr
    exact_mod_cast Nat.choose_le_pow _ _
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_multiset_prod_X_sub_C_eq_card]; omega)]
    simp only [norm_zero]
    positivity

theorem expand_triangular (Q : ℕ → ℝ[X]) {K : ℝ} (hK : 0 ≤ K) (d : ℕ)
    (hQ : ∀ k ≤ d, (Q k).natDegree ≤ k ∧ (Q k).coeff k = 1 ∧ ∀ m, |(Q k).coeff m| ≤ K ^ (k - m))
    (P : ℝ[X]) (B : ℝ) (hP : P.natDegree ≤ d) (hB : ∀ m, |P.coeff m| ≤ B * K ^ (d - m)) :
    ∃ s : ℕ → ℝ, P = ∑ k ∈ Finset.range (d + 1), s k • Q k ∧
      ∀ k ≤ d, |s k| ≤ B * (2 * K) ^ (d - k) := by
  induction d generalizing P B with
  | zero =>
    obtain ⟨hQ0, hQ1, -⟩ := hQ 0 le_rfl
    have hQe : Q 0 = 1 := by
      have := eq_C_of_natDegree_le_zero hQ0
      rw [hQ1, C_1] at this
      exact this
    refine ⟨fun _ => P.coeff 0, ?_, ?_⟩
    · rw [Finset.sum_range_one, hQe, smul_eq_C_mul, mul_one]
      exact eq_C_of_natDegree_le_zero hP
    · intro k hk
      have := hB 0
      simpa using this
  | succ d ih =>
    obtain ⟨hQd, hQl, hQc⟩ := hQ (d + 1) le_rfl
    set a := P.coeff (d + 1) with ha_def
    set P' := P - a • Q (d + 1) with hP'_def
    have ha : |a| ≤ B := by have := hB (d + 1); simpa using this
    have hB0 : 0 ≤ B := (abs_nonneg _).trans ha
    have hP'deg : P'.natDegree ≤ d := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro m hm
      have hm' : d + 1 ≤ m := by exact_mod_cast hm
      simp only [P', coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
      rcases hm'.eq_or_lt with h | h
      · subst h; simp [a, hQl]
      · rw [coeff_eq_zero_of_natDegree_lt (hP.trans_lt h),
          coeff_eq_zero_of_natDegree_lt (hQd.trans_lt h)]
        simp
    have hP'c : ∀ m, |P'.coeff m| ≤ (2 * B * K) * K ^ (d - m) := by
      intro m
      by_cases hm : m ≤ d
      · simp only [P', coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
        have h1 := hB m
        have h2 := hQc m
        have e : K ^ (d + 1 - m) = K * K ^ (d - m) := by
          rw [show d + 1 - m = (d - m) + 1 by omega, pow_succ']
        rw [e] at h1 h2
        calc |P.coeff m - a * (Q (d + 1)).coeff m|
            ≤ |P.coeff m| + |a| * |(Q (d + 1)).coeff m| := by rw [← abs_mul]; exact abs_sub _ _
          _ ≤ B * (K * K ^ (d - m)) + B * (K * K ^ (d - m)) := by
            gcongr
          _ = 2 * B * K * K ^ (d - m) := by ring
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : P'.natDegree < m)]
        simp only [abs_zero]
        positivity
    obtain ⟨s, hs, hsb⟩ := ih (fun k hk => hQ k (by omega)) P' (2 * B * K) hP'deg hP'c
    refine ⟨Function.update s (d + 1) a, ?_, ?_⟩
    · rw [Finset.sum_range_succ, Function.update_self]
      have : ∑ k ∈ Finset.range (d + 1), Function.update s (d + 1) a k • Q k =
          ∑ k ∈ Finset.range (d + 1), s k • Q k :=
        Finset.sum_congr rfl (fun k hk => by
          rw [Function.update_of_ne (by simp at hk; omega)])
      rw [this, ← hs, hP'_def]
      ring
    · intro k hk
      rcases hk.eq_or_lt with h | h
      · subst h
        rw [Function.update_self]
        simpa using ha
      · rw [Function.update_of_ne (by omega)]
        calc |s k| ≤ 2 * B * K * (2 * K) ^ (d - k) := hsb k (by omega)
          _ = B * (2 * K) ^ (d + 1 - k) := by
            rw [show d + 1 - k = (d - k) + 1 by omega, pow_succ]; ring

def Emon (j : ℕ) : ℝ[X] := ∏ a ∈ Finset.range j, (X - C (((a : ℝ) + 1 / 2) ^ 2))

theorem basisE_eq (j : ℕ) : (basisE j : ℝ[X]) = C (1 / ((2 * j).factorial : ℝ)) * Emon j := rfl

theorem Emon_natDegree (j : ℕ) : (Emon j).natDegree = j := by
  unfold Emon
  rw [natDegree_prod_of_monic _ _ (fun a _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

theorem Emon_linProd {R : ℝ} (j : ℕ) (hR : ((j : ℝ)) ^ 2 ≤ R) :
    LinProd R ((Emon j).map (algebraMap ℝ ℂ)) := by
  unfold Emon
  rw [Polynomial.map_prod]
  refine LinProd.prod _ _ fun a ha => ?_
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  refine LinProd.X_sub_C ?_
  rw [Complex.coe_algebraMap, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have ha' : (a : ℝ) + 1 ≤ j := by
    have := Finset.mem_range.mp ha
    exact_mod_cast this
  refine le_trans ?_ hR
  have h0 : (0 : ℝ) ≤ (a : ℝ) + 1 / 2 := by positivity
  nlinarith

theorem basisChange : BasisChangeStmt := by
  intro ι _ ξ w hw hw1 n hn
  set N := Nn n with hN_def
  set Sξ : ℝ := ∑ l, ‖ξ l‖ with hSxi
  set R : ℝ := (N : ℝ) ^ 2 * (1 + Sξ) with hR_def
  set K : ℝ := (N : ℝ) * R with hK_def
  have hS : 0 ≤ Sξ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hR : 0 ≤ R := by positivity
  have hK : 0 ≤ K := by positivity
  have hN2 : (2 : ℝ) ≤ N := by
    have : 1 ≤ n := hn
    have : 2 ≤ N := by rw [hN_def]; unfold Nn; omega
    exact_mod_cast this
  -- coefficient bound for polynomials that are products of linear factors over `ℂ`
  have hcoef : ∀ p : ℝ[X], LinProd R (p.map (algebraMap ℝ ℂ)) → p.natDegree ≤ N →
      ∀ m, |p.coeff m| ≤ K ^ (p.natDegree - m) := by
    intro p hp hpN m
    have h := LinProd.norm_coeff_le hR hp m
    rw [natDegree_map, coeff_map, Complex.coe_algebraMap, Complex.norm_real,
      Real.norm_eq_abs] at h
    refine h.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hpN) hR
  have hQ : ∀ d < N, ∀ k ≤ d, (EtM ξ w n k).natDegree ≤ k ∧ (EtM ξ w n k).coeff k = 1 ∧
      ∀ m, |(EtM ξ w n k).coeff m| ≤ K ^ (k - m) := by
    intro d hd k hk
    have hdeg := EtM_natDegree ξ w hw hw1 n k
    refine ⟨hdeg.le, ?_, ?_⟩
    · have := (EtM_monic ξ w n k).coeff_natDegree
      rwa [hdeg] at this
    · intro m
      have := hcoef _ (EtM_linProd ξ w n k hn) (by omega) m
      rwa [hdeg] at this
  have hP : ∀ j < N, ∃ s : ℕ → ℝ, Emon j = ∑ k ∈ Finset.range (j + 1), s k • EtM ξ w n k ∧
      ∀ k ≤ j, |s k| ≤ (2 * K) ^ (j - k) := by
    intro j hj
    have hjR : ((j : ℝ)) ^ 2 ≤ R := by
      have h1 : (j : ℝ) ≤ N := by exact_mod_cast hj.le
      have h2 : (N : ℝ) ^ 2 ≤ R := by
        rw [hR_def]; nlinarith [sq_nonneg (N : ℝ)]
      nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have hb := hcoef _ (Emon_linProd j hjR) (by rw [Emon_natDegree]; omega)
    rw [Emon_natDegree] at hb
    obtain ⟨s, hs1, hs2⟩ := expand_triangular (fun k => EtM ξ w n k) hK j (hQ j hj) (Emon j) 1
      (by rw [Emon_natDegree]) (fun m => by rw [one_mul]; exact hb m)
    exact ⟨s, hs1, fun k hk => by simpa using hs2 k hk⟩
  choose s hs using fun j : Fin N => hP j.val j.isLt
  refine ⟨fun k j => if k.val ≤ j.val then
      s j k.val * (((2 * k.val).factorial : ℝ) / ((2 * j.val).factorial : ℝ)) else 0, ?_, ?_, ?_⟩
  · intro i j hij
    have hij' : j.val < i.val := hij
    simp only
    split_ifs with h
    · omega
    · rfl
  · intro i j hij
    simp only
    rw [ite_eq_left (Fin.le_iff_val_le_val.mp hij)]
    have hf : ((2 * i.val).factorial : ℝ) / ((2 * j.val).factorial : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast Nat.factorial_le (by have := Fin.le_iff_val_le_val.mp hij; omega)
    have hf0 : 0 ≤ ((2 * i.val).factorial : ℝ) / ((2 * j.val).factorial : ℝ) := by positivity
    rw [abs_mul, abs_of_nonneg hf0]
    have h1 := (hs j).2 i.val (Fin.le_iff_val_le_val.mp hij)
    have h2K : 2 * K ≤ (N : ℝ) ^ 4 * (1 + Sξ) := by
      rw [hK_def, hR_def]
      have : 0 ≤ (N : ℝ) ^ 3 * (1 + Sξ) := by positivity
      nlinarith
    calc |s j i.val| * _ ≤ |s j i.val| * 1 := by gcongr
      _ ≤ (2 * K) ^ (j.val - i.val) := by rw [mul_one]; exact h1
      _ ≤ ((N : ℝ) ^ 4 * (1 + Sξ)) ^ (j.val - i.val) := by gcongr
      _ ≤ (N : ℝ) * ((N : ℝ) ^ 4 * (1 + Sξ)) ^ (j.val - i.val) := by
        have : 0 ≤ ((N : ℝ) ^ 4 * (1 + Sξ)) ^ (j.val - i.val) := by positivity
        nlinarith
  · intro j
    rw [basisE_eq, (hs j).1, Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun k => (if k ≤ j.val then
      s j k * (((2 * k).factorial : ℝ) / ((2 * j.val).factorial : ℝ)) else 0) • Et ξ w n k) N]
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr (by have := j.isLt; omega :
      j.val + 1 ≤ N))]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ≤ j.val := by simp at hk; omega
      rw [ite_eq_left hk', Et_eq, smul_eq_C_mul, smul_eq_C_mul, ← mul_assoc, ← mul_assoc, ← C_mul,
        ← C_mul]
      congr 2
      field_simp
    · intro k _ hk
      have hk' : ¬ k ≤ j.val := by simp at hk; omega
      rw [ite_eq_right hk', zero_smul]

end Beta38.Analytic.CO
