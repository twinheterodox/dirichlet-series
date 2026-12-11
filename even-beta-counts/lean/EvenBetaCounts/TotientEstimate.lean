module

public import EvenBetaCounts.Construction
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.SumIntegralComparisons

@[expose] public section

namespace EvenBetaCounts

open Finset ArithmeticFunction
open scoped Moebius

private theorem sum_moebius_gcd (a b : ℕ) :
    ∑ d ∈ (a.gcd b).divisors, (μ d : ℝ) = if a.Coprime b then 1 else 0 := by
  have hh := congrArg (fun f : ArithmeticFunction ℤ ↦ f (a.gcd b)) moebius_mul_coe_zeta
  rw [coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hh
  exact_mod_cast hh

private theorem moebius_pair_indicator {k : ℕ} {ab : ℕ × ℕ}
    (hab : ab ∈ (Icc 1 k) ×ˢ (Icc 1 k)) :
    (if ab.1.Coprime ab.2 then (1 : ℝ) else 0) =
      ∑ d ∈ Icc 1 k, if d ∣ ab.1 ∧ d ∣ ab.2 then (μ d : ℝ) else 0 := by
  have h₁ := mem_Icc.mp (mem_product.mp hab).1
  have h₂ := mem_Icc.mp (mem_product.mp hab).2
  rw [← sum_moebius_gcd ab.1 ab.2, ← sum_filter]
  congr 1
  ext d
  simp only [Nat.mem_divisors, Nat.dvd_gcd_iff, mem_filter, mem_Icc]
  constructor
  · rintro ⟨hd, _⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd.1 h₁.1, (Nat.le_of_dvd h₁.1 hd.1).trans h₁.2⟩, hd⟩
  · rintro ⟨_, hd⟩
    exact ⟨hd, (Nat.gcd_pos_of_pos_right _ h₂.1).ne'⟩

private theorem card_multiples {k d : ℕ} (hd : 0 < d) :
    ((Icc 1 k).filter (d ∣ ·)).card = k / d := by
  rw [← show (Icc 1 (k / d)).card = k / d by simp [Nat.card_Icc]]
  refine card_bij' (fun a _ ↦ a / d) (fun a _ ↦ a * d) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨ha, had⟩ := mem_filter.mp ha
    obtain ⟨ha, hak⟩ := mem_Icc.mp ha
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ha had) hd, Nat.div_le_div_right hak⟩
  · intro a ha
    obtain ⟨ha, hak⟩ := mem_Icc.mp ha
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos ha hd, (Nat.le_div_iff_mul_le hd).mp hak⟩,
      dvd_mul_left _ _⟩
  · intro a ha
    exact Nat.div_mul_cancel (mem_filter.mp ha).2
  · intro a _
    exact Nat.mul_div_cancel a hd

private theorem coprime_pairs_iff_totient {k : ℕ} (hk : 0 < k) :
    (((Icc 1 k) ×ˢ (Icc 1 k)).filter (fun ab : ℕ × ℕ ↦ ab.1.Coprime ab.2)).card + 1 =
      2 * totientSum k := by
  let P := (Icc 1 k) ×ˢ (Icc 1 k)
  let U := P.filter (fun ab : ℕ × ℕ ↦ ab.1 < ab.2 ∧ ab.1.Coprime ab.2)
  let V := P.filter (fun ab : ℕ × ℕ ↦ ab.2 < ab.1 ∧ ab.1.Coprime ab.2)
  have hc : U.card = V.card := by
    refine card_bij' (fun ab _ ↦ ab.swap) (fun ab _ ↦ ab.swap) ?_ ?_ (by simp) (by simp)
    · intro ab hab
      simpa only [U, V, P, mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap,
        and_comm (a := ab.2 ∈ Icc 1 k), Nat.coprime_comm (n := ab.2)] using hab
    · intro ab hab
      simpa only [U, V, P, mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap,
        and_comm (a := ab.2 ∈ Icc 1 k), Nat.coprime_comm (n := ab.2)] using hab
  have hdis : Disjoint U V := disjoint_left.mpr (fun ab ha hb ↦
    (not_lt_of_gt (mem_filter.mp ha).2.1) (mem_filter.mp hb).2.1)
  have hnot : (1, 1) ∉ U ∪ V := by simp [U, V]
  have hset : P.filter (fun ab : ℕ × ℕ ↦ ab.1.Coprime ab.2) = insert (1,1) (U ∪ V) := by
    ext ab
    obtain ⟨a,b⟩ := ab
    simp only [mem_filter, P, U, V, mem_insert, mem_union, mem_product, mem_Icc, Prod.mk.injEq]
    constructor
    · rintro ⟨hab, hcop⟩
      rcases lt_trichotomy a b with hab' | rfl | hab'
      · exact Or.inr (Or.inl ⟨hab, hab', hcop⟩)
      · have h := (Nat.coprime_self _).mp hcop
        exact Or.inl ⟨h,h⟩
      · exact Or.inr (Or.inr ⟨hab, hab', hcop⟩)
    · rintro (⟨rfl,rfl⟩ | ⟨h,_,hc⟩ | ⟨h,_,hc⟩)
      · exact ⟨⟨⟨le_rfl,hk⟩,⟨le_rfl,hk⟩⟩, Nat.coprime_one_left _⟩
      · exact ⟨h,hc⟩
      · exact ⟨h,hc⟩
  have ht : (∑ b ∈ Icc 1 k, b.totient) = 1 + U.card := by
    have hs : Icc 1 k = insert 1 (Icc 2 k) := by
      ext j
      simp only [mem_Icc, mem_insert]
      omega
    rw [hs, sum_insert (by simp), Nat.totient_one]
    congr 1
    have hu : U = (Icc 2 k).biUnion (fun b ↦ (nonintegralClasses b).image (fun a ↦ (a,b))) := by
      ext ab
      obtain ⟨a,b⟩ := ab
      simp only [U, P, mem_filter, mem_product, mem_Icc, mem_biUnion, mem_image,
        nonintegralClasses, mem_Ico, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨ha,_⟩,⟨_,hbk⟩⟩,hab,hcop⟩
        exact ⟨b, ⟨by omega, hbk⟩, a, ⟨⟨ha,hab⟩,hcop⟩, rfl, rfl⟩
      · rintro ⟨d, ⟨hd,hdk⟩, c, ⟨⟨hc,hcd⟩,hcop⟩, rfl, rfl⟩
        exact ⟨⟨⟨hc, hcd.le.trans hdk⟩,⟨by omega,hdk⟩⟩,hcd,hcop⟩
    rw [hu, card_biUnion]
    · apply sum_congr rfl
      intro d hd
      rw [card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h),
        nonintegralClasses_card (mem_Icc.mp hd).1]
    · intro a _ b _ hne
      apply disjoint_left.mpr
      intro z hz hz'
      obtain ⟨u, _, hu⟩ := mem_image.mp hz
      obtain ⟨v, _, hv⟩ := mem_image.mp hz'
      exact hne (congrArg Prod.snd (hu.trans hv.symm))
  change (P.filter (fun ab : ℕ × ℕ ↦ ab.1.Coprime ab.2)).card + 1 = 2 * totientSum k
  rw [hset, card_insert_of_notMem hnot, card_union_of_disjoint hdis, ← hc, totientSum, ht]
  omega

private theorem totient_moebius {k : ℕ} (hk : 0 < k) :
    2 * (totientSum k : ℝ) - 1 = ∑ d ∈ Icc 1 k, (μ d : ℝ) * ((k / d : ℕ) : ℝ)^2 := by
  let P := (Icc 1 k) ×ˢ (Icc 1 k)
  have h : ((P.filter (fun ab : ℕ × ℕ ↦ ab.1.Coprime ab.2)).card : ℝ) =
    2 * (totientSum k : ℝ) - 1 := by
    have hh := congrArg (fun n : ℕ ↦ (n : ℝ)) (coprime_pairs_iff_totient hk)
    push_cast at hh
    exact (eq_sub_iff_add_eq).2 hh
  rw [← h, card_filter, Nat.cast_sum]
  simp only [apply_ite, Nat.cast_one, Nat.cast_zero]
  rw [sum_congr rfl (fun ab hab ↦ moebius_pair_indicator hab), sum_comm]
  apply sum_congr rfl
  intro d hd
  change (∑ ab ∈ (Icc 1 k) ×ˢ (Icc 1 k), if d ∣ ab.1 ∧ d ∣ ab.2 then (μ d : ℝ) else 0) = _
  rw [← sum_filter, filter_product, sum_const, card_product, card_multiples (mem_Icc.mp hd).1,
    nsmul_eq_mul, Nat.cast_mul, pow_two, mul_comm]

private noncomputable def muTerm (n : ℕ) : ℝ := (μ n : ℝ) / (n : ℝ)^2

private theorem mu_abs_le (d : ℕ) : |(μ d : ℝ)| ≤ 1 := by
  exact_mod_cast (abs_moebius_le_one (n := d))

private theorem muTerm_abs_le (d : ℕ) : |muTerm d| ≤ 1 / (d : ℝ)^2 := by
  rw [muTerm, abs_div, abs_of_nonneg (sq_nonneg (d : ℝ))]
  exact div_le_div_of_nonneg_right (mu_abs_le d) (sq_nonneg _)

private theorem summable_muTerm : Summable muTerm :=
  ((Real.summable_one_div_nat_pow (p := 2)).2 (by decide)).of_norm_bounded
    (fun n ↦ by rw [Real.norm_eq_abs]; apply muTerm_abs_le)

private theorem moebius_tsum : ∑' n, muTerm n = 6 / Real.pi^2 := by
  have h := LSeries_zeta_mul_Lseries_moebius (s := (2 : ℂ)) (by norm_num)
  rw [LSeries_zeta_eq_riemannZeta (by norm_num : 1 < (2 : ℂ).re), riemannZeta_two] at h
  have hh : LSeries (fun n ↦ (μ n : ℂ)) 2 = ((∑' n, muTerm n : ℝ) : ℂ) := by
    rw [LSeries, Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    by_cases hn : n = 0
    · subst n
      simp [muTerm]
    · rw [LSeries.term_of_ne_zero hn, show (2 : ℂ) = ((2 : ℕ) : ℂ) from rfl, Complex.cpow_natCast]
      simp only [muTerm, Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_pow,
        Complex.ofReal_natCast]
  rw [hh, ← Complex.ofReal_pow, ← Complex.ofReal_ofNat 6, ← Complex.ofReal_div,
    ← Complex.ofReal_mul, ← Complex.ofReal_one, Complex.ofReal_inj] at h
  apply (eq_div_iff (pow_ne_zero _ Real.pi_pos.ne')).mpr
  linarith [congrArg (fun x : ℝ ↦ 6 * x) h]

private theorem inv_square_tail {k : ℕ} (hk : 0 < k) :
    ∑' n : ℕ, 1 / (((n + (k + 1) : ℕ) : ℝ)^2) ≤ 1 / (k : ℝ) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hp : (-2 : ℝ) < -1 := by norm_num
  have hanti : AntitoneOn (fun x : ℝ ↦ x ^ (-2 : ℝ)) (Set.Ici (k : ℝ)) := by
    intro a ha b _ hab
    exact Real.rpow_le_rpow_of_nonpos (hk'.trans_le ha) hab (by norm_num)
  have hh := hanti.tsum_comp_add_le_integral k (integrableOn_Ioi_rpow_of_lt hp hk')
    (fun t ht ↦ Real.rpow_nonneg (hk'.trans ht).le _)
  rw [integral_Ioi_rpow_of_lt hp hk', show (-2 : ℝ) + 1 = -1 by norm_num,
    Real.rpow_neg_one, div_neg, div_one, neg_neg] at hh
  simpa [Nat.cast_add, add_assoc, one_div] using hh

/-- Explicit summatory totient estimate from lattice-point counts and the
Möbius Dirichlet series at two. -/
theorem totientSum_le {k : ℕ} (hk : 0 < k) :
    (totientSum k : ℝ) ≤ (3 / Real.pi^2) * (k : ℝ)^2 + (k : ℝ) * (Real.log k + 2) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hf (d : ℕ) (hd : d ∈ Icc 1 k) :
      (μ d : ℝ) * ((k / d : ℕ) : ℝ)^2 ≤
        (k : ℝ)^2 * muTerm d + 2 * (k : ℝ) * (d : ℝ)⁻¹ := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
    let q : ℝ := (k : ℝ) / d
    let v : ℝ := ((k / d : ℕ) : ℝ)
    have hq : 0 ≤ q := by dsimp [q]; positivity
    have hv : 0 ≤ v := by dsimp [v]; positivity
    have hvq : v ≤ q := (le_div_iff₀ hd').2 (by dsimp only [v]; exact_mod_cast Nat.div_mul_le_self k d)
    have hqv : q ≤ v + 1 := (div_le_iff₀ hd').2 (by
      rw [add_mul, one_mul]
      dsimp only [v]
      exact_mod_cast (Nat.lt_div_mul_add (a := k) (show 0 < d from (mem_Icc.mp hd).1)).le)
    have hsq : 0 ≤ q^2-v^2 := sub_nonneg.mpr (pow_le_pow_left₀ hv hvq _)
    have hsqu : q^2-v^2 ≤ 2*q := by
      calc
        _ = (q-v)*(q+v) := by ring
        _ ≤ 1 * (2*q) := mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
        _ = _ := one_mul _
    have hmu : -(μ d : ℝ) ≤ 1 := (neg_le_abs _).trans (mu_abs_le d)
    have hh := ((mul_le_mul_of_nonneg_right hmu hsq).trans_eq (one_mul _)).trans hsqu
    have he : (k : ℝ)^2 * muTerm d = (μ d : ℝ)*q^2 := by dsimp [q, muTerm]; rw [div_pow]; ring
    rw [he]
    change (μ d : ℝ) * v^2 ≤ (μ d : ℝ)*q^2 + 2 * (k : ℝ) * (d : ℝ)⁻¹
    rw [show 2 * (k : ℝ) * (d : ℝ)⁻¹ = 2*q by simp only [q, div_eq_mul_inv, mul_assoc]]
    linarith only [hh]
  have h := sum_le_sum hf
  simp only [sum_add_distrib, ← mul_sum] at h
  have hH : (harmonic k : ℝ) = ∑ d ∈ Icc 1 k, (d : ℝ)⁻¹ := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    simp only [Rat.cast_inv, Rat.cast_natCast]
  rw [← totient_moebius hk, ← hH] at h
  have htail : -(1 / (k : ℝ)) ≤ ∑' n : ℕ, muTerm (n + (k+1)) := by
    have hs : Summable (fun n : ℕ ↦ muTerm (n+(k+1))) := (summable_nat_add_iff _).2 summable_muTerm
    have hb := (summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)^2) (k+1)).2
      ((Real.summable_one_div_nat_pow (p := 2)).2 (by decide))
    have hh := hs.neg.tsum_le_tsum (fun n ↦ (neg_le_abs (muTerm (n+(k+1)))).trans (muTerm_abs_le _)) hb
    rw [tsum_neg] at hh
    linarith only [hh, inv_square_tail hk]
  have he := summable_muTerm.sum_add_tsum_nat_add (k+1)
  rw [moebius_tsum] at he
  have hr : ∑ n ∈ range (k+1), muTerm n = ∑ n ∈ Icc 1 k, muTerm n := by
    rw [← Nat.Ico_zero_eq_range, Finset.Ico_add_one_right_eq_Icc]
    apply (sum_subset (Icc_subset_Icc_left (by decide : 0 ≤ 1)) ?_).symm
    intro n hn hnot
    have : n = 0 := by simp only [mem_Icc] at hn hnot; omega
    subst n
    simp [muTerm]
  rw [hr] at he
  have hb := mul_le_mul_of_nonneg_left (show ∑ n ∈ Icc 1 k, muTerm n ≤ 6 / Real.pi^2 + 1/k by
    linarith only [he, htail]) (sq_nonneg (k : ℝ))
  have hh := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log k) (show 0 ≤ 2 * (k : ℝ) by positivity)
  have hkdiv : (k : ℝ)^2 * (1 / (k : ℝ)) = (k : ℝ) := by field_simp
  rw [mul_add, hkdiv] at hb
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  simp only [div_eq_mul_inv] at hb ⊢
  linarith only [h, hb, hh, hk1]

end EvenBetaCounts
