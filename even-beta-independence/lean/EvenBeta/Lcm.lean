module

public import EvenBeta.Denominators
public import Mathlib.Algebra.GCDMonoid.FinsetLemmas
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.NumberTheory.Chebyshev

@[expose] public section

/-! Valuations of products of distinct degrees. -/

namespace EvenBeta

/-- A subset of the largest weights saturates every superlevel-set count.
An added 1 in the objective ensures that zero weights are also selected
when there is room for them. -/
theorem exists_largest_weights {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (w : ι → ℕ) (d : ℕ) :
    ∃ t : Finset ι, t ⊆ s ∧ t.card ≤ d ∧
      ∀ e : ℕ, (t.filter (fun j ↦ e ≤ w j)).card =
        min d (s.filter (fun j ↦ e ≤ w j)).card := by
  let eligible := s.powerset.filter (fun t ↦ t.card ≤ d)
  let score (t : Finset ι) := ∑ j ∈ t, (w j + 1)
  have heligible : eligible.Nonempty := ⟨∅, by simp [eligible]⟩
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image eligible score heligible
  have ht' : t ⊆ s ∧ t.card ≤ d := by simpa [eligible] using ht
  refine ⟨t, ht'.1, ht'.2, ?_⟩
  intro e
  let T := t.filter (fun j ↦ e ≤ w j)
  let S := s.filter (fun j ↦ e ≤ w j)
  have htT : T ⊆ t := Finset.filter_subset _ _
  have hTS : T ⊆ S := by
    intro j hj
    obtain ⟨hjt, hwj⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨ht'.1 hjt, hwj⟩
  change T.card = min d S.card
  apply le_antisymm (le_min ((Finset.card_le_card htT).trans ht'.2) (Finset.card_le_card hTS))
  by_contra! h
  obtain ⟨b, hbS, hbT⟩ := Finset.exists_mem_notMem_of_card_lt_card (h.trans_le (min_le_right _ _))
  obtain ⟨hb, hbw⟩ := Finset.mem_filter.mp hbS
  have hbt : b ∉ t := fun hmem ↦ hbT (Finset.mem_filter.mpr ⟨hmem, hbw⟩)
  by_cases htd : t.card < d
  · have hnew : insert b t ∈ eligible := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hb, ht'.1⟩), ?_⟩
      rw [Finset.card_insert_of_notMem hbt]
      omega
    have hh := hmax (insert b t) hnew
    dsimp [score] at hh
    rw [Finset.sum_insert hbt] at hh
    omega
  · have hlt : T.card < t.card := by have := h.trans_le (min_le_left d S.card); omega
    obtain ⟨a, hat, haT⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have haw : w a < e := by
      by_contra! he
      exact haT (Finset.mem_filter.mpr ⟨hat, he⟩)
    have hberase : b ∉ t.erase a := fun hh ↦ hbt (Finset.mem_of_mem_erase hh)
    have hnew : insert b (t.erase a) ∈ eligible := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr
        (Finset.insert_subset_iff.mpr ⟨hb, (Finset.erase_subset _ _).trans ht'.1⟩), ?_⟩
      rw [Finset.card_insert_of_notMem hberase, Finset.card_erase_add_one hat]
      exact ht'.2
    have hh := hmax (insert b (t.erase a)) hnew
    dsimp [score] at hh
    rw [Finset.sum_insert hberase] at hh
    have he := Finset.sum_erase_add t (fun j ↦ w j + 1) hat
    omega

private theorem card_filter_Icc_dvd (k q : ℕ) :
    ((Finset.Icc 1 k).filter (fun j ↦ q ∣ j)).card = k / q := by
  rw [← Nat.card_multiples' k q]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  omega

private theorem factors_of_degrees_nonzero {k : ℕ} {t : Finset ℕ}
    (ht : t ⊆ Finset.Icc 1 k) : ∀ j ∈ t, j ≠ 0 :=
  fun _ hj ↦ Nat.ne_of_gt (Finset.mem_Icc.mp (ht hj)).1

theorem delta_ne_zero (d k : ℕ) : delta d k ≠ 0 := by
  apply Finset.lcm_ne_zero_iff.mpr
  intro t ht
  apply Finset.prod_ne_zero_iff.mpr
  exact factors_of_degrees_nonzero (Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1)

private theorem factorization_lcm_le_iff {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℕ) (h : ∀ j ∈ s, f j ≠ 0) (p e : ℕ) :
    (s.lcm f).factorization p ≤ e ↔ ∀ j ∈ s, (f j).factorization p ≤ e := by
  rw [Finset.factorization_lcm h, Finset.sup_le_iff]

private theorem factorization_lt_succ {p j : ℕ} (hp : p.Prime) (hj : 0 < j) :
    j.factorization p ≤ j := by
  have hdiv := (hp.pow_dvd_iff_le_factorization hj.ne').mpr (le_refl (j.factorization p))
  calc
    j.factorization p ≤ 2 ^ j.factorization p := Nat.le_of_lt Nat.lt_two_pow_self
    _ ≤ p ^ j.factorization p := Nat.pow_le_pow_left hp.two_le _
    _ ≤ j := Nat.le_of_dvd hj hdiv

private theorem sum_weights_eq_layers {ι : Type*} [DecidableEq ι]
    (t : Finset ι) (w : ι → ℕ) (k : ℕ) (h : ∀ j ∈ t, w j ≤ k) :
    (∑ j ∈ t, w j) = ∑ e ∈ Finset.range k, (t.filter (fun j ↦ e + 1 ≤ w j)).card := by
  have he (e : ℕ) : (t.filter (fun j ↦ e + 1 ≤ w j)).card =
      ∑ j ∈ t, if e + 1 ≤ w j then 1 else 0 := by
    simp
  simp only [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.sum_filter]
  have hf : (Finset.range k).filter (fun e ↦ e + 1 ≤ w j) = Finset.range (w j) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_range]
    have := h j hj
    omega
  rw [hf]
  simp

/-- The valuation of the distinct-product least common multiple is the
sum of the saturated counts of available multiples of each prime power. -/
theorem factorization_delta {p : ℕ} (hp : p.Prime) (d k : ℕ) :
    (delta d k).factorization p = ∑ e ∈ Finset.range k, min d (k / p ^ (e + 1)) := by
  classical
  let f (j : ℕ) := j.factorization p
  let bound := ∑ e ∈ Finset.range k, min d (k / p ^ (e + 1))
  have hmono {t : Finset ℕ} (ht : t ⊆ Finset.Icc 1 k) (e : ℕ) :
      (t.filter (fun j ↦ e + 1 ≤ f j)).card ≤ k / p ^ (e + 1) := by
    rw [← card_filter_Icc_dvd]
    apply Finset.card_le_card
    intro j hj
    obtain ⟨hj, hv⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨ht hj, (hp.pow_dvd_iff_le_factorization
      (factors_of_degrees_nonzero ht j hj)).2 hv⟩
  have hweight {t : Finset ℕ} (ht : t ⊆ Finset.Icc 1 k) :
      (∏ j ∈ t, j).factorization p =
        ∑ e ∈ Finset.range k, (t.filter (fun j ↦ e + 1 ≤ f j)).card := by
    rw [Nat.factorization_prod_apply (factors_of_degrees_nonzero ht)]
    exact sum_weights_eq_layers t f k (fun j hj ↦
      (factorization_lt_succ hp (Finset.mem_Icc.mp (ht hj)).1).trans
        (Finset.mem_Icc.mp (ht hj)).2)
  have hnonzero : ∀ t ∈ degreeSets d k, (∏ j ∈ t, j) ≠ 0 := by
    intro t ht
    apply Finset.prod_ne_zero_iff.mpr
    exact factors_of_degrees_nonzero (Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1)
  change (delta d k).factorization p = bound
  apply le_antisymm
  · unfold delta
    apply (factorization_lcm_le_iff (degreeSets d k) _ hnonzero p bound).mpr
    intro t ht
    obtain ⟨hts, hcard⟩ := Finset.mem_filter.mp ht
    have hsub := Finset.mem_powerset.mp hts
    rw [hweight hsub]
    exact Finset.sum_le_sum fun e _ ↦ le_min
      ((Finset.card_filter_le _ _).trans hcard) (hmono hsub e)
  · obtain ⟨t, hsub, hcard, htop⟩ := exists_largest_weights (Finset.Icc 1 k) f d
    have hprod : (∏ j ∈ t, j).factorization p ≤ (delta d k).factorization p :=
      (hp.pow_dvd_iff_le_factorization (delta_ne_zero d k)).1
        (((hp.pow_dvd_iff_le_factorization
          (Finset.prod_ne_zero_iff.mpr (factors_of_degrees_nonzero hsub))).2 le_rfl).trans
          (product_dvd_delta hsub hcard))
    rw [hweight hsub] at hprod
    convert hprod using 1
    apply Finset.sum_congr rfl
    intro e _
    rw [htop, ← card_filter_Icc_dvd]
    congr 2
    ext j
    simp only [Finset.mem_filter]
    constructor <;> rintro ⟨hj, h⟩
    · exact ⟨hj, (hp.pow_dvd_iff_le_factorization
        (Nat.ne_of_gt (Finset.mem_Icc.mp hj).1)).1 h⟩
    · exact ⟨hj, (hp.pow_dvd_iff_le_factorization
        (Nat.ne_of_gt (Finset.mem_Icc.mp hj).1)).2 h⟩

open Nat (lcmUpto lcmUpto_ne_zero)

private theorem pow_le_iff_le_factorization_lcmUpto {p : ℕ} (hp : p.Prime)
    {e k : ℕ} (he : 0 < e) : p ^ e ≤ k ↔ e ≤ (lcmUpto k).factorization p := by
  rw [Nat.factorization_lcmUpto k hp]
  by_cases hk : k = 0
  · simp [hk, he.ne', hp.ne_zero]
  · exact (Nat.le_log_iff_pow_le hp.one_lt hk).symm

private theorem factorization_lcmUpto {p : ℕ} (hp : p.Prime) {k N : ℕ} (hk : k ≤ N) :
    (lcmUpto k).factorization p =
      ∑ e ∈ Finset.range N, if p ^ (e + 1) ≤ k then 1 else 0 := by
  let v := (lcmUpto k).factorization p
  have hv : v ≤ k := by
    by_cases h : v = 0
    · simp [h]
    · have hpow := (pow_le_iff_le_factorization_lcmUpto hp (Nat.pos_of_ne_zero h)).2
        (show v ≤ (lcmUpto k).factorization p from le_rfl)
      exact ((Nat.le_of_lt Nat.lt_two_pow_self).trans
        (Nat.pow_le_pow_left hp.two_le v)).trans hpow
  change v = _
  rw [← Finset.sum_filter]
  have hset : (Finset.range N).filter (fun e ↦ p ^ (e + 1) ≤ k) = Finset.range v := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_range]
    rw [pow_le_iff_le_factorization_lcmUpto hp (Nat.succ_pos e)]
    change e < N ∧ e + 1 ≤ v ↔ e < v
    omega
  rw [hset]
  simp

/-- The product formula in the distinct-denominators lemma of Section 4. -/
theorem delta_eq_prod_lcm (d k : ℕ) :
    delta d k = ∏ j ∈ Finset.Icc 1 d, lcmUpto (k / j) := by
  apply Nat.factorization_inj (delta_ne_zero d k)
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ lcmUpto_ne_zero (k / j))
  ext p
  by_cases hp : p.Prime
  · rw [factorization_delta hp, Nat.factorization_prod_apply
      (fun j _ ↦ lcmUpto_ne_zero (k / j))]
    simp_rw [factorization_lcmUpto hp (Nat.div_le_self k _)]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    rw [← Finset.sum_filter]
    have hset : (Finset.Icc 1 d).filter (fun j ↦ p ^ (e + 1) ≤ k / j) =
        Finset.Icc 1 (min d (k / p ^ (e + 1))) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]
      constructor
      · rintro ⟨⟨hj, hjd⟩, hd⟩
        have h := (Nat.le_div_iff_mul_le hj).1 hd
        rw [mul_comm] at h
        exact ⟨hj, hjd, (Nat.le_div_iff_mul_le (pow_pos hp.pos _)).2 h⟩
      · rintro ⟨hj, hjd, hd⟩
        have h := (Nat.le_div_iff_mul_le (pow_pos hp.pos _)).1 hd
        rw [mul_comm] at h
        exact ⟨⟨hj, hjd⟩, (Nat.le_div_iff_mul_le hj).2 h⟩
    rw [hset]
    simp
  · simp only [Nat.factorization_eq_zero_of_not_prime _ hp]

end EvenBeta
