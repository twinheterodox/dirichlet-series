module

/- Adapted for the fifteen-value parameters from telaviv/beta-irrationality v1.0
   (Apache-2.0). See the attribution and license in krisman-beta/lean. -/
public import FifteenBeta.Arith.LemmaA
public import FifteenBeta.Concrete.Blocks
public import BetaIrrational.I3.Arith.Integrality

@[expose] public section


set_option linter.unusedSectionVars false

namespace BetaIrr.Fifteen.Arith

open Finset BetaIrr.Arith
open BetaIrr.PFData (Bq)

open BetaIrr.I3.Arith (padicValRat_prod)

/-- The large prime range in the fifteen-value paper is p² > 7n. -/
def NN (m : ℕ) : ℕ := 672 * (m + 1)

/-- `w_l = 2k + 1 + 2l`, so that `u_l = -w_l/2`. -/
def wl (k : ℕ) (l : ℤ) : ℤ := 2 * k + 1 + 2 * l

lemma u_eq (k : ℕ) (l : ℤ) : -(k : ℚ) - 1 / 2 - l = -((wl k l : ℤ) : ℚ) / 2 := by
  unfold wl; push_cast; ring

lemma wl_ne_zero (k : ℕ) (l : ℤ) : wl k l ≠ 0 := by unfold wl; omega

lemma wl_natAbs_lt (m k : ℕ) (hk : k ≤ nOf m) (l : ℤ) (hl : l ∈ zeroSet m) :
    (wl k l).natAbs < NN m := by
  unfold wl NN; unfold zeroSet at hl; unfold nOf at hk
  rw [mem_Icc] at hl
  omega

lemma d_natAbs_le (m k k' : ℕ) (hk : k ≤ nOf m) (hk' : k' ≤ nOf m) :
    ((k' : ℤ) - k).natAbs ≤ nOf m := by omega

lemma nOf_lt_NN (m : ℕ) : nOf m < NN m := by unfold nOf NN; omega

lemma d_cast (k k' : ℕ) : ((k' : ℚ) - k) = (((k' : ℤ) - k : ℤ) : ℚ) := by push_cast; ring

lemma e_cast (m k : ℕ) : ((nOf m : ℚ) - 2 * k) = (((nOf m : ℤ) - 2 * k : ℤ) : ℚ) := by
  push_cast; ring

/-- `c_p(k) = Σ_l μ(l) [p ∣ w_l] + e [p ∣ n - 2k]` (here `μ = 3`, `e = 1`). -/
def cp (m p k : ℕ) : ℤ :=
  ∑ l ∈ zeroSet m, 3 * (if (p : ℤ) ∣ wl k l then 1 else 0) +
    (if (p : ℤ) ∣ (nOf m : ℤ) - 2 * k then 1 else 0)

/-- `P_{p,j}(k) = #{k' ∈ [a_j, b_j], k' ≠ k : p ∣ k' - k}`. -/
def Ppj (m p k : ℕ) (b : ℕ × ℕ) : ℕ :=
  (((blockSet m b).erase k).filter (fun k' : ℕ => (p : ℤ) ∣ (k' : ℤ) - k)).card

/-- The Lemma A(b) exponent at `k` (sharp range `√𝒩 < p ≤ n`). -/
def eSharp (m p k : ℕ) : ℤ :=
  etot m k (if (p : ℤ) ∣ (nOf m : ℤ) - 2 * k then 1 else 0)
    (fun l => if (p : ℤ) ∣ wl k l then 1 else 0)
    (fun k' => -(if (p : ℤ) ∣ (k' : ℤ) - k then 1 else 0))

lemma eSharp_eq (m p k : ℕ) :
    eSharp m p k = cp m p k - (blocks.map (fun b => (b.2 : ℤ) * Ppj m p k b)).sum := by
  unfold eSharp etot cp Ppj
  have h : ∀ b : ℕ × ℕ, (b.2 : ℤ) * ∑ k' ∈ (blockSet m b).erase k,
      -(if (p : ℤ) ∣ (k' : ℤ) - k then 1 else 0)
      = -((b.2 : ℤ) * ((((blockSet m b).erase k).filter
          (fun k' : ℕ => (p : ℤ) ∣ (k' : ℤ) - k)).card : ℤ)) := by
    intro b
    rw [sum_neg_distrib, Finset.sum_boole]
    ring
  simp_rw [h]
  have hneg : ∀ l : List (ℕ × ℕ), ∀ f : ℕ × ℕ → ℤ,
      (l.map (fun b => -f b)).sum = -(l.map f).sum := by
    intro l f; induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [hneg]
  ring

/-- `ν_p(k)` for odd `p` (Lemma A(c) exponent). -/
noncomputable def nuSmall (m p k : ℕ) : ℤ :=
  etot m k 0 (fun l => (padicValInt p (wl k l) : ℤ)) (fun k' => -(padicValInt p ((k' : ℤ) - k) : ℤ))

/-- `ν_2(k)`. -/
noncomputable def nu2 (m k : ℕ) : ℤ :=
  etot m k 1 (fun _ => -1) (fun k' => -(padicValInt 2 ((k' : ℤ) - k) : ℤ))

/-- A class repeats if the address can be shifted by p within the pole interval. -/
def repeats (n p k : ℕ) : Prop := k + p ≤ n ∨ p ≤ k

instance (n p k : ℕ) : Decidable (repeats n p k) := by unfold repeats; infer_instance

/-- Only repeated classes enter the sharp bound. -/
def Esharp (m p : ℕ) : ℤ :=
  max 0 ((range (nOf m + 1)).sup' nonempty_range_add_one
    (fun k => if repeats (nOf m) p k then (Bk m k : ℤ) + 2 - eSharp m p k else 0))

theorem sharp_le (m p k : ℕ) (hk : k ≤ nOf m) (hr : repeats (nOf m) p k) :
    (Bk m k : ℤ) + 2 - eSharp m p k ≤ Esharp m p := by
  have h := le_sup' (fun k => if repeats (nOf m) p k then
      (Bk m k : ℤ) + 2 - eSharp m p k else 0)
    (show k ∈ range (nOf m+1) from mem_range.mpr (by omega))
  rw [ite_eq_left hr] at h
  exact h.trans (le_max_right _ _)

/-- `E_p` for odd `p ≤ √𝒩`: `max_k (-ν_p(k)) + (S+2) ⌊log_p 𝒩⌋`. -/
noncomputable def Esmall (m p : ℕ) : ℤ :=
  (range (nOf m + 1)).sup' nonempty_range_add_one (fun k => -nuSmall m p k) +
    33 * (Nat.log p (NN m) : ℤ)

/-- `E_2 = max_k (-ν_2(k)) + S ⌊log_2 n⌋`. -/
noncomputable def E2 (m : ℕ) : ℤ :=
  (range (nOf m + 1)).sup' nonempty_range_add_one (fun k => -nu2 m k) +
    31 * (Nat.log 2 (nOf m) : ℤ)

/-- The exponent `E_p` of PROOF_BETA §4 (`μ_in = 3`). -/
noncomputable def Ep (m p : ℕ) : ℤ :=
  if p = 2 then E2 m
  else if nOf m < p then 0
  else if NN m < p ^ 2 then Esharp m p
  else Esmall m p

/-- `D_n = Π_{p ≤ 2n+1} p^{E_p}`. -/
noncomputable def D (m : ℕ) : ℚ :=
  ∏ p ∈ (range (2 * nOf m + 2)).filter Nat.Prime, (p : ℚ) ^ (Ep m p)

/-! ### `D` -/

theorem D_pos (m : ℕ) : 0 < D m := by
  unfold D
  refine prod_pos (fun p hp => zpow_pos ?_ _)
  exact_mod_cast (mem_filter.mp hp).2.pos

theorem Ep_eq_zero_of_lt {m p : ℕ} (hp2 : p ≠ 2) (h : nOf m < p) : Ep m p = 0 := by
  simp [Ep, hp2, h]

theorem padicValRat_D (m q : ℕ) [hq : Fact q.Prime] : padicValRat q (D m) = Ep m q := by
  unfold D
  rw [padicValRat_prod _ _ (fun p hp => zpow_ne_zero _ (by exact_mod_cast (mem_filter.mp hp).2.ne_zero))]
  have hv : ∀ p ∈ (range (2 * nOf m + 2)).filter Nat.Prime,
      padicValRat q ((p : ℚ) ^ Ep m p) = if p = q then Ep m q else 0 := by
    intro p hp
    have hp' := (mem_filter.mp hp).2
    rw [padicValRat.zpow, padicValRat.of_nat]
    split_ifs with hpq
    · subst hpq; simp
    · have : ¬ q ∣ p := fun h => hpq ((Nat.prime_dvd_prime_iff_eq hq.out hp').mp h).symm
      simp [multiplicity_eq_zero_of_not_dvd this]
  rw [sum_congr rfl hv, sum_ite_eq']
  split_ifs with hmem
  · rfl
  · have hq2 : q ≠ 2 := by
      rintro rfl; apply hmem; simp [Nat.prime_two, nOf]
    have : nOf m < q := by
      by_contra hc
      apply hmem
      simp only [mem_filter, mem_range]
      exact ⟨by omega, hq.out⟩
    rw [Ep_eq_zero_of_lt hq2 this]

/-- Integrality from per-prime bounds. -/
theorem int_of_vge_Ep (m : ℕ) {x : ℚ} (h : ∀ q : ℕ, q.Prime → vge q (-Ep m q) x) :
    ∃ z : ℤ, (z : ℚ) = D m * x := by
  refine int_of_forall_vge (fun q hq => ?_)
  have : Fact q.Prime := ⟨hq⟩
  have hD : vge q (Ep m q) (D m) := fun _ => (padicValRat_D m q).ge
  simpa using vge_mul hD (h q hq)

end BetaIrr.Fifteen.Arith
