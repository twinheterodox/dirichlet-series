module
public import MobiusGap.Zeta
@[expose] public section

/-! A fixed positive gain survives passage from finite cubes to the Euler product. -/
noncomputable section
open Finset Filter Real
open scoped Topology
namespace MobiusGap

variable {s : ℝ} {a n m : ℕ} {P : Finset ℕ} {f g : ℕ → ℂ}

theorem below (N : ℕ) : Good 1 (Nat.primesBelow N) :=
  fun _ hp => ⟨(Nat.mem_primesBelow.mp hp).2,Nat.coprime_one_right _⟩

def cost (m : ℕ) := (2:ℝ)^m.primeFactors.card

theorem cost_pos (m : ℕ) : 0 < cost m := by unfold cost; positivity

theorem restrict (hs : 1 < s) (hm : 0 < m) (hp : Good 1 P) :
    ∃ Q, Good m Q ∧ B s P ≤ cost m * B s Q := by
  let Q := P.filter (fun p => p.Coprime m)
  let R := P.filter (fun p => ¬p.Coprime m)
  have hr : R ⊆ m.primeFactors := by
    intro p h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    have pp := (hp p h₁).1
    exact Nat.mem_primeFactors.mpr ⟨pp,pp.dvd_iff_not_coprime.mpr h₂,hm.ne'⟩
  refine ⟨Q,fun p h => ⟨(hp p (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩,?_⟩
  have hb : B s R ≤ cost m := by
    calc
      _ ≤ ∏ _p ∈ R, (2 : ℝ) := prod_le_prod₀ (fun _ _ => add_nonneg zero_le_one (wt_nn _ _))
        fun p h => by linarith [wt_lt hs (Nat.mem_primeFactors.mp (hr h)).1]
      _ ≤ cost m := by
        rw [prod_const,cost]
        exact pow_le_pow_right₀ (by norm_num) (card_le_card hr)
  have he : B s Q * B s R = B s P := prod_filter_mul_prod_filter_not _ _ _
  rw [← he,mul_comm]
  exact mul_le_mul_of_nonneg_right hb (B_nn s Q)

def gain (s : ℝ) (n : ℕ) := wt s (n^2)^2 / cost (n^2)

theorem Pair.gain_bound (h : Pair f g) (hg : g 1 ≠ 0) (hn : 1 < n) (hf : f n ≠ 0)
    (hs : 1 < s) : (1 + MobiusGap.gain s n) * Z s ≤ D g s * D f s := by
  apply le_of_tendsto ((euler_B hs).const_mul (1 + MobiusGap.gain s n))
  refine Eventually.of_forall fun N => ?_
  have hP := below N
  obtain ⟨Q,hQ,he⟩ := restrict hs (show 0 < n^2 by positivity) hP
  refine le_trans ?_ (h.two_cubes hg hn hf hP hQ hs)
  rw [add_mul,one_mul,MobiusGap.gain,div_mul_eq_mul_div, mul_div_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((div_le_iff₀ (cost_pos _)).mpr (by rwa [mul_comm])) (sq_nonneg _))

theorem Pair.lower (h : Pair f g) (ha : First a g) (hn : 1 < n) (hf : f (a*n) ≠ 0)
    (hs : 1 < s) : wt s a ^ 2 * (1 + gain s n) * Z s ≤ D g s * D f s := by
  have k := (h.scale ha.1).gain_bound (h.start ha) hn hf hs
  have l := mul_le_mul_of_nonneg_left k (sq_nonneg (wt s a))
  have r := mul_le_mul (scale_input hs ha.1 g) (scale_output hs ha.1 f)
    (mul_nonneg (wt_nn _ _) (D_nn _ _)) (D_nn _ _)
  linarith only [l,r]

theorem Pair.only_one (h : Pair f g) (hg : g 1 ≠ 0) (hf : ∀ n, 1 < n → f n = 0)
    (hs : 1 < s) : Z s ≤ D g s := by
  apply le_of_tendsto (euler_B hs)
  refine Eventually.of_forall fun N => ?_
  have hP := below N
  refine (h.bound hg hP s).trans ?_
  have hu : A f s (Nat.primesBelow N) ≤ 1 := by
    rw [A_sum,sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
    · by_cases h₀ : f 1 = 0 <;> simp [num,term,wt,h₀]
    · intro S hS hne
      have k := hP.subset (mem_powerset.mp hS)
      have h₁ : num S ≠ 1 := by
        intro eq
        exact hne (by simpa [eq] using k.factors.symm)
      have h₂ : 1 < num S := lt_of_le_of_ne (Nat.one_le_iff_ne_zero.mpr k.sf.ne_zero) h₁.symm
      simp [term,hf _ h₂]
  exact (mul_le_of_le_one_right (A_nn _ _ _) hu).trans (A_le g hs hP)

theorem Pair.no_extra (h : Pair f g) (ha : First a g) (hf : ∀ n, 1 < n → f (a*n) = 0)
    (hs : 1 < s) : wt s a * Z s ≤ D g s :=
  (mul_le_mul_of_nonneg_left ((h.scale ha.1).only_one (h.start ha) hf hs)
    (wt_nn s a)).trans (scale_input hs ha.1 g)

end MobiusGap
