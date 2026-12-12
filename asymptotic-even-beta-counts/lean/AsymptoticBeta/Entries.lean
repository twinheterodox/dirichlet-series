module

public import AsymptoticBeta.Vanishing
public import AsymptoticBeta.Gram

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Finset
variable {T : Finset ℚ} {k s : ℕ} {c : ℝ}

def weightSum (v : ↥T → ℝ) := ∑' a, baseWeight v a

theorem weightSum_nonneg (v : ↥T → ℝ) : 0 ≤ weightSum v :=
  tsum_nonneg (baseWeight_nonneg v)

theorem gram_bound (hT : ∀ t ∈ T, 0 < t ∧ t < 1) (hR : ∀ t ∈ T, 1-t ∈ T)
    (hs : Even s) (hk : 0 < k) (v : ↥T → ℝ)
    {b : ℝ} (hb : 0 < b) (hb' : ∀ t : ↥T, b ≤ (t.val:ℝ))
    {m e : ℕ} (hd : 2*k*T.card + 2*m + e ≤ 2*k*s) (i j : Fin m) :
    |gram (tailMass k v (kernel T s k c)) atom (testPoly T k) m i j| *
      gain T.card (2*k) i.val ^ e ≤ weightSum v *
      (majorant (2*k) T.card s c b * (↑(2*k:ℕ):ℝ)^(i.val+j.val) * (↑(2*k:ℕ):ℝ)^2) := by
  let p (a : Atom T) := (testPoly T k i.val).eval (atom a) * (testPoly T k j.val).eval (atom a)
  let w := tailMass k v (kernel T s k c)
  have hg : 0 ≤ gain T.card (2*k) i.val := by unfold gain; positivity
  change |∑' a, w a * p a| * _ ≤ _
  rw [← abs_of_nonneg (pow_nonneg hg e),← abs_mul,← tsum_mul_right,← Real.norm_eq_abs]
  apply tsum_of_norm_bounded ((baseWeight_sum v).hasSum.mul_right _)
  intro a
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hg e)]
  by_cases hw : w a = 0
  · have := baseWeight_nonneg v a
    have := majorant_nonneg (2*k) T.card s c hb
    rw [hw,zero_mul,abs_zero,zero_mul]
    positivity
  obtain ⟨t,l,hx,_⟩ := positive_tail hT hR hs hk v a hw
  apply atom_estimate hT hR hs hk v a hb hb' (by omega) hg
  · unfold p
    rw [abs_mul,pow_add]
    exact mul_le_mul (testPoly_bound hT t hx _) (testPoly_bound hT t hx _)
      (abs_nonneg _) (by positivity)
  · intro t' l' hx' hp
    exact testPoly_gain hT hk t' hx' (left_ne_zero_of_mul hp)

end AsymptoticBeta
