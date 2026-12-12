module

public import PeriodicDirichlet.Sides

@[expose] public section
noncomputable section
namespace PeriodicDirichlet
open AsymptoticBeta Finset Real

variable {T : Finset ℚ} {k s : ℕ} {c : ℝ}

def envelope (v : ↥T → ℝ × ℝ) (i : ↥T) := |(v i).1| + |(v i).2|

theorem mass_bound (k : ℕ) (v : ↥T → ℝ × ℝ) (r : ℝ → ℝ) (i : Atom T) :
    |sideMass k v r i| ≤ |tailMass k (envelope v) r i| := by
  have hn : 0 ≤ envelope v i.1 := by unfold envelope;positivity
  rw [sideMass,tailMass,abs_mul,abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  split
  · rw [abs_of_nonneg hn]
    exact le_add_of_nonneg_right (abs_nonneg _)
  split
  · rw [abs_neg,abs_of_nonneg hn]
    exact le_add_of_nonneg_left (abs_nonneg _)
  exact le_rfl

theorem side_moments (hT : ∀ t ∈ T, 0 < t ∧ t < 1) (hR : ∀ t ∈ T, 1-t ∈ T)
    (hs : Even s) (hk : 0 < k) (v : ↥T → ℝ × ℝ)
    {b : ℝ} (hb : 0 < b) (hb' : ∀ t : ↥T, b ≤ (t.val:ℝ))
    {d : ℕ} (hd : 2*k*T.card + d + 1 ≤ 2*k*s) :
    Moments (sideMass k v (kernel T s k c)) atom d := by
  intro j hj
  apply (kernel_moments (c := c) hT hR hs hk (envelope v) hb hb' hd j hj).norm.of_norm_bounded
  intro i
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (mass_bound _ _ _ _) (abs_nonneg _)

theorem side_gram_bound (hT : ∀ t ∈ T, 0 < t ∧ t < 1) (hR : ∀ t ∈ T, 1-t ∈ T)
    (hs : Even s) (hk : 0 < k) (v : ↥T → ℝ × ℝ)
    {b : ℝ} (hb : 0 < b) (hb' : ∀ t : ↥T, b ≤ (t.val:ℝ))
    {m e : ℕ} (hd : 2*k*T.card + 2*m + e ≤ 2*k*s) (i j : Fin m) :
    |gram (sideMass k v (kernel T s k c)) atom (testPoly T k) m i j| *
      gain T.card (2*k) i.val ^ e ≤ weightSum (envelope v) *
      (majorant (2*k) T.card s c b * (↑(2*k:ℕ):ℝ)^(i.val+j.val) * (↑(2*k:ℕ):ℝ)^2) := by
  let p (a : Atom T) := (testPoly T k i.val).eval (atom a) * (testPoly T k j.val).eval (atom a)
  let w := sideMass k v (kernel T s k c)
  have hg : 0 ≤ gain T.card (2*k) i.val := by unfold gain; positivity
  change |∑' a, w a * p a| * _ ≤ _
  rw [← abs_of_nonneg (pow_nonneg hg e),← abs_mul,← tsum_mul_right,← Real.norm_eq_abs]
  apply tsum_of_norm_bounded ((baseWeight_sum (envelope v)).hasSum.mul_right _)
  intro a
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hg e)]
  have hle : |w a * p a| ≤ |tailMass k (envelope v) (kernel T s k c) a * p a| := by
    rw [abs_mul (w a) (p a),abs_mul (tailMass _ _ _ _) (p a)]
    exact mul_le_mul_of_nonneg_right (mass_bound _ _ _ _) (abs_nonneg _)
  apply (mul_le_mul_of_nonneg_right hle (pow_nonneg hg e)).trans
  by_cases hw : tailMass k (envelope v) (kernel T s k c) a = 0
  · have := baseWeight_nonneg (envelope v) a
    have := majorant_nonneg (2*k) T.card s c hb
    rw [hw,zero_mul,abs_zero,zero_mul]
    positivity
  obtain ⟨t,l,hx,_⟩ := positive_tail hT hR hs hk (envelope v) a hw
  apply atom_estimate hT hR hs hk (envelope v) a hb hb' (by omega) hg
  · unfold p
    rw [abs_mul,pow_add]
    exact mul_le_mul (testPoly_bound hT t hx _) (testPoly_bound hT t hx _)
      (abs_nonneg _) (by positivity)
  · intro t' l' hx' hp
    exact testPoly_gain hT hk t' hx' (left_ne_zero_of_mul hp)

theorem side_scaled_bound {T : Finset ℚ} {k s A m e : ℕ}
    (hT : ∀ t ∈ T, 0 < t ∧ t < 1) (hR : ∀ t ∈ T, 1-t ∈ T)
    (hs : Even s) (hs' : 0 < s) (hk : 0 < k) (v : ↥T → ℝ × ℝ)
    {b : ℝ} (hb : 0 < b) (hb' : ∀ t : ↥T, b ≤ (t.val:ℝ))
    (hd : 2*k*T.card + 2*m + e ≤ 2*k*s) (i j : Fin m) :
    |rescale (gram (sideMass k v (kernel T s k (factor (2*k) T.card s A))) atom
      (testPoly T k) m) ((Nat.lcmUpto (2*k):ℝ)^s) (E (2*k)) i j| *
      (gain T.card (2*k) i.val)^e ≤ uniform (2*k) s A (weightSum (envelope v)/b^s) := by
  have hh : T.card ≤ s := Nat.le_of_mul_le_mul_left (by omega : 2*k*T.card ≤ 2*k*s)
    (by positivity)
  exact cost_estimate (n := 2*k) (i := i.val) (j := j.val) (g := gain T.card (2*k) i.val ^ e) (by positivity) hs' hh (by omega) (by omega) hb
    (weightSum_nonneg (envelope v)) (side_gram_bound hT hR hs hk v hb hb' hd i j)

def sideMasses {T : Finset ℚ} (v : ↥T → ℝ × ℝ) (s A k : ℕ) :=
  sideMass k v (kernel T s k (factor (2*k) T.card s A))

def sideMinor {T : Finset ℚ} (v : ↥T → ℝ × ℝ) (s A k m : ℕ) : ℝ :=
  (rescale (hankel (moment (sideMasses v s A k) atom) m) ((Nat.lcmUpto (2*k):ℝ)^s) (E (2*k))).det

theorem sideMinor_ne {T : Finset ℚ} {v : ↥T → ℝ × ℝ} {s A k m : ℕ}
    (hne : (hankel (moment (sideMasses v s A k) atom) m).det ≠ 0) :
    sideMinor v s A k m ≠ 0 := by
  rw [sideMinor,rescale_det]
  have h := Nat.lcmUpto_ne_zero (2*k)
  exact div_ne_zero (mul_ne_zero (by positivity) hne)
    (pow_ne_zero _ (prod_pos (fun _ _ ↦ E_pos ..)).ne')

theorem sideMinor_small {T : Finset ℚ} (hT : ∀ t ∈ T, 0 < t ∧ t < 1)
    (hR : ∀ t ∈ T, 1-t ∈ T) {s A : ℕ} (hs : Even s) (ha : 0 < A)
    {H C : ℝ} (hH : 64 * (1 + (T.card:ℝ)) ≤ H) (hc : H < C)
    (hspace : H+2*C+100 < s)
    (hr : log A + 100*s + (s - H - 2*C) * log (H/C) < 0)
    (v : ↥T → ℝ × ℝ) (t : ↥T) (hv : (v t).1 ≠ (v t).2) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 2*k*T.card+2*m+1 ≤ 2*k*s ∧
      sideMinor v s A k m ≠ 0 ∧ |sideMinor v s A k m| < 1 := by
  have hcard : 0 < T.card := card_pos.mpr ⟨_,t.property⟩
  let b := (T.min' ⟨_,t.property⟩ : ℝ)
  have hb : 0 < b := by unfold b; exact_mod_cast (hT _ (T.min'_mem ⟨_,t.property⟩)).1
  have hb' (u : ↥T) : b ≤ (u.val:ℝ) := by unfold b; exact_mod_cast T.min'_le _ u.property
  have hh : 0 < H := by linarith
  have hC := hh.trans hc
  have hs' : 0 < s := by exact_mod_cast (show (0:ℝ) < s by linarith)
  let L := weightSum (envelope v) / b^s
  have hL : 0 ≤ L := div_nonneg (weightSum_nonneg (envelope v)) (by positivity)
  obtain ⟨k,M,hk,hM,hL',hl,hu,hd⟩ := choose_window (L := L) hc hH hspace
  let n := 2*k
  have hn : 0 < n := by unfold n; positivity
  have hsum : Moments (sideMasses v s A k) atom (M+s+T.card+M) :=
    side_moments hT hR hs hk v hb hb' hd
  obtain ⟨m,hm,hne⟩ := side_nonzero hT hR (factor_pos _ _ _ ha).ne' hk hv hM hsum
  obtain ⟨hml,hmu⟩ := mem_Icc.mp hm
  have hm1 : C*n ≤ 2*(m:ℝ) := hl.trans (by gcongr)
  have hm2 : 2*(m:ℝ) ≤ 2*C*n := le_trans (by gcongr) hu
  have h3 : (n:ℝ)*T.card+2*m+1 ≤ (n:ℝ)*s := by
    have h4 : (T.card:ℝ)+2*C+1 ≤ s := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) n),
      (show (1:ℝ) ≤ n by exact_mod_cast hn)]
  have hd' : n*T.card + 2*m + 1 ≤ n*s := by exact_mod_cast h3
  let e := n*s - (n*T.card + 2*m)
  have he : n*T.card + 2*m + e = n*s := by unfold e;omega
  have he' : ((s:ℝ) - H - 2*C)*n ≤ e := by
    have heq : (n:ℝ)*T.card + 2*m + e = (n:ℝ)*s := by exact_mod_cast he
    nlinarith [mul_le_mul_of_nonneg_left (show (T.card:ℝ) ≤ H by linarith)
      (Nat.cast_nonneg (α := ℝ) n)]
  have hmp := hM.trans_le hml
  refine ⟨k,m,hk,hmp,hd',sideMinor_ne hne,?_⟩
  have hsum' : Moments (sideMasses v s A k) atom (m+m) :=
    side_moments hT hR hs hk v hb hb' (by change n*T.card + _ + 1 ≤ n*s;omega)
  have hh' := gram_det (testPoly_monic T k) (testPoly_degree T k) hsum'
  have hlt := decay hn hs' ha (show m ≤ n*s by omega) hL hL' hh hc he' hr
  have hbound := small_det hcard hn hmp hC hH hm1 (by unfold uniform; positivity)
    hlt _ (side_scaled_bound (A := A) hT hR hs hs' hk v hb hb' he.le)
  rw [sideMinor,rescale_det,← hh']
  rwa [rescale_det] at hbound

end PeriodicDirichlet
