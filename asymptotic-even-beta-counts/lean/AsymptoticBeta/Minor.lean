module

public import AsymptoticBeta.Decay

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Finset Real

def masses {T : Finset ℚ} (v : ↥T → ℝ) (s A k : ℕ) :=
  tailMass k v (kernel T s k (factor (2*k) T.card s A))

def minor {T : Finset ℚ} (v : ↥T → ℝ) (s A k m : ℕ) : ℝ :=
  (rescale (hankel (moment (masses v s A k) atom) m) ((Nat.lcmUpto (2*k):ℝ)^s) (E (2*k))).det

theorem minor_ne {T : Finset ℚ} {v : ↥T → ℝ} {s A k m : ℕ}
    (hne : (hankel (moment (masses v s A k) atom) m).det ≠ 0) :
    minor v s A k m ≠ 0 := by
  rw [minor,rescale_det]
  have h := Nat.lcmUpto_ne_zero (2*k)
  exact div_ne_zero (mul_ne_zero (by positivity) hne)
    (pow_ne_zero _ (prod_pos (fun _ _ ↦ E_pos ..)).ne')

theorem minor_small {T : Finset ℚ} (hT : ∀ t ∈ T, 0 < t ∧ t < 1)
    (hR : ∀ t ∈ T, 1-t ∈ T) {s A : ℕ} (hs : Even s) (ha : 0 < A)
    {H C : ℝ} (hH : 64 * (1 + (T.card:ℝ)) ≤ H) (hc : H < C)
    (hspace : H+2*C+100 < s)
    (hr : log A + 100*s + (s - H - 2*C) * log (H/C) < 0)
    (v : ↥T → ℝ) (t : ↥T) (hv : v t ≠ 0) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 2*k*T.card+2*m+1 ≤ 2*k*s ∧
      minor v s A k m ≠ 0 ∧ |minor v s A k m| < 1 := by
  have hcard : 0 < T.card := card_pos.mpr ⟨_,t.property⟩
  let b := (T.min' ⟨_,t.property⟩ : ℝ)
  have hb : 0 < b := by unfold b; exact_mod_cast (hT _ (T.min'_mem ⟨_,t.property⟩)).1
  have hb' (u : ↥T) : b ≤ (u.val:ℝ) := by unfold b; exact_mod_cast T.min'_le _ u.property
  have hh : 0 < H := by linarith
  have hC := hh.trans hc
  have hs' : 0 < s := by exact_mod_cast (show (0:ℝ) < s by linarith)
  let L := weightSum v / b^s
  have hL : 0 ≤ L := div_nonneg (weightSum_nonneg v) (by positivity)
  obtain ⟨k,M,hk,hM,hL',hl,hu,hd⟩ := choose_window (L := L) hc hH hspace
  let n := 2*k
  have hn : 0 < n := by unfold n; positivity
  have hsum : Moments (masses v s A k) atom (M+s+T.card+M) :=
    kernel_moments hT hR hs hk v hb hb' hd
  obtain ⟨m,hm,hne⟩ := kernel_nonzero hT hR (factor_pos _ _ _ ha).ne' hk hv hM hsum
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
  refine ⟨k,m,hk,hmp,hd',minor_ne hne,?_⟩
  have hsum' : Moments (masses v s A k) atom (m+m) :=
    kernel_moments hT hR hs hk v hb hb' (by change n*T.card + _ + 1 ≤ n*s;omega)
  have hh' := gram_det (testPoly_monic T k) (testPoly_degree T k) hsum'
  have hlt := decay hn hs' ha (show m ≤ n*s by omega) hL hL' hh hc he' hr
  have hbound := small_det hcard hn hmp hC hH hm1 (by unfold uniform; positivity)
    hlt _ (scaled_bound (A := A) hT hR hs hs' hk v hb hb' he.le)
  rw [minor,rescale_det,← hh']
  rwa [rescale_det] at hbound

end AsymptoticBeta
