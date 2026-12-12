module

public import AsymptoticBeta.Bound
public import Mathlib.Analysis.PSeries

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Finset
variable {T : Finset ℚ} {k s : ℕ} {c : ℝ}

def baseWeight (v : ↥T → ℝ) (i : Atom T) := |v i.1| * (1 / (i.2:ℝ)^2)

theorem baseWeight_nonneg (v : ↥T → ℝ) (i : Atom T) : 0 ≤ baseWeight v i := by
  unfold baseWeight
  positivity

theorem baseWeight_sum (v : ↥T → ℝ) : Summable (baseWeight v) := by
  apply (summable_prod_of_nonneg (baseWeight_nonneg v)).mpr
  exact ⟨fun t ↦ (Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)).mul_left |v t|,
    (hasSum_fintype _).summable⟩

/-- Put either tail in the form k + t + l with l a nonnegative integer. -/
theorem positive_tail (hT : ∀ t ∈ T, 0 < t ∧ t < 1) (hR : ∀ t ∈ T, 1-t ∈ T)
    (hs : Even s) (hk : 0 < k) (v : ↥T → ℝ) (i : Atom T)
    (hi : tailMass k v (kernel T s k c) i ≠ 0) :
    ∃ t : ↥T, ∃ l : ℕ, |atom i| = l + (t.val:ℝ) + k ∧
      |tailMass k v (kernel T s k c) i| = |v i.1| * |kernel T s k c (l + (t.val:ℝ) + k)| ∧
      i.2 ≠ 0 ∧ |(i.2:ℝ)| ≤ l + (t.val:ℝ) + ↑(2*k:ℕ) := by
  have ht : 0 < (i.1.val:ℝ) ∧ (i.1.val:ℝ) < 1 := by exact_mod_cast hT _ i.1.property
  have htpos := ht.1
  by_cases h : (k:ℤ) ≤ i.2
  · let l := (i.2-k).toNat
    have hm : (i.2:ℝ) = l + (k:ℝ) := by exact_mod_cast (show i.2 = (l:ℤ)+k by unfold l;omega)
    have he : atom i = l + (i.1.val:ℝ) + k := by unfold atom; rw [hm];ring
    refine ⟨i.1,l,?_,?_,by omega,?_⟩
    · rw [he,abs_of_pos (by positivity)]
    · rw [tailMass, ite_eq_left h, abs_mul, he]
    · rw [hm, abs_of_nonneg (by positivity)]
      push_cast
      linarith
  have h' : i.2 < -(k:ℤ) := by
    by_contra hn
    exact hi (by simp [tailMass,h,hn])
  let l := (-i.2-k-1).toNat
  let t : ↥T := ⟨1-i.1.val,hR _ i.1.property⟩
  have hm : -(i.2:ℝ) = l + (k:ℝ) + 1 := by
    exact_mod_cast (show -i.2 = (l:ℤ)+k+1 by unfold l;omega)
  have hf : (t.val:ℝ) = 1 - (i.1.val:ℝ) := by simp [t]
  have he : atom i = -(l + (t.val:ℝ) + k) := by unfold atom;rw [hf];linarith
  have hp : 0 < (t.val:ℝ) := by linarith
  refine ⟨t,l,?_,?_,by omega,?_⟩
  · rw [he,abs_neg,abs_of_pos (by positivity)]
  · rw [tailMass,ite_eq_right h,ite_eq_left h',abs_mul,abs_neg,he,kernel_even hR hs]
  · rw [abs_of_neg (by linarith : (i.2:ℝ) < 0),hm]
    push_cast
    linarith [show (1:ℝ) ≤ k by exact_mod_cast hk]

/-- Apply the kernel bound, keeping a summable factor and an optional
extra power L^e whenever the degree-d test has no early contributions. -/
theorem atom_estimate (hT : ∀ t ∈ T, 0 < t ∧ t < 1) (hR : ∀ t ∈ T, 1-t ∈ T)
    (hs : Even s) (hk : 0 < k) (v : ↥T → ℝ) (i : Atom T)
    {b : ℝ} (hb : 0 < b) (hb' : ∀ t : ↥T, b ≤ (t.val:ℝ))
    {d e : ℕ} (hd : 2*k*T.card + d + (e+2) ≤ 2*k*s) {L : ℝ} (hl : 0 ≤ L)
    {p : ℝ} (hp : |p| ≤ |atom i|^d)
    (ht : ∀ (t : ↥T) (l : ℕ), |atom i| = l + (t.val:ℝ) + k → p ≠ 0 →
      L ≤ 1 + (l + (t.val:ℝ)) / ↑(2*k:ℕ)) :
    |tailMass k v (kernel T s k c) i * p| * L^e ≤
      baseWeight v i * (majorant (2*k) T.card s c b * (↑(2*k:ℕ):ℝ)^d * (↑(2*k:ℕ):ℝ)^2) := by
  have h0 := baseWeight_nonneg v i
  have h1 := majorant_nonneg (2*k) T.card s c hb
  by_cases hn : tailMass k v (kernel T s k c) i * p = 0
  · rw [hn,abs_zero,zero_mul]
    positivity
  obtain ⟨hm,hp'⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨t,l,ha,hb'',hi,hy⟩ := positive_tail hT hR hs hk v i hm
  let n := 2*k
  let y := (l:ℝ) + (t.val:ℝ)
  let u := 1 + y/n
  have hby : b ≤ y := (hb' t).trans (le_add_of_nonneg_left (by positivity))
  have hpos := hb.trans_le hby
  have hnu : (0:ℝ) < n := by unfold n; positivity
  have hu : 0 < u := by unfold u; positivity
  have hle : |(i.2:ℝ)| ≤ (n:ℝ)*u := by
    rw [show (n:ℝ)*u = y + n by unfold u;field_simp;ring]
    exact hy
  have hle' : |p| ≤ (y+n)^d := hp.trans (pow_le_pow_left₀ (abs_nonneg _) (by
    rw [ha]; unfold y n; push_cast;linarith) _)
  have hsq : 0 < (i.2:ℝ)^2 := sq_pos_of_ne_zero (by exact_mod_cast hi)
  rw [abs_mul,hb'',baseWeight,← mul_div_assoc,mul_one,div_mul_eq_mul_div,le_div_iff₀ hsq]
  calc
    _ ≤ |v i.1| * |kernel T s k c (y+k)| * (y+n)^d * u^e * ((n:ℝ)*u)^2 := by
      rw [← sq_abs (i.2:ℝ)]
      have := ht t l ha hp'
      gcongr
    _ = |v i.1| * (|kernel T s k c (y+k)| * (y+n)^d * u^(e+2) * (n:ℝ)^2) := by
      rw [mul_pow,pow_add];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (kernel_estimate hT hk hb hby hd) (sq_nonneg _)) (abs_nonneg _)

theorem kernel_moments (hT : ∀ t ∈ T, 0 < t ∧ t < 1) (hR : ∀ t ∈ T, 1-t ∈ T)
    (hs : Even s) (hk : 0 < k) (v : ↥T → ℝ)
    {b : ℝ} (hb : 0 < b) (hb' : ∀ t : ↥T, b ≤ (t.val:ℝ))
    {D : ℕ} (hd : 2*k*T.card + D + 1 ≤ 2*k*s) :
    Moments (tailMass k v (kernel T s k c)) atom D := by
  intro d h
  apply Summable.of_norm_bounded ((baseWeight_sum v).mul_right
    (majorant (2*k) T.card s c b * (↑(2*k:ℕ):ℝ)^d * (↑(2*k:ℕ):ℝ)^2))
  intro i
  have hh := atom_estimate (c := c) (d := d) (e := 0) (p := atom i ^ d) hT hR hs hk v i
    hb hb' (by omega) (le_refl 0) (by rw [abs_pow]) (by
      intro t l _ _
      have := hb.trans_le (hb' t)
      positivity)
  simpa only [Real.norm_eq_abs,pow_zero,mul_one] using hh

end AsymptoticBeta
