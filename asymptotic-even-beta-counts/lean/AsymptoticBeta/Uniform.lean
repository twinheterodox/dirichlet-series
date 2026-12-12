module

public import AsymptoticBeta.Entries
public import AsymptoticBeta.Factorial
public import AsymptoticBeta.Gain

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Real

def uniform (n s A : ℕ) (L : ℝ) := L * (n:ℝ)^2 * (A:ℝ)^n * exp (20*n*s)

theorem cost_estimate {n h s A i j : ℕ} {b W x g : ℝ} (hn : 0 < n)
    (hs : 0 < s) (hh : h ≤ s) (hi : i ≤ n*s) (hj : j ≤ n*s)
    (hb : 0 < b) (hw : 0 ≤ W)
    (hx : |x| * g ≤ W * (majorant n h s (factor n h s A) b * (n:ℝ)^(i+j) * (n:ℝ)^2)) :
    |(n.lcmUpto:ℝ)^s * x / (E n i * E n j)| * g ≤ uniform n s A (W/b^s) := by
  have h1 := E_pos n i
  have h2 := E_pos n j
  have he := majorant_nonneg n h s (factor n h s A) hb
  rw [abs_div,abs_of_pos (mul_pos h1 h2),abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (n.lcmUpto:ℝ)^s),
    div_mul_eq_mul_div, mul_assoc]
  calc
    _ ≤ (n.lcmUpto:ℝ)^s * (W * (majorant n h s (factor n h s A) b *
      (n:ℝ)^(i+j) * (n:ℝ)^2)) / (E n i * E n j) := by gcongr
    _ = W * (n:ℝ)^2 * majorant n h s (factor n h s A) b * (n.lcmUpto:ℝ)^s *
        ((n:ℝ)^i / E n i) * ((n:ℝ)^j / E n j) := by rw [pow_add]; field_simp
    _ ≤ W * (n:ℝ)^2 * ((A:ℝ)^n * exp ((h:ℝ)*n) / b^s) * exp (8*n*s) *
        exp (i+(n:ℝ)) * exp (j+(n:ℝ)) := by
      gcongr
      · exact majorant_bound n h s A hb
      · exact lcm_bound n s
      · exact E_bound n i
      · exact E_bound n j
    _ = W / b^s * (n:ℝ)^2 * (A:ℝ)^n *
        exp ((h:ℝ)*n + 8*n*s + (i+n) + (j+n)) := by
      simp only [exp_add]
      ring
    _ ≤ _ := by
      unfold uniform
      gcongr
      have h3 : (i:ℝ) ≤ (n:ℝ)*s := by exact_mod_cast hi
      have h4 : (j:ℝ) ≤ (n:ℝ)*s := by exact_mod_cast hj
      have h5 : (h:ℝ)*n ≤ (n:ℝ)*s := by
        rw [mul_comm]; exact_mod_cast Nat.mul_le_mul_left n hh
      have h6 : (n:ℝ) ≤ (n:ℝ)*s := le_mul_of_one_le_right (by positivity) (by exact_mod_cast hs)
      nlinarith

theorem scaled_bound {T : Finset ℚ} {k s A m e : ℕ}
    (hT : ∀ t ∈ T, 0 < t ∧ t < 1) (hR : ∀ t ∈ T, 1-t ∈ T)
    (hs : Even s) (hs' : 0 < s) (hk : 0 < k) (v : ↥T → ℝ)
    {b : ℝ} (hb : 0 < b) (hb' : ∀ t : ↥T, b ≤ (t.val:ℝ))
    (hd : 2*k*T.card + 2*m + e ≤ 2*k*s) (i j : Fin m) :
    |rescale (gram (tailMass k v (kernel T s k (factor (2*k) T.card s A))) atom
      (testPoly T k) m) ((Nat.lcmUpto (2*k):ℝ)^s) (E (2*k)) i j| *
      (gain T.card (2*k) i.val)^e ≤ uniform (2*k) s A (weightSum v/b^s) := by
  have hh : T.card ≤ s := Nat.le_of_mul_le_mul_left (by omega : 2*k*T.card ≤ 2*k*s)
    (by positivity)
  exact cost_estimate (n := 2*k) (i := i.val) (j := j.val) (g := gain T.card (2*k) i.val ^ e) (by positivity) hs' hh (by omega) (by omega) hb
    (weightSum_nonneg v) (gram_bound hT hR hs hk v hb hb' hd i j)

end AsymptoticBeta
