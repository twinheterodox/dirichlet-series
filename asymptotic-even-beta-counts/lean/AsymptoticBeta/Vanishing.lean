module

public import AsymptoticBeta.AtomBound

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Finset Polynomial
variable {T : Finset ℚ} {k s : ℕ} {c : ℝ}

def rootsRow (T : Finset ℚ) (k l : ℕ) : ℝ[X] :=
  ∏ t ∈ T, (X ^ 2 - C ((l + (t:ℝ) + k)^2))

def testPoly (T : Finset ℚ) (k i : ℕ) : ℝ[X] :=
  X ^ (i % (2*T.card)) * ∏ l ∈ range (i / (2*T.card)), rootsRow T k l

theorem rootsRow_monic (T : Finset ℚ) (k l : ℕ) : (rootsRow T k l).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ monic_X_pow_sub_C _ (by decide : 2 ≠ 0)

theorem testPoly_monic (T : Finset ℚ) (k i : ℕ) : (testPoly T k i).Monic :=
  (monic_X_pow _).mul (monic_prod_of_monic _ _ fun l _ ↦ rootsRow_monic T k l)

theorem testPoly_degree (T : Finset ℚ) (k i : ℕ) : (testPoly T k i).natDegree = i := by
  have hd (l : ℕ) : (rootsRow T k l).natDegree = T.card * 2 := by
    unfold rootsRow
    rw [natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_pow_sub_C _ (by decide : 2 ≠ 0))]
    simp only [natDegree_X_pow_sub_C,sum_const,smul_eq_mul]
  unfold testPoly
  rw [natDegree_mul (monic_X_pow _).ne_zero (monic_prod_of_monic _ _
    fun l _ ↦ rootsRow_monic T k l).ne_zero, natDegree_X_pow,
    natDegree_prod_of_monic _ _ (fun l _ ↦ rootsRow_monic T k l)]
  simp only [hd, sum_const,card_range,smul_eq_mul]
  rw [mul_comm T.card 2,mul_comm _ (2*T.card), Nat.mod_add_div]

theorem testPoly_start (t : ↥T) {x : ℝ} {l i : ℕ} (hx : |x| = l + (t.val:ℝ) + k)
    (hn : (testPoly T k i).eval x ≠ 0) : i / (2*T.card) ≤ l := by
  by_contra! h
  apply hn
  simp only [testPoly,eval_mul,eval_prod]
  apply mul_eq_zero_of_right
  refine prod_eq_zero (mem_range.mpr h) ?_
  simp only [rootsRow,eval_prod,eval_sub,eval_pow,eval_X,eval_C]
  exact prod_eq_zero t.property (by rw [← hx,sq_abs,sub_self])

theorem testPoly_bound (hT : ∀ t ∈ T, 0 < t ∧ t < 1) (t : ↥T) {x : ℝ} {l : ℕ}
    (hx : |x| = l + (t.val:ℝ) + k) (i : ℕ) :
    |(testPoly T k i).eval x| ≤ |x|^i := by
  by_cases hn : (testPoly T k i).eval x = 0
  · rw [hn,abs_zero]; positivity
  have hs := testPoly_start t hx hn
  simp only [testPoly,rootsRow,eval_mul,eval_pow,eval_X,eval_prod,eval_sub,eval_C,abs_mul,
    abs_pow,Finset.abs_prod]
  calc
    _ ≤ |x| ^ (i % (2*T.card)) *
        ∏ _j ∈ range (i/(2*T.card)), ∏ _a ∈ T, |x|^2 := by
      gcongr with j hj a ha
      have haj : 0 < (a:ℝ) ∧ (a:ℝ) < 1 := by exact_mod_cast hT _ ha
      have ht : 0 < (t.val:ℝ) := by exact_mod_cast (hT _ t.property).1
      have hjl : (j:ℝ)+1 ≤ l := by exact_mod_cast ((mem_range.mp hj).trans_le hs)
      have he : (j+(a:ℝ)+k)^2 ≤ |x|^2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) _
      rw [← sq_abs x, abs_of_nonneg (sub_nonneg.mpr he)]
      exact sub_le_self _ (sq_nonneg _)
    _ = _ := by
      simp only [prod_const,card_range,← pow_mul,← pow_add]
      rw [Nat.mod_add_div]

def gain (h n i : ℕ) : ℝ := ((i:ℝ)+1) / (2*h*n)

theorem testPoly_gain (hT : ∀ t ∈ T, 0 < t ∧ t < 1) (hk : 0 < k) (t : ↥T)
    {x : ℝ} {l i : ℕ} (hx : |x| = l + (t.val:ℝ) + k)
    (hn : (testPoly T k i).eval x ≠ 0) :
    gain T.card (2*k) i ≤ 1 + (l + (t.val:ℝ)) / ↑(2*k:ℕ) := by
  have hcard : 0 < T.card := card_pos.mpr ⟨_,t.property⟩
  have htl : 0 < (t.val:ℝ) := by exact_mod_cast (hT _ t.property).1
  have h0 : (1:ℝ) ≤ ↑(2*k:ℕ) := by exact_mod_cast (show 1 ≤ 2*k by omega)
  have hs : i < (l+1) * (2*T.card) :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_of_le (testPoly_start t hx hn))
  have he : (i:ℝ)+1 ≤ (l+1) * (2*(T.card:ℝ)) := by exact_mod_cast hs
  unfold gain
  rw [div_le_iff₀ (by positivity)]
  apply he.trans
  rw [show (1 + ((l:ℝ)+t.val) / ↑(2*k:ℕ)) * (2*T.card*↑(2*k:ℕ)) =
    (↑(2*k:ℕ)+(l:ℝ)+t.val)*(2*T.card) by field_simp; ring]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end AsymptoticBeta
