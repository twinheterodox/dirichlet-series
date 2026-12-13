module

/- Adapted from beta-4-22-irrationality, Beta22/Ident/Series.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Ident.Test

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Beta38.Ident

open Polynomial Filter
open scoped Topology

def poleTerm (a : ℝ) (k h : ℕ) (y : ℝ) : ℝ :=
  (-1 : ℝ) ^ h * (Nat.choose (k + h) h : ℝ) / (y - a) ^ (k + h + 1)

theorem poleTerm_deriv_algebra (d A B N hh s : ℝ) (e : ℕ) (hd : d ≠ 0) (hNA : N * A = B * hh) :
    hh * (-s * B / d ^ (e + 2)) = s * A * (-(N * d ^ e) / (d ^ (e + 1)) ^ 2) := by
  calc hh * (-s * B / d ^ (e + 2)) = -(s * (B * hh)) / d ^ (e + 2) := by ring
    _ = -(s * (N * A)) / d ^ (e + 2) := by rw [hNA]
    _ = s * A * (-(N * d ^ e) / (d ^ (e + 1)) ^ 2) := by
      field_simp
      ring

theorem poleTerm_hasDerivAt (a x : ℝ) (hx : x ≠ a) (k h : ℕ) :
    HasDerivAt (poleTerm a k h) ((h + 1 : ℕ) * poleTerm a k (h + 1) x) x := by
  have hd : x - a ≠ 0 := sub_ne_zero.mpr hx
  have H : HasDerivAt (fun y => (y - a) ^ (k + h + 1)) (((k + h + 1 : ℕ) : ℝ) * (x - a) ^ (k + h)) x := by
    have := ((hasDerivAt_id x).sub_const a).pow (k + h + 1)
    convert this using 1
    · funext y; simp
    · simp
  have H2 := (H.inv (pow_ne_zero _ hd)).const_mul ((-1 : ℝ) ^ h * (Nat.choose (k + h) h : ℝ))
  have hchoose : ((k + h + 1 : ℕ) : ℝ) * (Nat.choose (k + h) h : ℝ) =
      (Nat.choose (k + h + 1) (h + 1) : ℝ) * ((h + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (k + h) h
  convert H2 using 1
  · funext y
    simp [poleTerm, div_eq_mul_inv]
  · simp only [poleTerm]
    rw [show k + (h + 1) = k + h + 1 by ring, show k + h + 1 + 1 = (k + h) + 2 by ring, pow_succ]
    have := poleTerm_deriv_algebra (x - a) (Nat.choose (k + h) h : ℝ) (Nat.choose (k + h + 1) (h + 1) : ℝ)
      ((k + h + 1 : ℕ) : ℝ) ((h + 1 : ℕ) : ℝ) ((-1 : ℝ) ^ h) (k + h) hd hchoose
    rw [← this]
    ring

def pfv (n : ℕ) (P : ℝ[X]) (h : ℕ) (y : ℝ) : ℝ :=
  ∑ c ∈ window n, ∑ l ∈ Finset.Icc 1 34, kappa n P c l * poleTerm (halfPt c) (l - 1) h y

theorem halfPt_lt (n : ℕ) (c : ℤ) (hc : c ∈ window n) : halfPt (K := ℝ) c < (bN n : ℝ) := by
  simp only [window, Finset.mem_Ico] at hc
  have h1 : c ≤ (bN n : ℤ) - 1 := by omega
  have h2 : (c : ℝ) ≤ (bN n : ℝ) - 1 := by exact_mod_cast h1
  simp only [halfPt]
  linarith

theorem pfv_hasDerivAt (n : ℕ) (P : ℝ[X]) (h : ℕ) (y : ℝ) (hy : (bN n : ℝ) < y) :
    HasDerivAt (pfv n P h) ((h + 1 : ℕ) * pfv n P (h + 1) y) y := by
  have hterm (c : ℤ) (hc : c ∈ window n) (l : ℕ) :
      HasDerivAt (fun z => kappa n P c l * poleTerm (halfPt c) (l - 1) h z)
        (kappa n P c l * ((h + 1 : ℕ) * poleTerm (halfPt c) (l - 1) (h + 1) y)) y :=
    (poleTerm_hasDerivAt _ y (by have := halfPt_lt n c hc; intro h; linarith) _ h).const_mul _
  have H := HasDerivAt.sum (u := window n) (fun c hc =>
    HasDerivAt.sum (u := Finset.Icc 1 34) (fun l _ => hterm c hc l))
  convert H using 1
  · funext z
    simp [pfv]
  · simp only [pfv, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro l _
    ring

theorem pfv_iteratedDeriv (n : ℕ) (P : ℝ[X]) (h : ℕ) :
    ∀ y : ℝ, (bN n : ℝ) < y → iteratedDeriv h (pfv n P 0) y = (h.factorial : ℝ) * pfv n P h y := by
  induction h with
  | zero => intro y _; simp
  | succ h ih =>
    intro y hy
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv h (pfv n P 0) =ᶠ[𝓝 y] fun z => (h.factorial : ℝ) * pfv n P h z := by
      filter_upwards [Ioi_mem_nhds hy] with z hz using ih z hz
    rw [heq.deriv_eq, ((pfv_hasDerivAt n P h y hy).const_mul _).deriv]
    push_cast [Nat.factorial_succ]
    ring

theorem denPoly_eval_ne_zero (n : ℕ) (y : ℝ) (hy : (bN n : ℝ) < y) :
    (denPoly (K := ℝ) n).eval y ≠ 0 := by
  rw [denPoly, Polynomial.eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rw [Dhpoly, Polynomial.eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  have hja : j + 1 ≤ bN n := by
    have := aN_le_bN n i
    have := Finset.mem_range.mp hj
    omega
  have hjr : (j : ℝ) + 1 ≤ (bN n : ℝ) := by exact_mod_cast hja
  have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hlt : ((j : ℝ) + 1 / 2) ^ 2 < y ^ 2 := by nlinarith
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  exact (sub_pos.mpr hlt).ne'

theorem testFn_eq_pfv (n : ℕ) (hn : 1 ≤ n) (P : ℝ[X]) (hP : P.natDegree ≤ 2 * Nn n) (y : ℝ)
    (hy : (bN n : ℝ) < y) : testFn n P y = pfv n P 0 y := by
  have hq := denPoly_eval_ne_zero n y hy
  have h1 : coeffAt y 0 (testRat n P) = testFn n P y := by
    rw [testRat_fraction, coeffAt_regular_zero _ _ _ hq]
    simp only [testFn, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
      Polynomial.eval_pow, Polynomial.eval_X]
    ring
  rw [← h1, congrArg (coeffAt y 0) (testRat_partialFractions n hn P hP)]
  simp only [map_sum, map_smul, smul_eq_mul, pfv]
  apply Finset.sum_congr rfl
  intro c hc
  apply Finset.sum_congr rfl
  intro l hl
  have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
  rw [coeffAt_pole_regular_zero _ _ _ (by have := halfPt_lt n c hc; intro h; linarith), poleTerm,
    show l - 1 + 0 + 1 = l by omega]
  simp

theorem testFn_iteratedDeriv_four : IteratedDerivProp := by
  intro n hn P hP m hm
  have hy : (bN n : ℝ) < m := by exact_mod_cast hm
  have heq : testFn n P =ᶠ[𝓝 (m : ℝ)] pfv n P 0 := by
    filter_upwards [Ioi_mem_nhds hy] with z hz using testFn_eq_pfv n hn P hP z hz
  rw [Filter.EventuallyEq.iteratedDeriv_eq 4 heq, pfv_iteratedDeriv n P 4 _ hy]
  simp only [pfv, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro l hl
  have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
  rw [poleTerm, show l - 1 + 4 = l + 3 by omega]
  norm_num
  ring

theorem hasSum_beta_tail : BetaTailProp := by
  intro b c hc s hs
  set N := ((b : ℤ) - c).toNat with hN
  have hNz : (N : ℤ) = b - c := Int.toNat_of_nonneg (by omega)
  have hNr : (N : ℝ) = (b : ℝ) - (c : ℝ) := by
    have := congrArg (Int.cast : ℤ → ℝ) hNz
    push_cast at this
    exact this
  have hbase : HasSum (fun r => BetaIrr.betaTerm s (r + N))
      (BetaIrr.dirichletBeta s - partialBeta N s) := by
    have hpb : partialBeta N s = ∑ i ∈ Finset.range N, BetaIrr.betaTerm s i := rfl
    rw [hpb]
    exact (hasSum_nat_add_iff' N).mpr (BetaIrr.summable_betaTerm hs).hasSum
  have hfun : (fun r : ℕ => (-1 : ℝ) ^ (r + b + 1) / (((r + b + 1 : ℕ) : ℝ) - halfPt c) ^ s) =
      fun r => ((-1 : ℝ) ^ (c.natAbs + 1) * 2 ^ s) * BetaIrr.betaTerm s (r + N) := by
    funext r
    have hdist : ((r + b + 1 : ℕ) : ℝ) - halfPt c = (2 * ((r + N : ℕ) : ℝ) + 1) / 2 := by
      simp only [halfPt]
      push_cast
      rw [hNr]
      ring
    have hsign : (-1 : ℝ) ^ (r + b + 1) = (-1 : ℝ) ^ (c.natAbs + 1) * (-1 : ℝ) ^ (r + N) := by
      rw [← pow_add, neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := c.natAbs + 1 + (r + N))]
      congr 1
      rcases Int.natAbs_eq c with h | h <;> omega
    rw [hdist, hsign, BetaIrr.betaTerm, div_pow, div_div_eq_mul_div]
    ring
  rw [hfun]
  exact hbase.mul_left _

theorem F_raw : FRawProp := by
  intro n hn P hP
  have hterm : ∀ r : ℕ, (-1 : ℝ) ^ (r + bN n + 1) *
      (iteratedDeriv 4 (testFn n P) ((r + bN n + 1 : ℕ) : ℝ) / 24) =
      ∑ c ∈ window n, ∑ l ∈ Finset.Icc 1 34, kappa n P c l * ((l + 3).choose 4 : ℝ) *
        ((-1 : ℝ) ^ (r + bN n + 1) / (((r + bN n + 1 : ℕ) : ℝ) - halfPt c) ^ (l + 4)) := by
    intro r
    rw [testFn_iteratedDeriv_four n hn P hP _ (by omega), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  have H : HasSum (fun r : ℕ => ∑ c ∈ window n, ∑ l ∈ Finset.Icc 1 34,
      kappa n P c l * ((l + 3).choose 4 : ℝ) *
        ((-1 : ℝ) ^ (r + bN n + 1) / (((r + bN n + 1 : ℕ) : ℝ) - halfPt c) ^ (l + 4)))
      (∑ c ∈ window n, ∑ l ∈ Finset.Icc 1 34, kappa n P c l * ((l + 3).choose 4 : ℝ) *
        ((-1 : ℝ) ^ (c.natAbs + 1) * 2 ^ (l + 4) *
          (BetaIrr.dirichletBeta (l + 4) - partialBeta ((bN n : ℤ) - c).toNat (l + 4)))) := by
    apply hasSum_sum
    intro c hc
    apply hasSum_sum
    intro l _
    exact (hasSum_beta_tail (bN n) c (Finset.mem_Ico.mp hc).2 (l + 4) (by omega)).mul_left _
  unfold F
  rw [tsum_congr hterm, H.tsum_eq]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro l _
  ring

end Beta38.Ident
