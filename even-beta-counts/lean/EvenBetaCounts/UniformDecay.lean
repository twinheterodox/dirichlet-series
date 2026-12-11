module

public import EvenBetaCounts.LogProducts
public import EvenBetaCounts.ClearingDecay

@[expose] public section

namespace EvenBetaCounts

open Filter Real Finset Polynomial
open scoped Topology

/-- The base rational function evaluated over the reals. -/
noncomputable def baseReal (B r S n : ℕ) (t : ℝ) : ℝ :=
  (normalization B r S n : ℝ) * eval₂ (Rat.castHom ℝ) t (numerator B r n) /
    eval₂ (Rat.castHom ℝ) t (denominator S n)

private theorem totient_split {B : ℕ} (hB : 0 < B) :
    totientSum B = 1 + ∑ d ∈ Icc 2 B, d.totient := by
  unfold totientSum
  rw [show Icc 1 B = insert 1 (Icc 2 B) by ext d; simp only [mem_Icc, mem_insert]; omega,
    sum_insert (by simp), Nat.totient_one]

private theorem castHom_apply (a : ℚ) : Rat.castHom ℝ a = (a : ℝ) := rfl

/-- The initial pole factor is retained in the estimate. This makes the
comparison useful even on the unbounded tail. -/
theorem baseReal_log_bound {B r S n : ℕ} (hB : 0 < B) (hn : 0 < n)
    (hdeg : (2*r+4)*totientSum B ≤ S) {t : ℝ} (ht : 0 < t) :
    let L : ℕ := 2*r+4
    let D : ℕ := totientSum B
    let x := t / (n : ℝ)
    let y := t + (r*n : ℕ)
    0 < baseReal B r S n y ∧
      log (baseReal B r S n y) ≤ (n : ℝ)*profile (normalizer B L) D r S x +
        (S : ℝ)*log ((n : ℝ)+1) + ((S : ℝ) - (D : ℝ)*L)*(log n+1) +
        (D : ℝ)*(log (t+(L*n : ℕ))-log t) + log t - (S : ℝ)*log y := by
  let L : ℕ := 2*r+4
  let D : ℕ := totientSum B
  let x := t / (n : ℝ)
  let y := t + (r*n : ℕ)
  let K : ℝ := normalizer B L
  let NN : ℝ := n
  have hN : 0 < NN := Nat.cast_pos.mpr hn
  have hK : 0 < K := Nat.cast_pos.mpr (normalizer_pos B _)
  have hy : 0 < y := by dsimp [y]; positivity
  have hxn : 0 < x := div_pos ht hN
  have hL : (L : ℝ) = 2 * (r : ℝ) + 4 := by simp [L]
  have ht_eq : t = NN*x := by dsimp [x, NN]; field_simp
  have hyv : y = NN*(x+r) := by dsimp only [y]; rw [ht_eq]; push_cast; dsimp [NN]; ring
  have hnd : 0 ≤ (S : ℝ) - (D : ℝ)*L :=
    sub_nonneg.mpr (by exact_mod_cast (show D * L ≤ S from (Nat.mul_comm _ _).le.trans hdeg))
  let Nsum (a : ℝ) := ∑ j ∈ range (L*n), log (t + (j : ℝ) + a)
  let Den := ∑ h ∈ range (n+1), log (y+4*(h : ℝ))
  let z := baseReal B r S n y
  have hnorm : (0 : ℝ) < (normalization B r S n : ℝ) := by
    unfold normalization
    push_cast
    exact div_pos (mul_pos (mul_pos (by positivity) (pow_pos hK _)) (by positivity)) (by positivity)
  have hnum : eval₂ (Rat.castHom ℝ) y (numerator B r n) =
      (∏ j ∈ range (L*n+1), (t+(j : ℝ))) *
      ∏ d ∈ Icc 2 B, ∏ a ∈ nonintegralClasses d, ∏ j ∈ range (L*n),
        (t+(j : ℝ)+(a : ℝ)/d) := by
    change (eval₂RingHom (Rat.castHom ℝ) y) (numerator B r n) = _
    simp only [numerator, map_mul, map_prod, coe_eval₂RingHom, eval₂_add, eval₂_X, eval₂_C,
      castHom_apply, Rat.cast_sub, Rat.cast_add, Rat.cast_natCast, Rat.cast_div]
    have h₁ (j : ℕ) : y + ((j : ℝ) - ((r*n : ℕ) : ℝ)) = t + j := by dsimp only [y]; ring
    have h₂ (d a j : ℕ) : y + ((j : ℝ) + (a : ℝ)/d - ((r*n : ℕ) : ℝ)) = t + j + (a : ℝ)/d := by
      dsimp only [y]; ring
    simp only [h₁, h₂, L]
  have hden : eval₂ (Rat.castHom ℝ) y (denominator S n) =
      ∏ h ∈ range (n+1), (y+4*(h : ℝ))^S := by
    change (eval₂RingHom (Rat.castHom ℝ) y) (denominator S n) = _
    simp only [denominator, map_prod, map_pow, coe_eval₂RingHom, eval₂_add, eval₂_X, eval₂_C,
      castHom_apply, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
  have hzp : 0 < z := by
    dsimp only [z, baseReal]
    rw [hnum,hden]
    exact div_pos (mul_pos hnorm (mul_pos (prod_pos fun _ _ ↦ by positivity)
      (prod_pos fun _ _ ↦ prod_pos fun _ _ ↦ prod_pos fun _ _ ↦ by positivity)))
      (prod_pos fun _ _ ↦ by positivity)
  change 0 < z ∧ _
  refine ⟨hzp, ?_⟩
  have Hlog : log z = log (normalization B r S n : ℝ) + log t + Nsum 1 +
      (∑ d ∈ Icc 2 B, ∑ a ∈ nonintegralClasses d, Nsum ((a : ℝ)/d)) - (S : ℝ)*Den := by
    dsimp only [z, baseReal]
    rw [hnum, hden]
    rw [log_div (by positivity) (by positivity), log_mul hnorm.ne' (by positivity),
      log_mul (by positivity) (by positivity)]
    rw [log_prod (fun _ _ ↦ pow_ne_zero _ (by positivity))]
    rw [log_prod (fun _ _ ↦ by positivity)]
    rw [log_prod (fun _ _ ↦ by positivity)]
    have hlogs (d : ℕ) : log (∏ a ∈ nonintegralClasses d, ∏ j ∈ range (L*n),
        (t+(j : ℝ)+(a : ℝ)/d)) = ∑ a ∈ nonintegralClasses d, Nsum ((a : ℝ)/d) := by
      rw [log_prod (fun _ _ ↦ by positivity)]
      apply sum_congr rfl
      intro a _
      exact log_prod (fun _ _ ↦ by positivity)
    simp only [hlogs, log_pow, ← mul_sum, Den]
    rw [sum_range_succ']
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, Nsum]
    ring
  let J := (t+(L*n : ℕ))*log (t+(L*n : ℕ)) - t*log t - (L*n : ℕ)
  let E := log (t+(L*n : ℕ)) - log t
  have hNs : Nsum 1 ≤ J+E := (log_grid_bounds ht zero_le_one le_rfl (L*n)).2
  have hNb (d : ℕ) (hd : d ∈ Icc 2 B) :
      (∑ a ∈ nonintegralClasses d, Nsum ((a : ℝ)/d)) ≤ (d.totient : ℝ)*(J+E) := by
    have hp : (0 : ℝ) < d := Nat.cast_pos.mpr (by have := (mem_Icc.mp hd).1; omega)
    have hb : ∑ a ∈ nonintegralClasses d, Nsum ((a : ℝ)/d) ≤ ∑ _ ∈ nonintegralClasses d, (J+E) := by
      apply sum_le_sum
      intro a ha
      have had := (mem_Ico.mp (mem_filter.mp ha).1).2
      have hh : (a : ℝ) ≤ d := Nat.cast_le.mpr had.le
      exact (log_grid_bounds ht (by positivity) ((div_le_one₀ hp).mpr hh) (L*n)).2
    simpa only [sum_const, nsmul_eq_mul, nonintegralClasses_card (mem_Icc.mp hd).1] using hb
  have hNt := sum_le_sum hNb
  rw [← sum_mul, ← Nat.cast_sum] at hNt
  have hD : (D : ℝ) = 1 + ((∑ d ∈ Icc 2 B, d.totient : ℕ) : ℝ) := by
    change (totientSum B : ℝ) = _
    rw [totient_split hB, Nat.cast_add, Nat.cast_one]
  have hNB : Nsum 1 + (∑ d ∈ Icc 2 B, ∑ a ∈ nonintegralClasses d, Nsum ((a : ℝ)/d)) ≤ (D : ℝ)*(J+E) := by
    rw [hD]
    linarith only [hNs,hNt]
  have hDen := pole_log_grid_lower hy n
  change log y + ((y+4*NN)*log (y+4*NN)-y*log y-4*NN)/4 ≤ Den at hDen
  have hDen' := mul_le_mul_of_nonneg_left hDen (Nat.cast_nonneg (α := ℝ) S)
  have hfac := Real.sum_log_le (x := (n : ℝ)) (by exact_mod_cast hn)
  rw [Nat.floor_natCast, sum_log_eq_log_factorial] at hfac
  have hfac' := mul_le_mul_of_nonneg_left hfac hnd
  have hnorm_log : log (normalization B r S n : ℝ) =
      (S : ℝ) * NN * log 4 + NN * log K +
      (S : ℝ) * log (NN+1) + ((S : ℝ) - (D : ℝ)*L)*log (n.factorial : ℝ) := by
    unfold normalization
    push_cast
    rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, log_pow,
      Nat.factorial_succ]
    push_cast
    rw [log_mul (by positivity) (by positivity)]
    dsimp only [NN, D, L, K]
    push_cast
    ring
  have hJ : J = NN*((x+(L : ℝ))*log (x+L)-x*log x) + NN*L*(log NN-1) := by
    dsimp only [J]
    rw [show t + ((L*n : ℕ) : ℝ) = NN*(x+(L : ℝ)) by rw [ht_eq]; push_cast; dsimp [NN]; ring,
      ht_eq, log_mul hN.ne' (by positivity), log_mul hN.ne' hxn.ne']
    push_cast
    dsimp only [NN]
    ring
  have hY : ((y+4*NN)*log (y+4*NN)-y*log y-4*NN)/4 =
      NN/4*((x+(r : ℝ)+4)*log (x+r+4)-(x+r)*log (x+r)) + NN*(log NN-1) := by
    rw [show y+4*NN = NN*(x+(r : ℝ)+4) by rw [hyv]; ring, hyv,
      log_mul hN.ne' (by positivity), log_mul hN.ne' (by positivity)]
    ring
  change log z ≤ NN * profile K D r S x + (S : ℝ)*log (NN+1) +
    ((S : ℝ) - (D : ℝ)*L)*(log NN+1) + (D : ℝ)*E + log t - (S : ℝ)*log y
  rw [Hlog, hnorm_log]
  rw [hJ] at hNB
  rw [hY] at hDen'
  unfold profile
  rw [← hL]
  dsimp only [NN] at hDen' hNB hfac' ⊢
  linarith only [hNB, hDen', hfac']

end EvenBetaCounts
