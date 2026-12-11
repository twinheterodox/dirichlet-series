module

public import EvenBetaCounts.RowExpansion

@[expose] public section

namespace EvenBetaCounts

open Polynomial Finset

/-- Index the coefficient by the pole order, extending by zero outside the range. -/
def poleCoeff {S n : ℕ} (c : Pole n → Fin S → ℚ) (i : ℕ) (h : Pole n) : ℚ :=
  if hi : 0 < i ∧ i ≤ S then c h ⟨S-i, by omega⟩ else 0

noncomputable def rowConstant {S n : ℕ} (b : ℕ) (c : Pole n → Fin S → ℚ) : ℚ :=
  packetConstant univ univ (fun h ↦ h.val*b) (fun j ↦ S-j.val)
    (fun h j ↦ (b : ℚ) ^ (S-j.val) * c h j)

theorem poleCoeff_at_order {S n : ℕ} (c : Pole n → Fin S → ℚ) (j : Fin S) (h : Pole n) :
    poleCoeff c (S-j.val) h = c h j := by
  have hj := j.isLt
  rw [poleCoeff, dite_eq_left (show 0 < S-j.val ∧ S-j.val ≤ S by omega)]
  congr 1
  apply Fin.ext
  dsimp
  omega

private theorem eval_packet {B r S n b : ℕ} (hb : 0 < b) {W : Polynomial ℚ}
    {c : Pole n → Fin S → ℚ} (hc : IsPoleExpansion B r S n W c) (k d : ℕ) (hd : 0 < d) :
    W.eval₂ (Rat.castHom ℝ) ((4*(k:ℝ)+d)/b) * baseReal B r S n ((4*(k:ℝ)+d)/b) =
      ∑ h : Pole n, ∑ j : Fin S, ((b:ℝ)^(S-j.val) * (c h j:ℝ)) /
        (4*((k+h.val*b : ℕ):ℝ)+d)^(S-j.val) := by
  let t : ℝ := (4*(k:ℝ)+d)/b
  have hbp : (0:ℝ) < b := Nat.cast_pos.mpr hb
  have hdp : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have ht : 0 < t := by dsimp [t]; positivity
  have hh (h : Pole n) : t - (polePoint h : ℝ) = (4*((k+h.val*b : ℕ):ℝ)+d)/b := by
    simp only [polePoint, Rat.cast_mul, Rat.cast_neg, Rat.cast_ofNat, Rat.cast_natCast]
    dsimp only [t]
    push_cast
    field_simp
    ring
  have H := poleExpansion_eval hc t (fun h ↦ by rw [hh]; positivity)
  change W.eval₂ (Rat.castHom ℝ) t * baseReal B r S n t = _
  rw [show W.eval₂ (Rat.castHom ℝ) t * baseReal B r S n t =
      (normalization B r S n : ℝ) * W.eval₂ (Rat.castHom ℝ) t *
        (numerator B r n).eval₂ (Rat.castHom ℝ) t / (denominator S n).eval₂ (Rat.castHom ℝ) t by
    unfold baseReal; ring, H]
  apply sum_congr rfl
  intro h _
  apply sum_congr rfl
  intro j _
  rw [hh, div_pow, div_div_eq_mul_div, mul_comm]

/-- The beta coefficient of order `2i` is shared across the grids, apart
from the factor `b^(2i)`. The top order has been canceled and the odd
orders vanish after summing over poles. -/
theorem gridForm_eq_row {B r s n b : ℕ} (hB : 0 < B) (hn : Odd n) (hb : 0 < b)
    {W : ℕ → Polynomial ℚ} (hw : ∀ t : ℚ, (W n).eval (-4*(n:ℚ)-t) = -(W n).eval t)
    {c : Pole n → Fin (s+1) → ℚ} (hc : IsPoleExpansion B r (s+1) n (W n) c) :
    gridForm B r (s+1) b (fun m y ↦ (W m).eval₂ (Rat.castHom ℝ) y) n =
      (rowConstant b c : ℝ) + ∑ i ∈ betaIndices s,
        (b:ℝ)^(2*i) * ((∑ h : Pole n, poleCoeff c (2*i) h : ℚ) : ℝ) * beta (2*i) := by
  let a (j : Fin (s+1)) := s+1-j.val
  let F (h : Pole n) (j : Fin (s+1)) : ℚ := (b:ℚ)^(a j) * c h j
  have hF (j : Fin (s+1)) (ho : Odd (a j)) : ∑ h, F h j = 0 := by
    dsimp only [F]
    rw [← mul_sum, poleExpansion_sum_odd_zero hn hw hc j ho, mul_zero]
  have ht (k : ℕ) :
      (W n).eval₂ (Rat.castHom ℝ) ((4*(k:ℝ)+1)/b) * baseReal B r (s+1) n ((4*(k:ℝ)+1)/b) -
        (W n).eval₂ (Rat.castHom ℝ) ((4*(k:ℝ)+3)/b) * baseReal B r (s+1) n ((4*(k:ℝ)+3)/b) =
      ∑ h : Pole n, ∑ j : Fin (s+1), (F h j : ℝ) * betaPacket (a j) (k+h.val*b) := by
    have h₁ := eval_packet hb hc k 1 (by decide)
    have h₃ := eval_packet hb hc k 3 (by decide)
    push_cast at h₁ h₃
    rw [h₁, h₃, ← sum_sub_distrib]
    apply sum_congr rfl
    intro h _
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    simp only [F, a, betaPacket, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast,
      Nat.cast_add, Nat.cast_mul]
    ring
  unfold gridForm
  simp_rw [ht]
  rw [packet_expansion univ univ (fun h : Pole n ↦ h.val*b) a F (fun j _ h ↦ hF j (by
    have hj := j.isLt
    have he : a j = 1 := by dsimp only [a] at h ⊢; omega
    rw [he]; decide))]
  change (rowConstant b c : ℝ) + _ = _
  congr 1
  let J := (univ : Finset (Fin (s+1))).filter (fun j ↦ Even (a j) ∧ a j ≤ s)
  have hf : (∑ j ∈ J, ((∑ h, F h j : ℚ) : ℝ) * beta (a j)) =
      ∑ j : Fin (s+1), ((∑ h, F h j : ℚ) : ℝ) * beta (a j) := by
    apply sum_subset (filter_subset _ _)
    intro j _ hj
    by_cases he : Even (a j)
    · have hj₀ : j.val = 0 := by
        have hd : ¬a j ≤ s := fun h ↦ hj (mem_filter.mpr ⟨mem_univ _,he,h⟩)
        dsimp only [a] at hd
        omega
      have H : ∑ h, F h j = 0 := sum_eq_zero fun h _ ↦ by
        dsimp only [F]
        rw [poleExpansion_top_zero hB hc h j hj₀, mul_zero]
      rw [H, Rat.cast_zero, zero_mul]
    · rw [hF j (Nat.not_even_iff_odd.mp he), Rat.cast_zero, zero_mul]
  rw [← hf]
  have hJ (j : Fin (s+1)) : j ∈ J ↔ Even (a j) ∧ a j ≤ s := by simp [J]
  have hp (j : Fin (s+1)) : 0 < a j := Nat.sub_pos_of_lt j.isLt
  have hi (i : ℕ) (hi : i ∈ betaIndices s) : s+1-2*i < s+1 := by
    have hh := mem_Icc.mp hi
    omega
  refine sum_bij' (fun j _ ↦ a j / 2) (fun i hi' ↦ (⟨s+1-2*i, hi i hi'⟩ : Fin (s+1))) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    have ⟨he, hs⟩ := (hJ j).mp hj
    have hev := Nat.even_iff.mp he
    exact mem_Icc.mpr ⟨by have := hp j; omega, by omega⟩
  · intro i hi'
    have hh := mem_Icc.mp hi'
    apply (hJ _).mpr
    have h : a (⟨s+1-2*i, hi i hi'⟩ : Fin (s+1)) = 2*i := by dsimp [a]; omega
    rw [h]
    exact ⟨even_two_mul _, by omega⟩
  · intro j hj
    have he := Nat.even_iff.mp ((hJ j).mp hj).1
    apply Fin.ext
    have hj' := j.isLt
    dsimp only [a] at he ⊢
    omega
  · intro i hi'
    have hh := mem_Icc.mp hi'
    dsimp [a]
    omega
  · intro j hj
    have he := Nat.even_iff.mp ((hJ j).mp hj).1
    have horder : 2*(a j/2) = a j := by omega
    rw [horder]
    simp only [F, ← mul_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, a,
      poleCoeff_at_order]

end EvenBetaCounts
