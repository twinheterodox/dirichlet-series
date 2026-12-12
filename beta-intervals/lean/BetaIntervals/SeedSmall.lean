module

public import BetaIntervals.SeedOrder
public import FifteenBeta.Criterion

@[expose] public section
noncomputable section
namespace FifteenBeta.IntervalSeed
open PoweredBeta hiding widths numerator filler trimmed poles seed expansion_exists
open PowerSeries Finset BetaCommon

variable {q : ℕ}

def part (hq : 0 < q) (i : Pole 96) : ℚ :=
  ∑ j, (-1:ℚ)^i.val * derived (2*q+1) (trimmed hq) i j * signedSum i.val (PoweredBeta.order (2*q+1) j)

theorem seed_eq (hq : 0 < q) : seed hq = -∑ i, part hq i := by
  simp only [seed,rowConstant,Nat.cast_one,one_pow,mul_one,part,signedSum]

theorem ordinary_bound (hq : 0 < q) (i : Pole 96) (hn : ¬peak i.val)
    (j : Fin (31*q)) :
    localNorm P ((P:ℚ)^(if i.val ≤ 33 then 1 else 0) *
      (((P:ℚ)^(9*q))⁻¹ * (P:ℚ)^j.val * trimmed hq i j)) < 1 := by
  obtain ⟨F,hF,he⟩ := local_series (c := trimmed hq)
    (expansion_exists (d := 1) hq (Nat.zero_le 1)).choose_spec i
  obtain ⟨k,hk,hp,hD⟩ := seed_den i (31*q)
  have hx := congrArg (rescale (P:ℚ)) he
  rw [map_mul] at hx
  change rescale _ F * localMap P i.val _ = localMap P i.val _ at hx
  have hh := (seed_num i).pow q
  rw [← map_pow, ← hx] at hh
  have ht : k + 9*q < ((3+bonus i.val)*3+∑ r ∈ widths, hits i.val r)*q +
      (if i.val ≤ 33 then 1 else 0) := by
    by_cases hz : k = 0
    · have hu : 10 ≤ (3+bonus i.val)*3+∑ r ∈ widths, hits i.val r := by
        by_cases hcase : i.val ≤ 29 ∨ 67 ≤ i.val
        · have := (hits_bound i hcase).1
          omega
        · have he : bonus i.val = 1 := by unfold bonus P; split <;> omega
          omega
      have hle := Nat.mul_le_mul_right q hu
      omega
    obtain ⟨hl,heq⟩ := hits_bound i (hp hz)
    by_cases hi : i.val ≤ 33
    · rw [ite_eq_left hi]
      have hh := Nat.mul_le_mul_right q
        (show 40 ≤ (3+bonus i.val)*3+∑ r ∈ widths, hits i.val r by omega)
      omega
    · have hne := mt heq (not_or.mpr ⟨hi,hn⟩)
      have hh := Nat.mul_le_mul_right q
        (show 41 ≤ (3+bonus i.val)*3+∑ r ∈ widths, hits i.val r by omega)
      omega
  have hd : Regular P (9*q) (C ((P:ℚ)^(9*q))) := ⟨1,Integral.one,by simp,by simp⟩
  have hn : (P:ℚ)^(9*q) ≠ 0 := by unfold P; positivity
  have hv := cancel_den (A := C (((P:ℚ)^(9*q))⁻¹) * rescale (P:ℚ) F) (hD.mul hd)
    (by rw [mul_comm _ (C _), mul_mul_mul_comm,
      ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]; exact hh) ht j.val
  rw [coeff_C_mul, coeff_rescale, hF, ← mul_assoc _ _ (trimmed hq i j)] at hv
  exact hv

theorem ordinary_harmonic (i : Pole 96) (s : ℕ) :
    localNorm P ((P:ℚ)^(s-(if i.val ≤ 33 then 1 else 0)) * signedSum i.val s) ≤ 1 := by
  split
  · next hi =>
    have hh : localNorm P (signedSum i.val s) ≤ 1 := by
      apply localNorm_sum_le_one
      intro a ha
      have hu : localNorm P (2*(a:ℚ)+1) = 1 := by
        rw [mem_range] at ha
        exact_mod_cast localNorm_small (p := P) (n := 2*a+1) (by omega) (by unfold P; omega)
      rw [localNorm_div, localNorm_pow, show localNorm P (-1) = 1 by simp [localNorm],
        one_pow, localNorm_pow, hu, one_pow, div_one]
    rw [localNorm_mul, localNorm_pow]
    exact (mul_le_of_le_one_left (localNorm_nonneg _)
      (pow_le_one₀ (localNorm_nonneg _) localNorm_self.le)).trans hh
  · rw [Nat.sub_zero]
    exact harmonic_bound (N := 2) (by decide) (by unfold P; omega)

theorem ordinary (hq : 0 < q) (i : Pole 96) (hn : ¬ peak i.val) :
    localNorm P ((P:ℚ)^(24*q) * part hq i) < 1 := by
  rw [part, mul_sum]
  apply localNorm_sum_lt_one
  intro j _
  let b := if i.val ≤ 33 then 1 else 0
  let s := PoweredBeta.order (2*q+1) j
  have he : 24*q + 9*q = b + j.val + (s-b) := by
    unfold s PoweredBeta.order b; split <;> omega
  have h := localNorm_mul_lt (localNorm_mul_lt (localNorm_mul_lt (ordinary_bound hq i hn j)
    (ordinary_harmonic i s)) (localNorm_nat (p := P) ((s-1).choose (2*q+1-1))))
    (show localNorm P ((-1:ℚ)^i.val) ≤ 1 by simp [localNorm])
  have hu : (P:ℚ)^(24*q) =
      (P:ℚ)^b * ((P:ℚ)^(9*q))⁻¹ * (P:ℚ)^j.val * (P:ℚ)^(s-b) := by
    rw [show (P:ℚ)^b * ((P:ℚ)^(9*q))⁻¹ * (P:ℚ)^j.val * (P:ℚ)^(s-b) =
      (P:ℚ)^b * (P:ℚ)^j.val * (P:ℚ)^(s-b) * ((P:ℚ)^(9*q))⁻¹ by ring,
      ← pow_add, ← pow_add, ← he, pow_add, mul_assoc, mul_inv_cancel₀
        (by unfold P; positivity : (P:ℚ)^(9*q) ≠ 0), mul_one]
  rw [hu, derived]
  convert h using 2
  unfold b s; ring

end FifteenBeta.IntervalSeed
