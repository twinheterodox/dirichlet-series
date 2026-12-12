module

public import PoweredBeta.SeedOrder

@[expose] public section
noncomputable section
namespace PoweredBeta.Seed
open PowerSeries Finset BetaCommon

variable {q : ℕ}

def part (hq : 0 < q) (i : Pole 480) : ℚ :=
  ∑ j, (-1:ℚ)^i.val * derived (2*q+1) (trimmed hq) i j * signedSum i.val (order (2*q+1) j)

theorem seed_eq (hq : 0 < q) : seed hq = -∑ i, part hq i := by
  simp only [seed,rowConstant,Nat.cast_one,one_pow,mul_one,part,signedSum]

theorem ordinary_bound (hq : 0 < q) (i : Pole 480) (hn : ¬peak i.val)
    (j : Fin (35*q)) :
    localNorm P ((P:ℚ)^(9*q+(if i.val ≤ 134 then 1 else 0)+j.val) * trimmed hq i j) < 1 := by
  obtain ⟨F,hF,he⟩ := local_series (c := trimmed hq)
    (expansion_exists (d := 1) hq (Nat.zero_le 1)).choose_spec i
  obtain ⟨k,hk,hp,hD⟩ := seed_den i (35*q)
  have hx := congrArg (rescale (P:ℚ)) he
  rw [map_mul] at hx
  change rescale _ F * localMap P i.val _ = localMap P i.val _ at hx
  have hh := (seed_num i).pow q
  rw [← map_pow, ← hx] at hh
  have ht : k < ((5+bonus i.val)*3+∑ r ∈ widths, hits i.val r)*q +
      (9*q+(if i.val ≤ 134 then 1 else 0)) := by
    by_cases hz : k = 0
    · omega
    obtain ⟨hl,heq⟩ := hits_bound i (hp hz)
    by_cases hi : i.val ≤ 134
    · rw [ite_eq_left hi]
      have hh := Nat.mul_le_mul_right q
        (show 26 ≤ (5+bonus i.val)*3+∑ r ∈ widths, hits i.val r by omega)
      omega
    · have hne := mt heq (not_or.mpr ⟨hi,hn⟩)
      have hh := Nat.mul_le_mul_right q
        (show 27 ≤ (5+bonus i.val)*3+∑ r ∈ widths, hits i.val r by omega)
      omega
  have hv := cancel_den hD hh ht j.val
  rw [coeff_rescale, hF, ← mul_assoc, ← pow_add] at hv
  exact hv

theorem ordinary_harmonic (i : Pole 480) (s : ℕ) :
    localNorm P ((P:ℚ)^(s-(if i.val ≤ 134 then 1 else 0)) * signedSum i.val s) ≤ 1 := by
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

theorem ordinary (hq : 0 < q) (i : Pole 480) (hn : ¬ peak i.val) :
    localNorm P ((P:ℚ)^(46*q) * part hq i) < 1 := by
  rw [part, mul_sum]
  apply localNorm_sum_lt_one
  intro j _
  let b := if i.val ≤ 134 then 1 else 0
  let s := order (2*q+1) j
  have he : 46*q = (9*q+b+j.val) + (s-b) := by
    unfold s order b; split <;> omega
  have h := localNorm_mul_lt (localNorm_mul_lt (localNorm_mul_lt (ordinary_bound hq i hn j)
    (ordinary_harmonic i s)) (localNorm_nat (p := P) ((s-1).choose (2*q+1-1))))
    (show localNorm P ((-1:ℚ)^i.val) ≤ 1 by simp [localNorm])
  rw [he, pow_add, derived]
  convert h using 2
  unfold b s; ring

end PoweredBeta.Seed
