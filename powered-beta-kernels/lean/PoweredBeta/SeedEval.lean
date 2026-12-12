module

public import PoweredBeta.SeedVerify
public import PoweredBeta.SeedSmall

@[expose] public section
namespace PoweredBeta.Seed
open Finset BetaCommon

def fastBin (n k : ℕ) : ℕ := n.factorial / (k.factorial * (n-k).factorial)

def score (q : ℕ) (l : List ℤ) : ℤ :=
  ((List.range (35*q)).map fun j ↦ (fastBin (37*q-j-1) (2*q) : ℤ) * atI l j).sum

def signed (q i : ℕ) (l : List ℤ) : ℤ := ((-1:ℤ)^i * score q l) % 269

theorem score_eq (q : ℕ) (l : List ℤ) :
    score q l = ∑ j : Fin (35*q),
      (((order (2*q+1) j - 1).choose (2*q+1-1) : ℕ) : ℤ) * atI l j.val := by
  rw [score, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
    ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [show order (2*q+1) j = 37*q-j.val by unfold order; omega, Nat.add_sub_cancel,
    Nat.choose_eq_factorial_div_factorial (by omega : 2*q ≤ 37*q-j.val-1)]
  rfl

theorem at_peak (i : Pole 480) (hi : peak i.val) {e : ℕ} (he : 0 < e) :
    Near ((P:ℚ)^e * signedSum i.val e) 1 := by
  unfold peak at hi
  have hh : 134 ∈ range i.val := mem_range.mpr (by omega)
  have ha : (P:ℚ)^e * ((-1:ℚ)^134 / (2*((134:ℕ):ℚ)+1)^e) = 1 := by
    rw [(show Even 134 by decide).neg_one_pow,show 2*((134:ℕ):ℚ)+1 = (P:ℚ) by unfold P; norm_num]
    field_simp
  have ht := sum_erase_eq_sub (f := fun k : ℕ ↦
    (P:ℚ)^e * ((-1:ℚ)^k / (2*(k:ℚ)+1)^e)) hh
  rw [ha] at ht
  rw [Near,signedSum,mul_sum,← ht]
  apply localNorm_sum_lt_one
  intro k hk
  obtain ⟨hne,hk⟩ := mem_erase.mp hk
  have hu : localNorm P (2*(k:ℚ)+1) = 1 := by
    have hn : ¬P ∣ 2*k+1 := by unfold P; rw [mem_range] at hk; omega
    exact_mod_cast localNorm_nat_unit hn
  apply localNorm_mul_lt
  · rw [localNorm_pow]; exact pow_lt_one₀ (localNorm_nonneg _) localNorm_self he.ne'
  rw [localNorm_div,localNorm_pow,localNorm_pow,hu,one_pow,div_one]
  simp [localNorm]

theorem contribution {q : ℕ} (hq : 0 < q) (i : Pole 480) (hi : peak i.val)
    {a b : Code} (he : numCode i.val = a ∧ denCode i.val = b)
    {l : List ℤ} {r : ℤ} (h : verify q a b l = true ∧ signed q i.val l = r) :
    Near ((P:ℚ)^(46*q) * part hq i) r := by
  rw [← h.2,signed]
  refine chain ?_ (mod_close _)
  rw [score_eq,Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_sum,
    part, mul_sum, mul_sum, Near, ← sum_sub_distrib]
  apply localNorm_sum_lt_one
  intro j _
  let s := order (2*q+1) j
  let w := (s-1).choose (2*q+1-1)
  have hm := jet_check hq i he h.1 j
  have ht := at_peak i hi (e := s) (by unfold s order; omega)
  have h1 := close_product (localNorm_of_close hm (localNorm_int _)) (by simp : localNorm P 1 ≤ 1) hm ht
  rw [mul_one] at h1
  have h2 := localNorm_mul_lt (localNorm_mul_lt h1 (localNorm_nat (p := P) w))
    (show localNorm P ((-1:ℚ)^i.val) ≤ 1 by simp [localNorm])
  rw [Int.cast_mul, Int.cast_natCast, derived, show 46*q = 9*q+j.val+s by unfold s order; omega,
    pow_add _ _ s]
  convert h2 using 2
  unfold w s
  ring

end PoweredBeta.Seed
