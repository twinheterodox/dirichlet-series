module

public import FifteenBeta.CertA.Cells
public import FifteenBeta.CertA.Jump

@[expose] public section

namespace BetaIrr.Fifteen.CertA

lemma offset_diff (o r : ℤ × ℤ) (x : ℚ) :
    offset (diff o r) x = offset o x - offset r x := by
  unfold offset diff; push_cast; ring

lemma scaled_eq (z : Point) (hz : 0 < z.den) (o : ℤ × ℤ) :
    offset o z.val * (192 * (z.den : ℚ)) = (scaled z o : ℚ) := by
  have : (0 : ℚ) < z.den := by exact_mod_cast hz
  unfold offset Point.val scaled
  push_cast
  field_simp
  ring

lemma floor_up (a b : Point) (ha : 0 < a.den) (hb : 0 < b.den)
    (x : ℚ) (hx : a.val < x) (hy : x < b.val) (o : ℤ × ℤ) :
    ⌊offset o x⌋ ≤ up a b o := by
  let z := if 0 < o.1 then b else a
  have hz : 0 < z.den := by unfold z; split <;> assumption
  have hd : (0:ℚ) < 192 * (z.den:ℚ) := by positivity
  have he := scaled_eq z hz o
  have hf := Int.floor_le (offset o x)
  apply (Int.le_ediv_iff_mul_le (show 0 < 192 * z.den by positivity)).mpr
  by_cases ho : o.1 = 0
  · rw [ite_eq_left ho, sub_zero]
    have ht : offset o x = offset o z.val := by simp [offset, ho]
    have h := (mul_le_mul_of_nonneg_right (hf.trans_eq ht) hd.le).trans_eq he
    exact_mod_cast h
  rw [ite_eq_right ho]
  have ht : offset o x < offset o z.val := by
    unfold offset z
    split
    · have : (0:ℚ) < o.1 := by exact_mod_cast (by omega : 0 < o.1)
      nlinarith
    · have : (o.1:ℚ) < 0 := by exact_mod_cast (by omega : o.1 < 0)
      nlinarith
  have h := (mul_lt_mul_of_pos_right (hf.trans_lt ht) hd).trans_eq he
  have hk : ⌊offset o x⌋ * (192*z.den) < scaled z o := by exact_mod_cast h
  exact Int.le_sub_one_of_lt hk

lemma low_floor (a b : Point) (ha : 0 < a.den) (hb : 0 < b.den)
    (x : ℚ) (hx : a.val < x) (hy : x < b.val) (o : ℤ × ℤ) :
    low a b o ≤ ⌊offset o x⌋ := by
  let z := if 0 < o.1 then a else b
  have hz : 0 < z.den := by unfold z; split <;> assumption
  have hd : (0:ℚ) < 192 * (z.den:ℚ) := by positivity
  have ht : offset o z.val ≤ offset o x := by
    unfold offset z
    split
    · have : (0:ℚ) < o.1 := by exact_mod_cast (by omega : 0 < o.1)
      nlinarith
    · have : (o.1:ℚ) ≤ 0 := by exact_mod_cast (by omega : o.1 ≤ 0)
      nlinarith
  apply Int.le_floor.mpr
  apply le_trans _ ht
  apply (mul_le_mul_iff_left₀ hd).mp
  rw [scaled_eq z hz o]
  have h : low a b o * (192 * z.den) ≤ scaled z o :=
    Int.ediv_mul_le _ (show 192*z.den ≠ 0 by positivity)
  exact_mod_cast h

end BetaIrr.Fifteen.CertA
