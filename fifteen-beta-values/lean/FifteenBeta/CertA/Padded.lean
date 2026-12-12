module

public import FifteenBeta.CertA.Rounding

@[expose] public section

namespace BetaIrr.Fifteen.CertA

lemma padded_le (a b : Point) (ha : 0 < a.den) (hb : 0 < b.den)
    (ha' : 0 < a.num) (hb' : 0 < b.num) (s r t u : ℕ) :
    up a b ((s:ℤ) - r, (t:ℤ) - u) + 512 ≤ (padded a b s r t u : ℤ) := by
  let z := if r < s then b else a
  have hz : 0 < z.den := by unfold z; split <;> assumption
  have hx : 0 < z.num := by unfold z; split <;> assumption
  let v : ℕ := 2*s*z.num.toNat + 96*t*z.den.toNat + 98304*z.den.toNat
  let w : ℕ := 2*r*z.num.toNat + 96*u*z.den.toNat + (if s = r then 0 else 1)
  let q : ℤ := scaled z ((s:ℤ) - r, (t:ℤ) - u) - (if s = r then 0 else 1)
  have hv : (v:ℤ) - w = q + 512*(192*z.den) := by
    unfold v w q scaled
    split <;> push_cast <;> rw [Int.toNat_of_nonneg hx.le, Int.toNat_of_nonneg hz.le] <;> ring
  have he : up a b ((s:ℤ) - r, (t:ℤ) - u) = q / (192*z.den) := by
    simp only [up, q, z, sub_pos, Int.ofNat_lt, sub_eq_zero, Int.ofNat_inj]
  rw [he]
  change _ ≤ (((v-w)/(192*z.den.toNat):ℕ):ℤ)
  rw [Int.natCast_ediv, Nat.cast_mul,Nat.cast_ofNat, Int.toNat_of_nonneg hz.le]
  apply (Int.le_ediv_iff_mul_le (by positivity)).mpr
  have hd := Int.ediv_mul_le q (show 192*z.den ≠ 0 by positivity)
  have hk : (v:ℤ) - w ≤ ((v-w:ℕ):ℤ) := by omega
  rw [hv] at hk
  linarith

lemma upper_le (a b : Point) (ha : 0 < a.den) (hb : 0 < b.den)
    (ha' : 0 < a.num) (hb' : 0 < b.num)
    (x : ℚ) (hx : a.val < x) (hy : x < b.val) (o : ℤ × ℤ) (ho : o ∈ candidates) :
    f x (offset o x) ≤ upperF a b o := by
  have hr : 0 ≤ o.1 ∧ -1 ≤ o.2 := by
    rcases List.mem_cons.mp ho with rfl | h
    · decide
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp h
    simp [left]
  have hu := floor_up a b ha hb x hx hy
  have hc := low_floor a b ha hb x hx hy (diff o (-72,-1))
  have hd := hu (diff o (168,-1))
  rw [offset_diff] at hc hd
  have hn (d : ℕ × ℕ) :
      (d.2:ℤ) * N x (offset o x) d + (d.2:ℤ)*1024 ≤ (pair a b o d : ℤ) := by
    have hl := hu (diff o (left d))
    have hq := hu (diff (right d) o)
    rw [offset_diff] at hl hq
    have he : diff o (left d) = ((o.1.toNat:ℤ)-d.1, ((o.2+1).toNat:ℤ)-(1:ℕ)) := by
      unfold diff left; apply Prod.ext <;> dsimp <;> omega
    have he' : diff (right d) o =
        (((96:ℕ):ℤ)-(↑(d.1+o.1.toNat:ℕ):ℤ), ((1:ℕ):ℤ)-(↑(o.2+1).toNat:ℤ)) := by
      unfold diff right; apply Prod.ext <;> dsimp <;> omega
    rw [he] at hl
    rw [he'] at hq
    have hp := padded_le a b ha hb ha' hb' o.1.toNat d.1 (o.2+1).toNat 1
    have hk := padded_le a b ha hb ha' hb' 96 (d.1+o.1.toNat) 1 (o.2+1).toNat
    unfold pair N
    rw [← mul_add, Nat.cast_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
    omega
  have h := List.sum_le_sum (l := blocks) (fun d _ => hn d)
  rw [List.sum_map_add, List.sum_map_mul_right] at h
  have hs : (blocks.map fun d => (d.2:ℤ)).sum = 31 := by decide
  have he : (blocks.map fun d => (pair a b o d : ℤ)).sum =
      ((blocks.map (pair a b o)).sum : ℤ) := by
    simp only [Nat.cast_list_sum, List.map_map,Function.comp_def]
  rw [hs, he] at h
  unfold f C upperF
  omega

end BetaIrr.Fifteen.CertA
