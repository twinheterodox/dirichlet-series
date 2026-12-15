module

public import PeriodicDirichlet.Family
public import AsymptoticBeta.TailArithmetic

@[expose] public section
noncomputable section
namespace PeriodicDirichlet
open AsymptoticBeta Finset BetaCommon

variable {D s q n δ : ℕ} [NeZero D] {f : ZMod D → ℚ} {Q U : Finset ℕ} {c : Table n s}

def correction (f : ZMod D → ℚ) (q : ℕ) (c : Table n s) : ℚ :=
  -∑ i, ∑ j, c i j * (q:ℚ)^ord j *
    ∑ l ∈ range (i.val*q), f (l+1) / ((l:ℚ)+1)^ord j

theorem endpoint_ok (hc : integralTable c) (i : Pole n) (a : ℕ) (ha : 1 ≤ a) (hu : a ≤ n) :
    ∃ z : ℤ, (z:ℚ) = (n.lcmUpto:ℚ)^s * ∑ j, c i j / (a:ℚ)^ord j := by
  obtain ⟨b,hb⟩ := (Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨ha,hu⟩) : a ∣ n.lcmUpto)
  change n.lcmUpto = a*b at hb
  apply integral_mul_sum
  intro j _
  obtain ⟨z,h⟩ := hc i j
  refine ⟨z*(b:ℤ)^ord j,?_⟩
  rw [Int.cast_mul,Int.cast_pow,Int.cast_natCast,h]
  have hd : (n.lcmUpto:ℚ)^s = (n.lcmUpto:ℚ)^j.val * ((a:ℚ)*b)^ord j := by
    rw [← Nat.cast_mul,← hb,← pow_add,show j.val+ord j=s by unfold ord;omega]
  rw [hd,mul_pow]
  field_simp

omit [NeZero D] in
theorem sample_integral (H : Family Q U f) (hq : q ∈ Q)
    (hc : integralTable c) (hz : zeros (fractions U) c)
    (i : Pole n) {l : ℕ} (hl : l < i.val*q) (hf : f (l+1) ≠ 0) :
    ∃ z : ℤ, (z:ℚ) = (n.lcmUpto:ℚ)^s * ∑ j, c i j / (sample q l)^ord j := by
  rcases H.decompose hq hl hf with ⟨t,ht,r,hr,he⟩|⟨a,ha,hu,he⟩
  case inr =>
    rw [he]
    exact endpoint_ok hc i a ha (hu.trans (Nat.le_of_lt_succ i.isLt))
  let A (k : ℕ) (j : Fin s) := if hk : k < n+1 then c ⟨k,hk⟩ j else 0
  have hi (k : ℕ) (hk : k ≤ n) (j : Fin s) (_ : j ∈ univ) :
      ∃ z : ℤ, (z : ℚ) = ((1 : ℕ) * (n.lcmUpto : ℚ))^(s-ord j) * A k j := by
    have hk' : k < n+1 := by omega
    rw [show s-ord j = j.val by unfold ord;omega]
    simpa only [A,dite_eq_left hk',Nat.cast_one,one_mul] using hc ⟨k,hk'⟩ j
  have h0 : ∑ k ∈ range (n+1), ∑ j : Fin s, A k j /
      (sample q l + ((1:ℕ):ℚ)*((k:ℚ)-i.val))^ord j = 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ ∑ j : Fin s, A k j /
      (sample q l + ((1:ℕ):ℚ)*((k:ℚ)-i.val))^ord j)]
    have hh (k : ℕ) : sample q l + ((1:ℕ):ℚ) * ((k:ℚ)-i.val) = r+t-i.val+k := by
      rw [he,Nat.cast_one];ring
    simpa only [hh,A,dite_eq_left (Fin.isLt _),value] using hz t ht i r hr
  have h := grouped_pole_integral 1 (Nat.le_of_lt_succ i.isLt) univ ord
    (fun j _ ↦ Nat.sub_le s j.val) _ A hi h0
  simpa only [A,dite_eq_left i.isLt,Nat.cast_one,one_mul] using h

omit [NeZero D] in
theorem correction_groups (q : ℕ) (c : Table n s) :
    correction f q c = -∑ i, ∑ l ∈ range (i.val*q), f (l+1) *
        ∑ j, c i j / (sample q l)^ord j := by
  unfold correction
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun l _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [sample,div_pow,div_div_eq_mul_div]
  ring

omit [NeZero D] in
theorem correction_integral (H : Family Q U f) (W : Coeffs Q f δ s)
    (u : Fin (W.k+1)) (hc : integralTable c) (hz : zeros (fractions U) c) :
    ∃ z : ℤ, (z:ℚ) = (n.lcmUpto:ℚ)^s * ((W.w u:ℚ) * correction f (W.x u) c) := by
  rw [correction_groups,mul_neg,mul_neg]
  suffices H' : ∃ z : ℤ, (z:ℚ) = (n.lcmUpto:ℚ)^s *
      ((W.w u:ℚ) * ∑ i, ∑ l ∈ range (i.val*W.x u), f (l+1) *
      ∑ j, c i j / (sample (W.x u) l)^ord j) by
    obtain ⟨z,h⟩ := H'
    exact ⟨-z, by rw [Int.cast_neg,h]⟩
  rw [mul_sum]
  apply integral_mul_sum
  intro i _
  rw [mul_sum]
  apply integral_mul_sum
  intro l hl
  by_cases hf : f (l+1) = 0
  · exact ⟨0,by simp [hf]⟩
  obtain ⟨z,hz⟩ := sample_integral H (W.mem u) hc hz i (mem_range.mp hl) hf
  obtain ⟨v,hv⟩ := W.integral u (l+1)
  exact ⟨v*z,by rw [Int.cast_mul,hv,hz];ring⟩

end PeriodicDirichlet
