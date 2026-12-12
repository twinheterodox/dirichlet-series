module

public import AsymptoticBeta.Points
public import AsymptoticBeta.Expansion
public import BetaCommon.GroupedIntegrality

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Finset BetaCommon
variable {n s q : ℕ} {Q : Finset ℕ} {c : Table n s}

def rowConstant (q : ℕ) (c : Table n s) : ℚ :=
  -∑ i, ∑ j, c i j * (q : ℚ)^ord j *
    ∑ l ∈ range (i.val*(q/2)), (-1 : ℚ)^l / (2*(l:ℚ)+1)^ord j

theorem group_integral (hQ : good Q) (hcl : ClosedGrid Q) (hq : q ∈ Q)
    (hc : integralTable c) (hz : zeros (fractions Q) c)
    (i : Pole n) {l : ℕ} (hl : l < i.val*(q/2)) :
    ∃ z : ℤ, (z:ℚ) = (n.lcmUpto:ℚ)^s * ∑ j, c i j / (point q l)^ord j := by
  obtain ⟨t,ht,r,hr,he⟩ := point_decomp hQ hcl hq hl
  let A (k : ℕ) (j : Fin s) := if hk : k < n+1 then c ⟨k,hk⟩ j else 0
  have hi (k : ℕ) (hk : k ≤ n) (j : Fin s) (_ : j ∈ univ) :
      ∃ z : ℤ, (z : ℚ) = ((1 : ℕ) * (n.lcmUpto : ℚ))^(s-ord j) * A k j := by
    have hk' : k < n+1 := by omega
    rw [show s-ord j = j.val by unfold ord;omega]
    simpa only [A,dite_eq_left hk',Nat.cast_one,one_mul] using hc ⟨k,hk'⟩ j
  have h0 : ∑ k ∈ range (n+1), ∑ j : Fin s, A k j /
      (point q l + ((1:ℕ):ℚ)*((k:ℚ)-i.val))^ord j = 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ ∑ j : Fin s, A k j /
      (point q l + ((1:ℕ):ℚ)*((k:ℚ)-i.val))^ord j)]
    have hh (k : ℕ) : point q l + ((1:ℕ):ℚ) * ((k:ℚ)-i.val) = r+t-i.val+k := by
      rw [he,Nat.cast_one];ring
    simpa only [hh,A,dite_eq_left (Fin.isLt _),value] using hz t ht i r hr
  have h := grouped_pole_integral 1 (Nat.le_of_lt_succ i.isLt) univ ord
    (fun j _ ↦ Nat.sub_le s j.val) _ A hi h0
  simpa only [A,dite_eq_left i.isLt,Nat.cast_one,one_mul] using h

theorem rowConstant_groups (q : ℕ) (c : Table n s) :
    rowConstant q c = -∑ i, ∑ l ∈ range (i.val*(q/2)), (-1:ℚ)^l *
        ∑ j, c i j / (point q l)^ord j := by
  unfold rowConstant
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun l _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [point,div_pow,div_div_eq_mul_div]
  ring

theorem rowConstant_integral (hQ : good Q) (hcl : ClosedGrid Q) (hq : q ∈ Q)
    (hc : integralTable c) (hz : zeros (fractions Q) c) :
    ∃ z : ℤ, (z:ℚ) = (n.lcmUpto:ℚ)^s * rowConstant q c := by
  rw [rowConstant_groups,mul_neg]
  suffices H : ∃ z : ℤ, (z:ℚ) = (n.lcmUpto:ℚ)^s *
      ∑ i, ∑ l ∈ range (i.val*(q/2)), (-1:ℚ)^l * ∑ j, c i j / (point q l)^ord j by
    obtain ⟨z,h⟩ := H
    exact ⟨-z, by rw [Int.cast_neg,h]⟩
  apply integral_mul_sum
  intro i _
  apply integral_mul_sum
  intro l hl
  obtain ⟨z,hz⟩ := group_integral hQ hcl hq hc hz i (mem_range.mp hl)
  refine ⟨(-1:ℤ)^l * z,?_⟩
  push_cast
  rw [hz]
  ring

end AsymptoticBeta
