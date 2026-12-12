module

public import AsymptoticBeta.Weights
public import AsymptoticBeta.LinearForms

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Finset BetaCommon
variable {s n : ℕ} {Q : Finset ℕ} {c : Table n s}

def whole (x : ℝ) : Prop := ∃ z : ℤ, (z:ℝ) = x

theorem whole.add {x y : ℝ} (hx : whole x) (hy : whole y) : whole (x+y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨a+b,by rw [Int.cast_add,ha,hb]⟩

theorem whole.mul {x y : ℝ} (hx : whole x) (hy : whole y) : whole (x*y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨a*b,by rw [Int.cast_mul,ha,hb]⟩

theorem whole.sum {ι : Type} [Fintype ι] {f : ι → ℝ} (hf : ∀ i, whole (f i)) :
    whole (∑ i, f i) := by
  choose z hz using (show ∀ i, ∃ z : ℤ, (z:ℝ) = f i from hf)
  exact ⟨∑ i, z i,by simp only [Int.cast_sum,hz]⟩

theorem table_sum (hc : integralTable c) (j : Fin s) :
    whole ((n.lcmUpto:ℝ)^s * ∑ i, (c i j:ℝ)) := by
  rw [mul_sum]
  apply whole.sum
  intro i
  obtain ⟨z,h⟩ := hc i j
  have he : (z:ℝ) = (n.lcmUpto:ℝ)^j.val * (c i j:ℝ) := by
    simpa using congrArg (fun x : ℚ ↦ (x:ℝ)) h
  refine ⟨(n.lcmUpto:ℤ)^(s-j.val)*z,?_⟩
  rw [Int.cast_mul,Int.cast_pow,Int.cast_natCast,he,← mul_assoc,← pow_add,
    Nat.sub_add_cancel j.isLt.le]

theorem form_split (W : Weights Q s) (c : Table n s) :
    ∑ i, (W.w i:ℝ)*rowForm (W.x i) c =
    (∑ i, (W.w i:ℝ)*(rowConstant (W.x i) c:ℝ)) +
      ∑ j, (∑ i, (c i j:ℝ)) * ((mixture W.x W.w (ord j):ℝ)*betaLimit (ord j)) := by
  simp only [rowForm,mul_add,mul_sum,sum_add_distrib]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [scaled,← sum_mul,Rat.cast_mul,Rat.cast_sum,Rat.cast_pow,Rat.cast_natCast,
    mixture,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
  conv_rhs => arg 2; rw [sum_mul]
  rw [mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  ring

theorem form_whole (hQ : good Q) (hcl : ClosedGrid Q) (W : Weights Q s)
    (hc : integralTable c) (hz : zeros (fractions Q) c)
    (ho : ∀ j, Odd (ord j) → ∑ i, c i j = 0) :
    whole ((n.lcmUpto:ℝ)^s * ∑ i, (W.w i:ℝ)*rowForm (W.x i) c) := by
  rw [form_split,mul_add,mul_sum,mul_sum]
  apply whole.add
  · apply whole.sum
    intro i
    obtain ⟨z,h⟩ := rowConstant_integral hQ hcl (W.mem i) hc hz
    rw [mul_left_comm]
    refine whole.mul ⟨W.w i,rfl⟩ ⟨z,?_⟩
    simpa using congrArg (fun x : ℚ ↦ (x:ℝ)) h
  apply whole.sum
  intro j
  rcases Nat.even_or_odd (ord j) with he|he
  · rw [← mul_assoc, betaLimit, ite_eq_right (show ord j ≠ 1 by
      intro h; rw [h] at he; contradiction)]
    exact (table_sum hc j).mul (W.clears _ (ord_pos j) (Nat.sub_le ..) he)
  · rw [← Rat.cast_sum,ho j he,Rat.cast_zero,zero_mul,mul_zero]
    exact ⟨0,Int.cast_zero⟩

end AsymptoticBeta
