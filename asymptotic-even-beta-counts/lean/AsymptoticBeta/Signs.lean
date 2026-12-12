module

public import AsymptoticBeta.Eliminate

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Finset
variable {s : ℕ} {Q : Finset ℕ}

def signAt (q : ℕ) (t : ℚ) : ℝ :=
  ∑ j ∈ range (q/2), if point q j = t then (-1:ℝ)^j else 0

def combined (W : Weights Q s) (t : ℚ) : ℝ := ∑ i, (W.w i:ℝ) * signAt (W.x i) t
def massesAt (W : Weights Q s) (t : ↥(fractions Q)) := combined W t.val

theorem sign_flip {q : ℕ} (hp : 0 < q) (hd : 4 ∣ q) (t : ℚ) :
    signAt q (1-t) = -signAt q t := by
  unfold signAt
  rw [← sum_range_reflect (fun j ↦ if point q j = 1-t then (-1:ℝ)^j else 0),← sum_neg_distrib]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj := mem_range.mp hj
  simp only [point_reflect hp hd hj,sub_right_inj]
  have he : (-1:ℝ)^(q/2-1-j) = -(-1:ℝ)^j := by
    have h : Odd (q/2-1-j+j) := by rw [Nat.odd_iff];omega
    have h1 : (-1:ℝ)^j * (-1:ℝ)^j = 1 := by
      rw [← pow_add];exact (show Even (j+j) from ⟨j,rfl⟩).neg_one_pow
    apply mul_right_cancel₀ (show (-1:ℝ)^j ≠ 0 by simp)
    rw [← pow_add,h.neg_one_pow,neg_mul,h1]
  split <;> simp [he]

theorem combined_flip (hQ : good Q) (W : Weights Q s) (t : ℚ) :
    combined W (1-t) = -combined W t := by
  unfold combined
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  obtain ⟨hp,hd⟩ := hQ _ (W.mem i)
  rw [sign_flip hp hd,mul_neg]

theorem leading (hQ : good Q) (hcl : ClosedGrid Q) (W : Weights Q s) :
    ∃ t, massesAt W t ≠ 0 := by
  let i := Fin.last W.k
  let q := W.x i
  have hmem : q ∈ Q := W.mem i
  obtain ⟨hp,hd⟩ := hQ _ hmem
  let t := point q 0
  refine ⟨⟨t,point_mem hQ hcl hmem (by omega)⟩,?_⟩
  have h0 : signAt q t = 1 := by
    unfold signAt
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · simp [t]
    intro j _ hj
    refine ite_eq_right fun he ↦ ?_
    unfold t point at he
    have := (div_left_inj₀ (show (q:ℚ) ≠ 0 by positivity)).mp he
    push_cast at this
    have : (0:ℚ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj
    linarith
  change combined W t ≠ 0
  unfold combined
  rw [sum_eq_single_of_mem i (mem_univ _), show signAt (W.x i) t = 1 from h0, mul_one]
  · exact Int.cast_ne_zero.mpr W.last
  intro b _ hb
  have hlt : W.x b < q := W.x.strictMono (lt_of_le_of_ne (Fin.le_last _) hb)
  have hb' := (hQ _ (W.mem b)).1
  apply mul_eq_zero_of_right
  refine sum_eq_zero fun j _ ↦ ite_eq_right ?_
  intro he
  unfold t point at he
  have h := (div_eq_div_iff (by positivity) (by positivity)).mp he
  push_cast at h
  nlinarith [show (W.x b:ℚ) < q by exact_mod_cast hlt, Nat.cast_nonneg (α := ℚ) j]

theorem sign_sum (hQ : good Q) (hcl : ClosedGrid Q) {q : ℕ} (hq : q ∈ Q) (f : ℚ → ℝ) :
    ∑ t ∈ fractions Q, signAt q t * f t =
      ∑ j ∈ range (q/2), (-1:ℝ)^j * f (point q j) := by
  simp only [signAt,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [sum_eq_single_of_mem (point q j) (point_mem hQ hcl hq (mem_range.mp hj))]
  · simp
  intro t _ ht
  rw [ite_eq_right (Ne.symm ht),zero_mul]

end AsymptoticBeta
