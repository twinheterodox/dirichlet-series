module

public import PeriodicDirichlet.Blocks
public import PeriodicDirichlet.Primes

@[expose] public section
noncomputable section
namespace PeriodicDirichlet
open AsymptoticBeta Finset
variable {P V : Primes} {X : ℝ} {n : ℕ}

theorem index_divisor (hX : (width P V:ℝ) ≤ X)
    (hn : n ∈ indices P V (X-width P V)) {m : ℕ} (h : m ∣ n) : m ∈ indices P V X := by
  have hx := sub_nonneg.mpr hX
  obtain ⟨d,rfl⟩ := h
  obtain ⟨hp,hu⟩ := index_upper hx hn
  have hd := Nat.pos_of_mul_pos_left hp
  apply index_inner (Nat.pos_of_mul_pos_right hp)
  have ht := hu.trans (mul_le_mul_of_nonneg_left (boost_mul P m d) hx)
  rw [Nat.cast_mul,← mul_assoc] at ht
  exact le_of_mul_le_mul_right (ht.trans (mul_le_mul_of_nonneg_left (boost_linear P hd)
    (mul_nonneg hx (boost_pos P m).le))) (show (0:ℝ) < d by positivity)

theorem index_count (P V : Primes) (X : ℝ) :
    X * gain P - width P V ≤ ((indices P V X).card:ℝ) := by
  have hm := width_pos P V
  have he : ∑ n ∈ Icc 1 (width P V), boost P n = (width P V:ℝ) * gain P := by
    let u := fun p : Nat.Primes ↦ if p ∈ P then 1/((p.val:ℝ)-1) else 0
    have hf (n : ℕ) : boost P n =
        ∏ p ∈ P ∪ V, (1 + if p.val ∣ n then u p else 0) := by
      refine Eq.trans ?_ (prod_subset (show P ⊆ P ∪ V from subset_union_left) (fun p _ hp ↦ by simp [u,hp]))
      exact prod_congr rfl fun p hp ↦ by simp [u,hp]
    simp_rw [hf]
    rw [width,mean_factor]
    congr 1
    symm
    refine Eq.trans ?_ (prod_subset (show P ⊆ P ∪ V from subset_union_left) (fun p _ hp ↦ by simp [u,hp]))
    refine prod_congr rfl fun p hp ↦ ?_
    simp only [u,hp,ite_true,densityFactor,div_eq_mul_inv,mul_inv]
    ring
  rw [indices,card_image_of_injOn (number_inj ..),blocks,card_sigma]
  simp only [card_range,Nat.cast_sum]
  calc
    _ = ∑ n ∈ Icc 1 (width P V), (X * boost P n / width P V - 1) := by
      simp only [div_eq_mul_inv]
      rw [sum_sub_distrib,← sum_mul,← mul_sum,he,sum_const,nsmul_eq_mul]
      simp only [Nat.card_Icc,Nat.add_sub_cancel,mul_one]
      field_simp
    _ ≤ _ := sum_le_sum fun n _ ↦ (Nat.sub_one_lt_floor _).le

theorem block_cost (hX : 0 ≤ X) (hi : n ∈ Icc 1 (width P V)) :
    ∑ k ∈ range (lengthAt P V X n),
        (↑(n+k*width P V:ℕ):ℝ) / boost P (n+k*width P V) / boost V (n+k*width P V)
      ≤ X / 2 * (X * (boost P n / boost V n) / width P V + 1) := by
  have hm := width_pos P V
  have hn : (n:ℝ) ≤ width P V := by exact_mod_cast (mem_Icc.mp hi).2
  have hp := boost_pos P n
  have hv := boost_pos V n
  have hsum (r : ℕ) : ∑ k ∈ range r, ((k:ℝ)+1) = r * ((r:ℝ)+1)/2 := by
    induction r with
    | zero => simp
    | succ r ih => rw [sum_range_succ,ih];push_cast;ring
  calc
    _ ≤ ∑ k ∈ range (lengthAt P V X n),
        ((width P V:ℝ) / boost P n / boost V n) * ((k:ℝ)+1) := by
      refine sum_le_sum fun k _ ↦ ?_
      rw [show boost P (n+k*width P V) = boost P n from boost_periodic subset_union_left n k,
        show boost V (n+k*width P V) = boost V n from boost_periodic subset_union_right n k]
      push_cast
      field_simp
      linarith
    _ ≤ X / 2 * (((lengthAt P V X n:ℝ)+1)/boost V n) := by
      rw [← mul_sum,hsum]
      have he := length_le (P := P) (V := V) hX n
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right he
        (show (0:ℝ) ≤ (lengthAt P V X n:ℝ)+1 by positivity)]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have he := length_le (P := P) (V := V) hX n
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left (boost_one V n) (Nat.cast_nonneg (α := ℝ) (width P V))]

theorem index_cost (h : Disjoint P V) (hX : 0 ≤ X) :
    ∑ n ∈ indices P V X, (n:ℝ) / boost P n / boost V n ≤
      X / 2 * (X * (gain P * drag V) + width P V) := by
  rw [indices,sum_image (number_inj ..),blocks,sum_sigma]
  refine (sum_le_sum fun n hn ↦ block_cost hX hn).trans_eq ?_
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
  simp_rw [div_eq_mul_inv _ (width P V:ℝ)]
  rw [← sum_mul,← mul_sum]
  simp only [Nat.card_Icc,Nat.add_sub_cancel,mul_one,width,mean_ratio P V h]
  have := period_pos (P ∪ V)
  field_simp

end PeriodicDirichlet
