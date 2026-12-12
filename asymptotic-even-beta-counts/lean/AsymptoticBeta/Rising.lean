module

public import AsymptoticBeta.Multiplier
public import AsymptoticBeta.Poles

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Polynomial Finset BetaCommon

def rising (n : ℕ) (t : ℚ) : ℚ[X] := ∏ j ∈ range n, (X + C (t+j))

theorem rising_monic (n : ℕ) (t : ℚ) : (rising n t).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _

theorem rising_degree (n : ℕ) (t : ℚ) : (rising n t).natDegree = n := by
  unfold rising
  rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _]
  simp only [natDegree_X_add_C,sum_const,card_range,smul_eq_mul,mul_one]

def paid (n : ℕ) (t : ℚ) : ℚ[X] := C ((payment n t.den:ℚ) / n.factorial) * rising n t

theorem paid_taylor (n : ℕ) (t : ℚ) (a : ℤ) :
    taylor (a:ℚ) (paid n t) =
      blockWithMultiplier n 1 t.den t.den (extra n t.den) ((t.den:ℤ)*a + t.num) := by
  have h (j : ℕ) :
      C (t.den : ℚ) * X + C ((t.den:ℚ)*j + ((↑t.den*a+t.num:ℤ):ℚ)) =
        C (t.den:ℚ) * (X + C (a:ℚ) + C (t+j)) := by
    have he : (t.den:ℚ)*t = t.num := by rw [mul_comm,Rat.mul_den_eq_num]
    rw [mul_add,mul_add,← map_mul,← map_mul,add_assoc,← map_add]
    congr 2
    push_cast
    rw [mul_add (t.den:ℚ) t, he]
    ring
  change (taylorAlgHom (a:ℚ)) (paid n t) = _
  simp only [paid,rising,map_mul (taylorAlgHom (a:ℚ)),map_prod (taylorAlgHom (a:ℚ)),
    map_add (taylorAlgHom (a:ℚ)),taylorAlgHom_apply,taylor_X,taylor_C,
    blockWithMultiplier,one_mul,pow_one,h,prod_mul_distrib,prod_const,card_range]
  rw [← mul_assoc,← map_pow,← map_mul]
  congr 2
  unfold payment
  push_cast
  ring

theorem paid_integral (n : ℕ) (t : ℚ) (a : ℤ) :
    IntegralAtScale (n.lcmUpto:ℚ) (atPoint (a:ℚ) (paid n t)) := by
  change IntegralAtScale _ (↑(taylor (a:ℚ) (paid n t)) : PowerSeries ℚ)
  rw [paid_taylor]
  exact scaled_block_integral n t.den t.den_pos _

theorem int_const (d : ℚ) (a : ℕ) : IntegralAtScale d (PowerSeries.C (a:ℚ)) := by
  intro k
  by_cases hk : k = 0
  · exact ⟨a,by simp [hk]⟩
  · exact ⟨0,by rw [PowerSeries.coeff_C,ite_eq_right hk,mul_zero,Int.cast_zero]⟩

end AsymptoticBeta
