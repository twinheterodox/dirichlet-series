module

public import AsymptoticBeta.Rising
public import AsymptoticBeta.Factorial

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Polynomial Finset BetaCommon

def basicPoly (r : ℕ) : ℚ[X] := C (1 / (r.factorial:ℚ)) * rising r 0

theorem basicPoly_integral {r n : ℕ} (hr : r ≤ n) (a : ℤ) :
    IntegralAtScale (n.lcmUpto:ℚ) (atPoint (a:ℚ) (basicPoly r)) := by
  have h : basicPoly r = paid r 0 := by
    simp [paid,payment,extra,basicPoly]
  have hd : r.lcmUpto ∣ n.lcmUpto := by
    apply Finset.lcm_dvd
    intro i hi
    obtain ⟨hi,hj⟩ := mem_Icc.mp hi
    exact Finset.dvd_lcm (mem_Icc.mpr ⟨hi,hj.trans hr⟩)
  obtain ⟨d,hd⟩ := hd
  rw [h]
  intro j
  obtain ⟨z,hz⟩ := paid_integral r 0 a j
  refine ⟨(d:ℤ)^j*z,?_⟩
  rw [Int.cast_mul,Int.cast_pow,Int.cast_natCast,hz,hd,Nat.cast_mul,mul_pow]
  ring

def basis (n i : ℕ) : ℚ[X] := basicPoly n ^ (i/n) * basicPoly (i%n)

theorem basis_integral {n : ℕ} (hn : 0 < n) (i : ℕ) (a : ℤ) :
    IntegralAtScale (n.lcmUpto:ℚ) (atPoint (a:ℚ) (basis n i)) := by
  rw [basis,map_mul,map_pow]
  exact ((basicPoly_integral le_rfl a).pow _).mul (basicPoly_integral (Nat.mod_lt i hn).le a)

theorem basicPoly_degree (r : ℕ) : (basicPoly r).natDegree ≤ r := by
  unfold basicPoly
  exact (natDegree_mul_le ..).trans (by rw [natDegree_C,zero_add,rising_degree])

theorem basis_degree (n i : ℕ) : (basis n i).natDegree ≤ i := by
  unfold basis
  apply (natDegree_mul_le ..).trans
  rw [natDegree_pow]
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ (basicPoly_degree n))
    (basicPoly_degree (i%n))).trans_eq (by rw [mul_comm (i/n),Nat.div_add_mod])

def realBlock (k r : ℕ) : ℝ[X] :=
  ∏ j ∈ range r, (X + C ((j:ℝ)-k))

def realBasis (k n i : ℕ) : ℝ[X] := realBlock k n ^ (i/n) * realBlock k (i%n)

theorem realBlock_monic (k r : ℕ) : (realBlock k r).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _

theorem realBasis_monic (k n i : ℕ) : (realBasis k n i).Monic :=
  ((realBlock_monic k n).pow _).mul (realBlock_monic ..)

theorem realBasis_degree (k n i : ℕ) : (realBasis k n i).natDegree = i := by
  have h (r : ℕ) : (realBlock k r).natDegree = r := by
    unfold realBlock
    rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _]
    simp only [natDegree_X_add_C,sum_const,card_range,smul_eq_mul,mul_one]
  unfold realBasis
  rw [natDegree_mul ((realBlock_monic k n).pow _).ne_zero (realBlock_monic ..).ne_zero,
    natDegree_pow,h,h,mul_comm (i/n),Nat.div_add_mod]

theorem basicPoly_eval (k r : ℕ) (x : ℝ) :
    (basicPoly r).eval₂ (Rat.castHom ℝ) (x-k) = (realBlock k r).eval x / r.factorial := by
  let g := eval₂RingHom (Rat.castHom ℝ) (x-k)
  change g (basicPoly r) = _
  simp only [basicPoly,rising,realBlock,map_mul,map_prod,map_add,eval_prod,eval_add,eval_X,eval_C]
  have h (a : ℚ) : g (C a) = (a:ℝ) := eval₂_C ..
  have h' : g X = x-k := eval₂_X ..
  simp only [h,h',Rat.cast_zero,zero_add,Rat.cast_natCast,Rat.cast_div,Rat.cast_one]
  rw [one_div,div_eq_inv_mul]
  congr 1
  exact prod_congr rfl fun j _ ↦ by ring

theorem basis_eval (k n i : ℕ) (x : ℝ) :
    (basis n i).eval₂ (Rat.castHom ℝ) (x-k) = (realBasis k n i).eval x / E n i := by
  rw [basis,eval₂_mul,eval₂_pow,basicPoly_eval,basicPoly_eval,div_pow,div_mul_div_comm,
    realBasis,eval_mul,eval_pow,E]

end AsymptoticBeta
