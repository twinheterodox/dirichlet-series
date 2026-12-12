module

public import AsymptoticBeta.Expansion
public import AsymptoticBeta.Minor

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Polynomial Finset
variable {T : Finset ℚ} {s k A a b : ℕ}

theorem den_eval (n s : ℕ) (t : ℝ) :
    (poleDen s n).eval₂ (Rat.castHom ℝ) t = block (n+1) t ^ s := by
  let g := eval₂RingHom (Rat.castHom ℝ) t
  have h (i : Pole n) : g (X-C (polePoint i)) = t + i.val := by
    rw [map_sub,coe_eval₂RingHom,eval₂_X,eval₂_C]
    simp [polePoint]
  change g (poleDen s n) = _
  rw [poleDen,map_prod]
  simp only [map_pow,h]
  rw [prod_pow,block, Fin.prod_univ_eq_prod_range (fun j : ℕ ↦ t + (j:ℝ)) (n+1)]

theorem num_eval (T : Finset ℚ) (k A : ℕ) (z : ℝ) :
    (gridPoly T (2*k) A).eval₂ (Rat.castHom ℝ) (z-k) =
      (A:ℝ)^(2*k) / (Nat.factorial (2*k):ℝ)^T.card * numerator T k z := by
  let g := eval₂RingHom (Rat.castHom ℝ) (z-k)
  have he (t : ℚ) : g (rising (2*k) t) = block (2*k) (z-k+t) := by
    rw [rising,map_prod,block]
    refine prod_congr rfl fun j _ ↦ ?_
    rw [map_add,coe_eval₂RingHom,eval₂_X,eval₂_C]
    simp [add_assoc]
  change g (gridPoly T (2*k) A) = _
  rw [gridPoly,map_mul,map_prod]
  simp only [he,numerator]
  congr 1
  simp [g]

theorem value_real {c : Table (2*k) s}
    (hc : Expands (topPoly T s A (2*k) a b) c) {t : ℚ} {z : ℝ}
    (ht : ∀ i : Pole (2*k), t+i.val ≠ 0) (hz : (t:ℝ) = z-k) :
    (value c t:ℝ) =
      kernel T s k (factor (2*k) T.card s A) z *
      ((realBasis k (2*k) a).eval z * (realBasis k (2*k) b).eval z) /
        (E (2*k) a * E (2*k) b) := by
  rw [value_eq hc t ht,Rat.cast_div]
  have hand (p : ℚ[X]) : ((p.eval t:ℚ):ℝ) = p.eval₂ (Rat.castHom ℝ) (z-k) := by
    rw [← hz]
    exact (eval₂_at_apply (p := p) (Rat.castHom ℝ) t).symm
  rw [hand,hand,topPoly,eval₂_mul,eval₂_C,eval₂_mul,eval₂_mul,num_eval,basis_eval,basis_eval,
    den_eval,kernel,factor]
  simp only [Rat.coe_castHom,Rat.cast_pow,Rat.cast_natCast]
  simp only [div_eq_mul_inv,mul_inv]
  ring

end AsymptoticBeta
