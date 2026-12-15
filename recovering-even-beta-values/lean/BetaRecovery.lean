module
public import Mathlib.Tactic.Linarith
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
noncomputable section
namespace BetaRecovery
open Matrix Polynomial

def beta (s : ℕ) : ℝ := ∑' j : ℕ, (-1:ℝ)^j / (2*j+1:ℝ)^s

def scale (j : ℕ) : ℚ := 2^(2*j+2) * (Nat.factorial (2*j+1) : ℚ)

def window (h n : ℕ) : Fin n → ℝ := fun i => beta (2*(h+i.val)+2)

/-- The first e rows are shifts of P. The last d are shifts of Q. -/
def rows (P Q : ℚ[X]) (d e : ℕ) := (Q.sylvester P e d)ᵀ

def transform (P Q : ℚ[X]) (d e h : ℕ) :=
  rows P Q d e * diagonal (fun i : Fin (e+d) => scale (h+i.val))

def act {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (x : Fin n → ℝ) :=
  (A.map (algebraMap ℚ ℝ)) *ᵥ x

def endpoint {n : ℕ} (a : Fin n → ℚ) : Fin n → ℝ := fun i => (a i : ℝ)

-- proofs
theorem first_rows (P Q : ℚ[X]) (d e : ℕ) (i : Fin e) (j : Fin (e+d)) :
    rows P Q d e (Fin.castAdd d i) j =
      if j.val ∈ Set.Icc i.val (i.val+d) then P.coeff (j.val-i.val) else 0 := by
  simp [rows,Polynomial.sylvester]

theorem second_rows (P Q : ℚ[X]) (d e : ℕ) (i : Fin d) (j : Fin (e+d)) :
    rows P Q d e (Fin.natAdd e i) j =
      if j.val ∈ Set.Icc i.val (i.val+e) then Q.coeff (j.val-i.val) else 0 := by
  simp [rows,Polynomial.sylvester]

theorem shifted_coprime {P Q : ℚ[X]} (hc : IsCoprime P Q) (h0 : P.coeff 0 ≠ 0) :
    IsCoprime P (X*Q) := by
  apply IsCoprime.mul_right _ hc
  exact (prime_X.coprime_iff_not_dvd.mpr (mt X_dvd_iff.mp h0)).symm

theorem invertible {P Q : ℚ[X]} {d e : ℕ} (hd : P.natDegree = d) (he : Q.natDegree = e)
    (hc : IsCoprime P Q) (h : ℕ) : IsUnit (transform P Q d e h).det := by
  subst d e
  unfold transform rows
  rw [det_mul,det_transpose,det_diagonal]
  apply IsUnit.mul
  · exact isUnit_iff_ne_zero.mpr (resultant_ne_zero Q P hc.symm)
  · apply isUnit_iff_ne_zero.mpr
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => by unfold scale; positivity)

theorem inverse_affine {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (hu : IsUnit A.det)
    (a : Fin n → ℚ) (x y : Fin n → ℝ) :
    y = endpoint a + act A x ↔ x = act A⁻¹ (y - endpoint a) := by
  constructor
  · rintro rfl
    rw [add_sub_cancel_left]
    unfold act
    rw [mulVec_mulVec,← Matrix.map_mul,nonsing_inv_mul _ hu,Matrix.map_one (algebraMap ℚ ℝ) (map_zero _) (map_one _),one_mulVec]
  · intro eq
    rw [eq]
    unfold act
    rw [mulVec_mulVec,← Matrix.map_mul,mul_nonsing_inv _ hu,Matrix.map_one (algebraMap ℚ ℝ) (map_zero _) (map_one _),one_mulVec,
      add_sub_cancel]

theorem fifty {P Q : ℚ[X]} (hd : P.natDegree = 16) (he : Q.natDegree = 34)
    (hc : IsCoprime P Q) (h : ℕ) (a : Fin 50 → ℚ) (y : Fin 50 → ℝ)
    (hy : y = endpoint a + act (transform P Q 16 34 h) (window h 50)) :
    window h 50 = act (transform P Q 16 34 h)⁻¹ (y - endpoint a) := by
  exact (inverse_affine _ (invertible hd he hc h) _ _ _).mp hy

theorem catalan {P Q : ℚ[X]} (hd : P.natDegree = 16) (he : Q.natDegree = 34)
    (hc : IsCoprime P Q) (a : Fin 50 → ℚ) (y : Fin 50 → ℝ)
    (hy : y = endpoint a + act (transform P Q 16 34 0) (window 0 50)) :
    beta 2 = ∑ j : Fin 50, ((transform P Q 16 34 0)⁻¹ 0 j : ℝ) * (y j - a j) := by
  simpa [window,act,endpoint,mulVec,dotProduct] using
    congrFun (fifty hd he hc 0 a y hy) (0 : Fin 50)

theorem shifted_window {P Q : ℚ[X]} (hd : P.natDegree = 16) (he : Q.natDegree = 34)
    (hc : IsCoprime P Q) (h0 : P.coeff 0 ≠ 0) (a : Fin 51 → ℚ) (y : Fin 51 → ℝ)
    (hy : y = endpoint a + act (transform P (X*Q) 16 35 1) (window 1 51)) :
    window 1 51 = act (transform P (X*Q) 16 35 1)⁻¹ (y - endpoint a) := by
  have hn : Q ≠ 0 := by intro h; simp [h] at he
  have hq : (X*Q).natDegree = 35 := by rw [natDegree_X_mul hn,he]
  exact (inverse_affine _ (invertible hd hq (shifted_coprime hc h0) 1) _ _ _).mp hy

theorem alternating_telescoping (H : ℕ → ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range m, (-1:ℝ)^j * (H j + H (j+1))) = H 0 - (-1:ℝ)^m*H m := by
  simpa only [pow_zero,one_mul] using calc
    _ = ∑ j ∈ Finset.range m, ((-1:ℝ)^j * H j - (-1:ℝ)^(j+1) * H (j+1)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ]
      ring
    _ = _ := Finset.sum_range_sub' (fun i => (-1:ℝ)^i * H i) m

theorem odd_poles {n : ℕ} (hn : Even n) (c : ℕ → ℚ)
    (flip : ∀ j ≤ n, c (n-j) = - c j) :
    (∑ j ∈ Finset.range (n+1), (-1:ℚ)^j * c j) = 0 := by
  let f (i : ℕ) := (-1:ℚ)^i * c i
  have van : (∑ j ∈ Finset.range (n+1), f j) = -(∑ j ∈ Finset.range (n+1), f j) := by
    conv_lhs => rw [← Finset.sum_range_reflect f (n+1)]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have h : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have e : (-1:ℚ)^(n-i) = (-1:ℚ)^i := by
      calc
        _ = (-1:ℚ)^(n-i)*((-1:ℚ)^i * (-1:ℚ)^i) := by rw [← mul_pow]; norm_num
        _ = _ := by rw [← mul_assoc,← pow_add,Nat.sub_add_cancel h,hn.neg_one_pow,one_mul]
    simp only [f,Nat.add_sub_cancel,flip i h,e,mul_neg]
  change (∑ j ∈ Finset.range (n+1), f j) = 0
  linarith

end BetaRecovery
