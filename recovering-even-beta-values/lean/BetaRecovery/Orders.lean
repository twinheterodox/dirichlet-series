module

public import BetaRecovery.Windows

@[expose] public section
noncomputable section
namespace BetaRecovery

open Finset Matrix Polynomial

variable {K : Submodule ℚ ℝ}

theorem scale_member (q : ℚ) {x : ℝ} (hx : x ∈ K) : (q:ℝ) * x ∈ K := by
  simpa only [Rat.smul_def] using K.smul_mem q hx

theorem rational_member (h1 : 1 ∈ K) (q : ℚ) : (q:ℝ) ∈ K := by
  simpa only [mul_one] using scale_member q h1

theorem unscale_member (q : ℚ) (hq : q ≠ 0) {x : ℝ} (hx : (q:ℝ) * x ∈ K) :
    x ∈ K := by
  have ne : (q:ℝ) ≠ 0 := by exact_mod_cast hq
  simpa [inv_mul_cancel_left₀ ne] using scale_member q⁻¹ hx

theorem window_member {P Q : ℚ[X]} {d e h : ℕ} {y : Fin (e+d) → ℝ}
    (h1 : 1 ∈ K) (hr : recovers P Q d e h y) (hy : ∀ i, y i ∈ K) (i : Fin (e+d)) :
    beta (2*(h+i.val)+2) ∈ K := by
  obtain ⟨_,a,_,ha⟩ := hr
  change window h (e+d) i ∈ K
  rw [ha]
  unfold act mulVec dotProduct
  apply K.sum_mem
  intro j _
  exact scale_member _ (K.sub_mem (hy j) (rational_member h1 (a j)))

theorem derivative_member (h1 : 1 ∈ K) {t : Table} {P : ℚ[X]} (hp : presents t P)
    (h : ℕ) (hb : ∀ j, beta (2*(h+j)+2) ∈ K) : J t h ∈ K := by
  obtain ⟨r,hr⟩ := rational_error t P hp h
  rw [hr]
  exact K.add_mem (rational_member h1 r) (K.sum_mem fun j _ =>
    scale_member (P.coeff j) (scale_member (scale (h+j)) (hb j)))

theorem all_orders (t u : Table) (P Q : ℚ[X]) (hp : presents t P) (hq : presents u Q)
    (hd : P.natDegree = 16) (he : Q.natDegree = 34) (hc : IsCoprime P Q)
    (h0 : P.coeff 0 ≠ 0) (K : Submodule ℚ ℝ) (h1 : 1 ∈ K) :
    (∀ h : ℕ, J t (h+1) ∈ K ∧ J u (h+2) ∈ K) ↔
      ∀ h : ℕ, beta (2*h+4) ∈ K := by
  constructor
  · intro hj h
    have obs : ∀ i, observations t u 16 35 (h+1) 1 i ∈ K := by
      intro i
      refine Fin.addCases (fun k => ?_) (fun k => ?_) i
      · rw [observations, Fin.append_left, show h+1+k.val = h+k.val+1 by omega]
        exact (hj _).1
      · rw [observations, Fin.append_right, show h+1+k.val+1 = h+k.val+2 by omega]
        exact (hj _).2
    have hh := window_member h1 (order_recovery t u P Q hp hq hd he hc h0 (h+1)) obs 0
    simpa only [Fin.val_zero, Nat.add_zero, show 2*(h+1)+2 = 2*h+4 by omega] using hh
  · intro hb h
    constructor
    · apply derivative_member h1 hp
      intro j
      rw [show 2*(h+1+j)+2 = 2*(h+j)+4 by omega]
      exact hb _
    · apply derivative_member h1 hq
      intro j
      rw [show 2*(h+2+j)+2 = 2*(h+j+1)+4 by omega]
      exact hb _

end BetaRecovery
