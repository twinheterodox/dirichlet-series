module
public import Counts.Window
public import Counts.Reciprocals
public import Counts.Mass
@[expose] public section
noncomputable section
namespace Counts
open Finset
open scoped Classical

open Real

def good (W n : ℕ) := ∀ j ≤ W, largeRows (n+j) W
def witnessPrime (X j u q p n : ℕ) := n + j = u*q*p ∧ log X ≤ 4*log p
def viaPrime (X j u q n : ℕ) :=
  ∃ p ∈ Nat.primesLE (3*X / (u*q)), witnessPrime X j u q p n

private theorem factor_pair {m : ℕ} {J : Face} (hj : J ∈ queries m) :
    ∃ p q : ℕ, (p = 1 ∨ p.Prime) ∧ (q = 1 ∨ q.Prime) ∧ q ≤ p ∧ factor J = q*p := by
  obtain ⟨hs, hc⟩ := mem_queries.mp hj
  have hp : ∀ p ∈ J, Nat.Prime p := fun _ h ↦ (Nat.mem_primeFactors.mp (hs h)).1
  rcases (by omega : #J = 0 ∨ #J = 1 ∨ #J = 2) with e | e | e
  · rw [card_eq_zero.mp e]
    exact ⟨1,1,by simp [factor]⟩
  · obtain ⟨p, rfl⟩ := card_eq_one.mp e
    have h := hp p (by simp)
    exact ⟨p,1,.inr h,.inl rfl,h.pos,by simp [factor]⟩
  · obtain ⟨p, q, he, rfl⟩ := card_eq_two.mp e
    have h := hp p (by simp)
    have h' := hp q (by simp)
    rcases le_total p q with hl | hl
    · exact ⟨q,p,.inr h',.inr h,hl,by simp [factor, he]⟩
    · exact ⟨p,q,.inr h,.inr h',hl,by simp [factor, he, mul_comm]⟩

private theorem log_large {u q p X : ℕ} (hu : 0 < u) (hq : 0 < q)
    (hle : q ≤ p) (hx : 0 < X) (hsmall : u^2 ≤ X) (hbig : X < u*q*p) :
    log X ≤ 4 * log p := by
  have hp := hq.trans_le hle
  have h1 := Real.log_le_log (by positivity : 0 < (u:ℝ)^2)
    (show (u:ℝ)^2 ≤ X by exact_mod_cast hsmall)
  have h2 := Real.log_le_log (by positivity : 0 < (X:ℝ))
    (show (X:ℝ) ≤ (u:ℝ)*q*p by exact_mod_cast hbig.le)
  have h3 := Real.log_le_log (by positivity : 0 < (q:ℝ))
    (show (q:ℝ) ≤ p by exact_mod_cast hle)
  rw [Real.log_pow, Nat.cast_ofNat] at h1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
    (by positivity)] at h2
  linarith

theorem bad_rep {X W n : ℕ} (hx : 0 < X) (hw : W ≤ X) (hw' : (W^2)^2 ≤ X)
    (hn : n ∈ Ioc X (2*X)) (h : ¬good W n) :
    ∃ j ∈ range (W+1), ∃ u ∈ Icc 1 (W^2), ∃ q ∈ singles (3*X), viaPrime X j u q n := by
  unfold good largeRows at h
  push Not at h
  obtain ⟨j, hj, J, hJ, hsmall⟩ := h
  obtain ⟨hn1, hn2⟩ := mem_Ioc.mp hn
  obtain ⟨p,q,hp,hq,hle,he⟩ := factor_pair hJ
  let u := row (n+j) J
  have hu : 0 < u := row_pos (by omega) (mem_queries.mp hJ).1
  have eq : n+j = u*q*p := by
    rw [mul_assoc, ← he]
    exact (Nat.div_mul_cancel (factor_dvd (mem_queries.mp hJ).1)).symm
  have hq' : 0 < q := hq.elim (by omega) Nat.Prime.pos
  have hqle : q ≤ 3*X := by
    have hdiv : q ∣ n+j := eq.symm ▸ dvd_mul_of_dvd_left (dvd_mul_left q u) p
    exact (Nat.le_of_dvd (by omega) hdiv).trans (by omega)
  have hu' : u^2 ≤ X := (Nat.pow_le_pow_left hsmall 2).trans hw'
  have hpr : p.Prime := by
    apply hp.resolve_left
    intro e
    have e' : q = 1 := by omega
    rw [e, e', mul_one, mul_one] at eq
    nlinarith
  refine ⟨j, mem_range.mpr (by omega), u, mem_Icc.mpr ⟨hu,hsmall⟩, q,
    mem_singles.mpr (hq.imp_right (fun h ↦ ⟨hqle, h⟩)), p, Nat.mem_primesLE.mpr ⟨?_, hpr⟩,
    eq, log_large hu hq' hle hx hu' (by omega)⟩
  rw [Nat.le_div_iff_mul_le (by positivity), mul_comm, ← eq]
  omega

end Counts
