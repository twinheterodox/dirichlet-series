module

public import AsymptoticBeta.Fractions

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Finset

def point (q l : ℕ) : ℚ := (2*(l:ℚ)+1) / q

theorem half_even {q : ℕ} (hq : 4 ∣ q) : Even (q/2) := by
  exact Nat.even_iff.mpr (by omega)

theorem half_double {q : ℕ} (hq : 4 ∣ q) : 2*(q/2) = q := by omega

theorem point_shift {q : ℕ} (hp : 0 < q) (hq : 4 ∣ q) (i j : ℕ) :
    point q (i*(q/2)+j) = (i:ℚ) + point q j := by
  have ht : 2*(↑(q/2:ℕ):ℚ) = q := by exact_mod_cast half_double hq
  unfold point
  push_cast
  field_simp
  ring_nf
  linarith [congrArg (fun x : ℚ ↦ x*(i:ℚ)) ht]

theorem point_reflect {q j : ℕ} (hp : 0 < q) (hq : 4 ∣ q) (hj : j < q/2) :
    point q (q/2-1-j) = 1 - point q j := by
  have ht : 2*(↑(q/2:ℕ):ℚ) = q := by exact_mod_cast half_double hq
  unfold point
  rw [Nat.cast_sub (by omega : j ≤ q/2-1),Nat.cast_sub (by omega : 1 ≤ q/2),Nat.cast_one]
  field_simp
  linarith

theorem point_mem {Q : Finset ℕ} (hQ : good Q) (hc : ClosedGrid Q)
    {q j : ℕ} (hq : q ∈ Q) (hj : j < q/2) : point q j ∈ fractions Q := by
  have h := fractions_of_odd hQ hc hq (show 2*j+1 < q by omega) (show Odd (2*j+1) from ⟨j,rfl⟩)
  simpa only [point,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using h

theorem point_decomp {Q : Finset ℕ} (hQ : good Q) (hc : ClosedGrid Q)
    {q i l : ℕ} (hq : q ∈ Q) (hl : l < i*(q/2)) :
    ∃ t ∈ fractions Q, ∃ r < i, point q l = (r:ℚ)+t := by
  obtain ⟨hp,hd⟩ := hQ q hq
  have hm : 0 < q/2 := by omega
  refine ⟨point q (l%(q/2)),point_mem hQ hc hq (Nat.mod_lt _ hm),
    l/(q/2),(Nat.div_lt_iff_lt_mul hm).mpr hl,?_⟩
  rw [← point_shift hp hd, Nat.div_add_mod' l (q/2)]

end AsymptoticBeta
