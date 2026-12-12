module

public import FifteenBeta.Kernel
public import PoweredBeta.PrimeLaw

@[expose] public section
namespace FifteenBeta.Seed
open PoweredBeta hiding widths numerator filler
open Finset PowerSeries BetaCommon
noncomputable section

set_option maxRecDepth 8192

def inner : List ℕ := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30]

abbrev P : ℕ := 61

def bonus (i : ℕ) : ℕ := if (i+41)%P < 57 then 1 else 0
instance prime : Fact P.Prime := ⟨by decide⟩

def hits (i k : ℕ) :=
  (if i % P < k then 1 else 0) + (if (96-i) % P < k then 1 else 0 : ℕ)

def peak (i : ℕ) : Prop := i = 77 ∨ i = 78 ∨ i = 79 ∨ i = 80
instance (i : ℕ) : Decidable (peak i) := by unfold peak; infer_instance

set_option maxHeartbeats 2000000 in
theorem hits_bound (i : Pole 96) (hi : i.val ≤ 35 ∨ 61 ≤ i.val) :
    25 ≤ 3 * bonus i.val + ∑ k ∈ widths, hits i.val k ∧
    (3 * bonus i.val + (∑ k ∈ widths, hits i.val k) = 25 → i.val ≤ 30 ∨ peak i.val) := by
  rw [show widths = inner.toFinset by decide, List.sum_toFinset _ (show inner.Nodup by decide)]
  exact (show ∀ a : Fin 97, a.val ≤ 35 ∨ 61 ≤ a.val →
    25 ≤ 3 * bonus a.val + (inner.map (hits a.val)).sum ∧
    (3 * bonus a.val + (inner.map (hits a.val)).sum = 25 → a.val ≤ 30 ∨ peak a.val) by decide +kernel) i hi

theorem progression_hit (v s : ℤ) (a n : ℕ) (h : (P:ℤ) ∣ v+s*(a%P:ℕ)) :
    DivSeries P (if a%P < n then 1 else 0) (∏ j ∈ range n, lin P (v+s*j)) := by
  split
  · next ha =>
    rw [← mul_prod_erase _ _ (mem_range.mpr ha)]
    exact (lin_div h).mul (DivSeries.zero (Integral.prod _ _ fun j _ ↦ lin_integral _))
  exact DivSeries.zero (Integral.prod _ _ fun j _ ↦ lin_integral _)

theorem fill (i : Pole 96) :
    DivSeries P (∑ k ∈ widths, hits i.val k) (localMap P i.val (filler 1)) := by
  rw [filler, map_prod]
  apply DivSeries.prod
  intro k _
  simp only [mul_one, Nat.cast_one, map_prod]
  have hx (j : ℕ) : localMap P i.val (pair 96 (96-2*(j:ℚ))) =
      lin P (-2*(i.val:ℤ) + 2*j) * lin P (2*(96-(i.val:ℤ)) + -2*j) := by
    have h := map_pair P i.val 96 (96-2*(j:ℤ))
    push_cast at h
    rw [h]
    congr 2 <;> ring
  simp only [hx, prod_mul_distrib, hits]
  apply DivSeries.mul
  · apply progression_hit
    exact ⟨-2*((i.val/P:ℕ):ℤ), by unfold P; push_cast; omega⟩
  · apply progression_hit
    exact ⟨2*(((96-i.val)/P:ℕ):ℤ), by unfold P; push_cast; omega⟩

theorem zero_run (i : Pole 96) :
    DivSeries P (3 + bonus i.val) (localMap P i.val
      (∏ j ∈ range 120, pair 96 (2*(j:ℚ)+1))) := by
  let f (j : ℕ) := lin P (-143 - 2*(i.val:ℤ) + 2*j)
  have he : localMap P i.val (∏ j ∈ range 120, pair 96 (2*(j:ℚ)+1)) =
      ∏ j ∈ range 240, f j := by
    rw [map_prod, show 240 = 120+120 from rfl, prod_range_add]
    have hh (j : ℕ) (hj : j ∈ range 120) :
        localMap P i.val (pair 96 (2*(j:ℚ)+1)) = f (119-j) * f (120+j) := by
      have h := map_pair P i.val 96 (2*(j:ℤ)+1)
      push_cast at h
      rw [h]; unfold f
      have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [Nat.cast_sub (by omega : j ≤ 119)]
      push_cast; congr 2 <;> ring
    rw [prod_congr rfl hh, prod_mul_distrib]
    apply congrArg (fun a ↦ a * ∏ j ∈ range 120, f (120+j))
    refine prod_bij (fun j _ ↦ 119-j) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · simp only [mem_range]; intros; omega
    · simp only [mem_range]; intros; omega
    · intro j hj
      rw [mem_range] at hj
      exact ⟨119-j, mem_range.mpr (by omega), by omega⟩
  rw [he, show 240 = 3*P+57 from rfl, prod_range_add]
  have hs : ((2:ℤ):ZMod P) ≠ 0 := by decide
  apply (progression_div (-143 - 2*(i.val:ℤ)) 2 hs 3).mul
  have he (j : ℕ) : f (3*P+j) = lin P ((-143 - 2*(i.val:ℤ) + 2*(3*P:ℕ)) + 2*j) := by
    unfold f; push_cast; congr 1; ring
  simp only [he,bonus]
  apply progression_hit
  exact ⟨5-2*(((i.val+41)/P:ℕ):ℤ), by unfold P; push_cast; omega⟩

theorem seed_num (i : Pole 96) :
    DivSeries P ((3 + bonus i.val)*3 + ∑ k ∈ widths, hits i.val k) (localMap P i.val (numerator 1 0)) := by
  have h : localMap P i.val (Polynomial.X + Polynomial.C ((96:ℕ):ℚ)) =
      lin P (96-2*(i.val:ℤ)) := by simpa using map_linear P i.val 96 0
  rw [numerator, map_mul, map_mul, map_pow]
  simp only [mul_one, add_zero, h]
  have hu := ((DivSeries.zero (lin_integral (p := P) (96-2*(i.val:ℤ)))).mul ((zero_run i).pow 3)).mul (fill i)
  rw [Nat.zero_add] at hu
  exact hu

set_option maxHeartbeats 1200000 in
theorem seed_den (i : Pole 96) (S : ℕ) :
    ∃ k ≤ S, (k ≠ 0 → i.val ≤ 35 ∨ 61 ≤ i.val) ∧
      Regular P k (localMap P i.val (otherPoleFactors polePoint S i)) := by
  let e (j : Pole 96) := if i.val%P = j.val%P then 1 else 0
  let s := (univ.erase i).filter fun j ↦ i.val%P = j.val%P
  have he : ∑ j ∈ univ.erase i, e j = s.card := by unfold e; rw [sum_boole, Nat.cast_id]
  have hm (j : Pole 96) (hj : j ∈ s) :
      j.val = i.val+61 ∨ i.val = j.val+61 := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hj
    have hh : j.val ≠ i.val := fun h ↦ (mem_erase.mp h1).1 (Fin.ext h)
    unfold P at h2
    omega
  refine ⟨(∑ j ∈ univ.erase i, e j)*S, ?_, ?_, ?_⟩
  · rw [he]
    have hc : s.card ≤ 1 := card_le_one.mpr fun j hj l hl ↦
      Fin.ext (by have := hm j hj; have := hm l hl; omega)
    exact (Nat.mul_le_mul_right S hc).trans_eq (one_mul S)
  · rw [he]; intro ht
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < s.card by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at ht)
    have := hm j hj; omega
  · rw [otherPoleFactors, map_prod, sum_mul]
    apply Regular.prod
    intro j hj
    rw [poleFactor,map_pow,local_pole]
    exact (Regular.difference (p := P) (by decide) (by unfold P; omega) (by unfold P; omega)
      (fun h ↦ (mem_erase.mp hj).1 (Fin.ext h))).pow S
end
end FifteenBeta.Seed
