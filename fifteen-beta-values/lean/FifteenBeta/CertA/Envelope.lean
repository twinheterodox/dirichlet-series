module

public import FifteenBeta.Arith.Ep
public import BetaIrrational.I3.CertA.Pointwise

@[expose] public section

namespace BetaIrr.Fifteen.CertA
open Finset

/-- The offset (s,t) represents s*x/96 + t/2. -/
def offset (o : ℤ × ℤ) (x : ℚ) := o.1 * x / 96 + o.2 / 2

def left (b : ℕ × ℕ) : ℤ × ℤ := (b.1, 0)
def right (b : ℕ × ℕ) : ℤ × ℤ := (96 - (b.1 : ℤ), 0)
def N (x y : ℚ) (b : ℕ × ℕ) : ℤ :=
  1 + ⌊y - offset (left b) x⌋ + ⌊offset (right b) x - y⌋
def C (x y : ℚ) : ℤ := ⌊y - offset (-72,-1) x⌋ - ⌊y - offset (168,-1) x⌋
def f (x y : ℚ) : ℤ :=
  2 + (blocks.map fun b => (b.2 : ℤ) * N x y b).sum - 3 * C x y

/-- Only the positive jumps need be tested. -/
def candidates := ((168, -1) : ℤ × ℤ) :: blocks.map left

theorem sum_mono {α : Type} (l : List α) (u v : α → ℤ) (h : ∀ b ∈ l, u b ≤ v b) :
    (l.map u).sum ≤ (l.map v).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih (fun b hb ↦ h b (List.mem_cons_of_mem _ hb)))

lemma f_shift (x y : ℚ) (k : ℤ) : f x (y+k) = f x y := by
  have hN (b : ℕ × ℕ) : N x (y+k) b = N x y b := by
    rw [N, N, add_sub_right_comm, ← sub_sub, Int.floor_add_intCast, Int.floor_sub_intCast]
    ring
  simp only [f,C,hN,add_sub_right_comm y (k:ℚ), Int.floor_add_intCast]
  ring

/-- Round down to the last positive jump. At a fixed x the negative jumps
can only lower the value as y increases from that point. -/
theorem reduce_to_jump (x y : ℚ) (hy : 0 ≤ y) (hx : y+1 ≤ x) :
    ∃ o ∈ candidates, 1 ≤ ⌊offset o x⌋ + ⌊x - offset o x⌋ ∧ f x y ≤ f x (offset o x) := by
  let z (o : ℤ × ℤ) := offset o x + (⌊y - offset o x⌋ : ℚ)
  have h0 : ((0,0) : ℤ × ℤ) ∈ candidates := by decide
  have hh : candidates.toFinset.Nonempty := ⟨_,List.mem_toFinset.mpr h0⟩
  obtain ⟨o,ho,hm⟩ := exists_max_image candidates.toFinset z hh
  have hlo : 0 ≤ z o := by
    refine le_trans ?_ (hm _ (List.mem_toFinset.mpr h0))
    simpa [z,offset] using (Int.floor_nonneg.mpr hy)
  have hhi : z o ≤ y := by unfold z; linarith [Int.floor_le (y - offset o x)]
  refine ⟨o,List.mem_toFinset.mp ho,?_,?_⟩
  · have h1 : -⌊y - offset o x⌋ ≤ ⌊offset o x⌋ := by
      apply Int.le_floor.mpr; push_cast; unfold z at hlo; linarith
    have h2 : ⌊y - offset o x⌋ + 1 ≤ ⌊x-offset o x⌋ := by
      apply Int.le_floor.mpr; push_cast; unfold z at hhi; linarith
    omega
  have hf (a : ℤ × ℤ) (ha : a ∈ candidates) :
      ⌊y-offset a x⌋ ≤ ⌊z o-offset a x⌋ := by
    have he := hm a (List.mem_toFinset.mpr ha)
    apply Int.le_floor.mpr
    change offset a x + _ ≤ z o at he
    linarith
  have hs := sum_mono blocks (fun b => (b.2 : ℤ) * N x y b)
    (fun b => (b.2 : ℤ) * N x (z o) b) (fun b hb => by
      unfold N
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact add_le_add (add_le_add_right (hf _ (List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨b,hb,rfl⟩))) _) (Int.floor_le_floor (by linarith)))
  have hc : C x (z o) ≤ C x y :=
    sub_le_sub (Int.floor_le_floor (by linarith)) (hf _ (List.mem_cons_self ..))
  have ht : f x y ≤ f x (z o) := by unfold f; omega
  exact ht.trans_eq (f_shift x (offset o x) _)

end BetaIrr.Fifteen.CertA
