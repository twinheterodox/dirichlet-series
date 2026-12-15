module

public import AsymptoticBeta.Finish
public import PeriodicDirichlet.Leading
public import PeriodicDirichlet.Collect
public import PeriodicDirichlet.SideBound
public import PeriodicDirichlet.Eliminate

@[expose] public section
noncomputable section
namespace PeriodicDirichlet
open AsymptoticBeta Finset Filter
open scoped Topology
variable {D δ s k a b : ℕ} [NeZero D] {f : ZMod D → ℚ} {Q U : Finset ℕ} {c : Table (2*k) s}

def gridTerm (U : Finset ℕ) (W : Coeffs Q f δ s) (k a b : ℕ) (i : Atom (fractions U)) :=
  sideMasses (sides U W) s (normalizingFactor U) k i *
    ((realBasis k (2*k) a).eval (atom i) * (realBasis k (2*k) b).eval (atom i)) /
    (E (2*k) a * E (2*k) b)

omit [NeZero D] in
theorem plus_term (H : Family Q U f) (W : Coeffs Q f δ s)
    (hc : Expands (topPoly (fractions U) s (normalizingFactor U) (2*k) a b) c)
    (t : ↥(fractions U)) (l : ℕ) :
    gridTerm U W k a b (plus k (t,l)) = aggregate W t.val * (value c (l+t.val):ℝ) := by
  have ht := (H.pos _ t.property).1
  have he : ((l+t.val:ℚ):ℝ) = atom (plus k (t,l)) - k := by
    simp only [atom,plus]
    push_cast
    ring
  rw [value_real hc (by intro i;positivity) he,gridTerm,sideMasses,sideMass,
    ite_eq_left (show (k:ℤ) ≤ (plus k (t,l)).2 by simp [plus]),show (plus k (t,l)).1 = t from rfl,sides]
  ring

omit [NeZero D] in
theorem minus_term (H : Family Q U f) (W : Coeffs Q f δ s)
    (hc : Expands (topPoly (fractions U) s (normalizingFactor U) (2*k) a b) c)
    (t : ↥(fractions U)) (l : ℕ) :
    gridTerm U W k a b (minus H.reflect k (t,l)) =
      (-1:ℝ)^δ * aggregate W t.val * (value c (-↑(2*k:ℕ)-(l+t.val)):ℝ) := by
  let i := minus H.reflect k (t,l)
  have ht := (H.pos _ t.property).1
  have he : ((-↑(2*k:ℕ)-(l+t.val):ℚ):ℝ) = atom i - k := by
    simp only [i,atom,minus]
    push_cast
    ring
  have hp (j : Pole (2*k)) : -(↑(2*k:ℕ):ℚ)-(l+t.val)+j.val ≠ 0 := by
    have h : (j.val:ℚ) ≤ ↑(2*k:ℕ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    linarith [Nat.cast_nonneg (α := ℚ) l]
  have hi : i.2 < -(k:ℤ) := by unfold i minus;dsimp;omega
  have hv : (sides U W i.1).2 = (-1:ℝ)^δ * aggregate W t.val := by
    change (-1:ℝ)^δ * aggregate W (1-(1-t.val)) = _
    rw [sub_sub_cancel]
  rw [value_real hc hp he,gridTerm,sideMasses,sideMass,
    ite_eq_right (show ¬(k:ℤ) ≤ i.2 by omega),ite_eq_left hi,hv]
  ring

theorem sum_term (H : Family Q U f) (W : Coeffs Q f δ s)
    (hc : Expands (topPoly (fractions U) s (normalizingFactor U) (2*k) a b) c)
    (hs : Summable (gridTerm U W k a b))
    (hh : ∀ j, ord j = 1 → ∑ i, symPair δ c i j = 0) :
    ∑' i, gridTerm U W k a b i = ∑ i, (W.w i:ℝ) * linearForm f (W.x i) (symPair δ c) := by
  have hz (i : Atom (fractions U)) (h : -(k:ℤ) ≤ i.2) (h' : i.2 < (k:ℤ)) :
      gridTerm U W k a b i = 0 := by
    simp [gridTerm,sideMasses,sideMass,not_le.mpr h',not_lt.mpr h]
  have h := both_limit H.reflect k hz hs
  apply tendsto_nhds_unique _ (PeriodicDirichlet.collect H W (symPair δ c) hh)
  refine h.congr' (Eventually.of_forall fun N ↦ ?_)
  unfold gridPrefix
  refine sum_congr rfl fun t _ ↦ sum_congr rfl fun l _ ↦ ?_
  rw [PeriodicDirichlet.plus_term H W hc,PeriodicDirichlet.minus_term H W hc,symPair_value,
    Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_neg,Rat.cast_one]
  ring

end PeriodicDirichlet
