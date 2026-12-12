module

public import AsymptoticBeta.Translate
public import AsymptoticBeta.Unfold
public import AsymptoticBeta.Collect

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Finset Filter
open scoped Topology
variable {s k a b : ℕ} {Q : Finset ℕ} {c : Table (2*k) s}

def term (W : Weights Q s) (k a b : ℕ) (i : Atom (fractions Q)) :=
  masses (massesAt W) s (normalizingFactor Q) k i *
    ((realBasis k (2*k) a).eval (atom i) * (realBasis k (2*k) b).eval (atom i)) /
    (E (2*k) a * E (2*k) b)

theorem plus_term (hQ : good Q) (W : Weights Q s)
    (hc : Expands (topPoly (fractions Q) s (normalizingFactor Q) (2*k) a b) c)
    (t : ↥(fractions Q)) (l : ℕ) :
    term W k a b (plus k (t,l)) = massesAt W t * (value c (l+t.val):ℝ) := by
  have ht := (fractions_pos hQ _ t.property).1
  have he : ((l+t.val:ℚ):ℝ) = atom (plus k (t,l)) - k := by
    simp only [atom,plus]
    push_cast
    ring
  rw [value_real hc (by intro i;positivity) he,term,masses,tailMass,
    ite_eq_left (show (k:ℤ) ≤ (plus k (t,l)).2 by simp [plus]),show (plus k (t,l)).1 = t from rfl]
  ring

theorem minus_term (hQ : good Q) (W : Weights Q s)
    (hc : Expands (topPoly (fractions Q) s (normalizingFactor Q) (2*k) a b) c)
    (t : ↥(fractions Q)) (l : ℕ) :
    term W k a b (minus (fractions_reflect hQ) k (t,l)) =
      massesAt W t * (value c (-↑(2*k:ℕ)-(l+t.val)):ℝ) := by
  let i := minus (fractions_reflect hQ) k (t,l)
  have ht := (fractions_pos hQ _ t.property).1
  have he : ((-↑(2*k:ℕ)-(l+t.val):ℚ):ℝ) = atom i - k := by
    simp only [i,atom,minus]
    push_cast
    ring
  have hp (j : Pole (2*k)) : -(↑(2*k:ℕ):ℚ)-(l+t.val)+j.val ≠ 0 := by
    have h : (j.val:ℚ) ≤ ↑(2*k:ℕ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    linarith [Nat.cast_nonneg (α := ℚ) l]
  have hi : i.2 < -(k:ℤ) := by unfold i minus;dsimp;omega
  have hv : -massesAt W i.1 = massesAt W t := by
    change -combined W (1-t.val) = combined W t.val
    rw [combined_flip hQ,neg_neg]
  rw [value_real hc hp he,term,masses,tailMass,
    ite_eq_right (show ¬(k:ℤ) ≤ i.2 by omega),ite_eq_left hi,hv]
  ring

theorem sum_term (hQ : good Q) (hcl : ClosedGrid Q) (W : Weights Q s)
    (hc : Expands (topPoly (fractions Q) s (normalizingFactor Q) (2*k) a b) c)
    (hs : Summable (term W k a b)) :
    ∑' i, term W k a b i = ∑ i, (W.w i:ℝ) * rowForm (W.x i) (paired c) := by
  have hz (i : Atom (fractions Q)) (h : -(k:ℤ) ≤ i.2) (h' : i.2 < (k:ℤ)) :
      term W k a b i = 0 := by
    simp [term,masses,tailMass,not_le.mpr h',not_lt.mpr h]
  have h := both_limit (fractions_reflect hQ) k hz hs
  apply tendsto_nhds_unique _ (collect_grid hQ hcl W (paired c))
  refine h.congr' (Eventually.of_forall fun N ↦ ?_)
  unfold partialGrid
  refine sum_congr rfl fun t _ ↦ sum_congr rfl fun l _ ↦ ?_
  rw [plus_term hQ W hc,minus_term hQ W hc,paired_value,Rat.cast_add,mul_add]

end AsymptoticBeta
