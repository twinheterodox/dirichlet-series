module

/- Adapted from beta-4-22-irrationality, Beta22/Analytic/Cert/SBound.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.Cert.Data
public import Beta38.Analytic.Cert.Tail

@[expose] public section

noncomputable section

namespace Beta38.Analytic.CE

open Real BetaIrr.Interval BetaIrr.Interval.IV
open Beta38.Analytic

def fI (u : ℚ) : IV := ((logF u).add (ofRat (-1))).smul u

lemma mem_fI (u : ℚ) : (fI u).mem (fEnt u) := by
  have := mem_smul u (mem_add (mem_logF u) (mem_ofRat (-1)))
  unfold fEnt fI; push_cast at this; convert this using 2

def sList : List (ℚ × ℕ) := (557 / 1000, 7) :: amultRest

def sFold : List (ℚ × ℕ) → IV
  | [] => ofRat 0
  | p :: ps => ((fI (2 * p.1)).smul p.2).add (sFold ps)

lemma mem_sFold : ∀ L : List (ℚ × ℕ),
    (sFold L).mem ((L.map fun p => (p.2 : ℝ) * fEnt (2 * (p.1 : ℝ))).sum)
  | [] => by simpa [sFold] using mem_ofRat 0
  | p :: ps => by
    have := mem_add (mem_smul (p.2 : ℚ) (mem_fI (2 * p.1))) (mem_sFold ps)
    simp only [sFold, List.map_cons, List.sum_cons]
    push_cast at this ⊢
    exact this

def SI : IV := (sFold sList).sub ((fI 2).smul 5)

lemma Sconst_eq : Sconst = (sList.map fun p => (p.2 : ℝ) * fEnt (2 * (p.1 : ℝ))).sum - 5 * fEnt 2 := by
  simp only [Sconst, Fin.sum_univ_succ, Fin.sum_univ_zero, alpha, profileA, sList, amultRest, List.map,
    List.sum_cons, List.sum_nil]
  norm_num
  ring

lemma mem_SI : SI.mem Sconst := by
  rw [Sconst_eq]
  have := mem_sub (mem_sFold sList) (mem_smul 5 (mem_fI 2))
  push_cast at this
  exact this

lemma SI_hi : SI.hiLe cfgD.Shi = true := by decide +kernel

theorem Sconst_le : Sconst ≤ cfgD.Shi := le_of_hiLe mem_SI SI_hi

end Beta38.Analytic.CE
