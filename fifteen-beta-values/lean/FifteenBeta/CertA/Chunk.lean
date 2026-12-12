module

public import FifteenBeta.CertA.Cells

@[expose] public section

namespace BetaIrr.Fifteen.CertA

def Chunk (a b : Point) (u : ℤ) := ∃ cs : List Cell, checks b a u cs = true

theorem Chunk.join {a b c : Point} {u v : ℤ} (hl : Chunk a b u) (hr : Chunk b c v) :
    Chunk a c (u+v) := by
  obtain ⟨l,hl⟩ := hl
  obtain ⟨r,hr⟩ := hr
  refine ⟨l ++ r, ?_⟩
  induction l generalizing a u with
  | nil =>
    simp only [checks, Bool.and_eq_true, decide_eq_true_eq] at hl
    rw [hl.1, hl.2, zero_add, List.nil_append]
    exact hr
  | cons d l ih =>
    rw [checks, Bool.and_eq_true] at hl
    rw [List.cons_append, checks, Bool.and_eq_true, add_sub_right_comm]
    exact ⟨hl.1, ih hl.2⟩

end BetaIrr.Fifteen.CertA
