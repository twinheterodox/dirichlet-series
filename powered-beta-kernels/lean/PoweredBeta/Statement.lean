module

public import PoweredBeta.Decay
public import PoweredBeta.SeedNonzero

@[expose] public section

namespace PoweredBeta

/-- The numerator omits the two endpoints ±1601. The row is the rational
constant divided by (2q)!, which has the same nonvanishing condition. -/
def NonzeroSeed (q : ℕ) : Prop :=
  ∃ c : Pole 480 → Fin (35*q) → ℚ,
    Expands (numerator 1 0 ^ q) c ∧ rowConstant (2*q+1) 1 c ≠ 0

theorem nonzeroSeed_iff {q : ℕ} (hq : 0 < q) : NonzeroSeed q ↔ seed hq ≠ 0 := by
  have h : Expands (numerator 1 0 ^ q) (trimmed hq) :=
    (expansion_exists (d := 1) hq (Nat.zero_le 1)).choose_spec
  constructor
  · rintro ⟨c,hc,hs⟩
    rw [hc.unique h] at hs
    exact hs
  · exact fun hs ↦ ⟨trimmed hq, h, hs⟩

end PoweredBeta
