module

public import EvenBetaCounts.Reduction
public import EvenBetaCounts.SharpParameters

@[expose] public section

namespace EvenBetaCounts

/-- Construction obligation for the criterion, used as a hypothesis here. -/
def FormsConstruction : Prop :=
  ∀ {B s r : ℕ} {u : ℝ}, 0 < B → Even s → 3 ≤ r → 0 < u →
    (2*r+4)*totientSum B < s+1 → saddleTest B r (s+1) u < 1 →
    rateTest B r (s+1) u < 1 → Nonempty (CountForms s (B-1))

theorem count_of_parameter_tests (build : FormsConstruction)
    {B s r : ℕ} {u : ℝ} (hB : 0 < B) (hs : Even s) (hr : 3 ≤ r) (hu : 0 < u)
    (hdeg : (2*r+4)*totientSum B < s+1) (hf : saddleTest B r (s+1) u < 1)
    (hU : rateTest B r (s+1) u < 1) : B ≤ irrationalCount s := by
  obtain ⟨f⟩ := build hB hs hr hu hdeg hf hU
  have hBD := self_le_totientSum B
  have hL : 2 ≤ 2*r+4 := by omega
  have h₂ := (Nat.mul_le_mul_left 2 hBD).trans (Nat.mul_le_mul_right (totientSum B) hL)
  have hcut : B-1 ≤ s/2 := by omega
  simpa only [Nat.sub_add_cancel hB] using count_of_countForms hcut f

theorem family_of_formsConstruction (build : FormsConstruction) {B : ℕ} (hB : 0 < B) :
    B ≤ irrationalCount (countEndpoint B) := by
  obtain ⟨hdeg, hf, hU⟩ := uniform_parameter_bounds hB
  exact count_of_parameter_tests build hB (countEndpoint_even B) (r := 7) (by decide)
    (by norm_num : (0 : ℝ) < 1/50) hdeg hf hU

theorem sharper_of_formsConstruction (build : FormsConstruction) {entry : ℕ × ℕ}
    (h : entry ∈ sharperEndpoints) : entry.1 ≤ irrationalCount entry.2 := by
  obtain ⟨hB, hs, r, u, hr, hu, hdeg, hf, hU⟩ := SharpParameters.sharper_parameter_bounds h
  exact count_of_parameter_tests build hB hs hr hu hdeg hf hU

theorem unrounded_of_formsConstruction (build : FormsConstruction) {s : ℕ}
    (hs : 42170 ≤ s) (he : Even s) : countBound s ≤ (irrationalCount s : ℝ) :=
  unrounded_count_of_family (fun _ hB ↦ family_of_formsConstruction build hB) hs he

theorem rounded_of_formsConstruction (build : FormsConstruction) {s : ℕ}
    (hs : 160 ≤ s) (he : Even s) : ⌊countBound s⌋₊ ≤ irrationalCount s :=
  rounded_count_of_endpoints (fun _ hB ↦ family_of_formsConstruction build hB)
    (fun _ h ↦ sharper_of_formsConstruction build h) hs he

end EvenBetaCounts
