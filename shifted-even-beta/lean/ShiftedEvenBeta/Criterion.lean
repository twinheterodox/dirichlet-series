module

public import ShiftedEvenBeta.Normalizer

@[expose] public section

namespace ShiftedEvenBeta

/-- The remaining construction task, specialized to r = 2.
The inputs certify the pole order, the saddle location and the decay rate. -/
def FormsConstruction : Prop :=
  ∀ {m B a : ℕ} {u e : ℝ}, Odd m → 0 < B → Even a → 5 * (m * oddTotientSum B) < a →
    0 < u → Real.exp 1 < e → saddle m B a u < 1 →
    rate m B a (normalizer B) e u < 1 → Nonempty (ShiftedForms m (a + m - 1) (B - 1))

theorem count_of_tests (build : FormsConstruction) {m B a : ℕ} {u e : ℝ}
    (hm : Odd m) (hB : 0 < B) (ha : Even a)
    (hdeg : 5 * (m * oddTotientSum B) < a) (hu : 0 < u)
    (he : Real.exp 1 < e) (hf : saddle m B a u < 1)
    (hU : rate m B a (normalizer B) e u < 1) :
    B ≤ irrationalCount m (a + m - 1) := by
  obtain ⟨f⟩ := build hm hB ha hdeg hu he hf hU
  have hb : B ≤ m * oddTotientSum B := (count_le_grid B).trans
    (Nat.le_mul_of_pos_left _ hm.pos)
  have hs : m + 2 * (B-1) ≤ a + m - 1 := by omega
  simpa only [Nat.sub_add_cancel hB] using count_of_forms hs f

theorem uniform_of_construction (build : FormsConstruction)
    {m B : ℕ} (hm : Odd m) (hB : 0 < B) :
    B ≤ irrationalCount m (multiplier B * m - 1) := by
  have hdeg : 5 * (m * oddTotientSum B) < uniformOrder m B := by
    have h := Nat.mul_pos hm.pos (hB.trans_le (count_le_grid B))
    have := uniformOrder_ge m B
    omega
  rw [← uniform_endpoint]
  exact count_of_tests build hm hB (uniformOrder_even m B) hdeg
    (by norm_num : (0 : ℝ) < 1/100) exp_upper (uniform_saddle hm hB) (uniform_rate_lt_one hm hB)

theorem one_of_construction (build : FormsConstruction) {m : ℕ} (hm : Odd m) :
    1 ≤ irrationalCount m (19 * m - 1) :=
  one_of_interval (uniform_of_construction build hm (by decide : 0 < 1))

end ShiftedEvenBeta
