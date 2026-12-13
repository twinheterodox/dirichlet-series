module

public import Beta38

@[expose] public section

namespace Beta38

theorem interval38 :
    ∃ j ∈ Finset.Icc 3 19, Irrational
      (∑' m : ℕ, (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) ^ (2 * j)) := oneOfBeta6To38

theorem interval54 :
    ∃ j ∈ Finset.Icc 3 27, Irrational
      (∑' m : ℕ, (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) ^ (2 * j)) := by
  obtain ⟨j, hj, h⟩ := interval38
  exact ⟨j, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans (by decide)⟩, h⟩

end Beta38
