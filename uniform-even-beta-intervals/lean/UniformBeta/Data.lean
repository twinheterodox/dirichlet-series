module

public import UniformBeta.Weights

@[expose] public section
namespace UniformBeta.Numeric
open PowerSeries FifteenBeta.IntervalSeed

set_option maxHeartbeats 1500000

theorem weight69 : validRow 69 28 66 := valid_from_codes factors69 (by decide +kernel)
theorem weight70 : validRow 70 27 30 := valid_from_codes factors70 (by decide +kernel)
theorem weight71 : validRow 71 26 46 := valid_from_codes factors71 (by decide +kernel)
theorem weight72 : validRow 72 25 17 := valid_from_codes factors72 (by decide +kernel)
theorem weight73 : validRow 73 24 39 := valid_from_codes factors73 (by decide +kernel)
theorem weight74 : validRow 74 23 43 := valid_from_codes factors74 (by decide +kernel)
theorem weight75 : validRow 75 22 39 := valid_from_codes factors75 (by decide +kernel)
theorem weight76 : validRow 76 21 12 := valid_from_codes factors76 (by decide +kernel)
theorem weight77 : validRow 77 20 52 := valid_from_codes factors77 (by decide +kernel)
theorem weight78 : validRow 78 19 60 := valid_from_codes factors78 (by decide +kernel)
theorem weight79 : validRow 79 18 25 := valid_from_codes factors79 (by decide +kernel)
theorem weight80 : validRow 80 17 24 := valid_from_codes factors80 (by decide +kernel)
theorem weight81 : validRow 81 16 43 := valid_from_codes factors81 (by decide +kernel)
theorem weight82 : validRow 82 15 43 := valid_from_codes factors82 (by decide +kernel)
theorem weight83 : validRow 83 14 24 := valid_from_codes factors83 (by decide +kernel)
theorem weight84 : validRow 84 13 25 := valid_from_codes factors84 (by decide +kernel)
theorem weight85 : validRow 85 12 60 := valid_from_codes factors85 (by decide +kernel)
theorem weight86 : validRow 86 11 52 := valid_from_codes factors86 (by decide +kernel)
theorem weight87 : validRow 87 10 12 := valid_from_codes factors87 (by decide +kernel)
theorem weight88 : validRow 88 9 39 := valid_from_codes factors88 (by decide +kernel)
theorem weight89 : validRow 89 8 43 := valid_from_codes factors89 (by decide +kernel)
theorem weight90 : validRow 90 7 39 := valid_from_codes factors90 (by decide +kernel)
theorem weight91 : validRow 91 6 17 := valid_from_codes factors91 (by decide +kernel)
theorem weight92 : validRow 92 5 46 := valid_from_codes factors92 (by decide +kernel)
theorem weight93 : validRow 93 4 30 := valid_from_codes factors93 (by decide +kernel)
theorem weight94 : validRow 94 3 66 := valid_from_codes factors94 (by decide +kernel)
theorem weight95 : validRow 95 2 1 := valid_from_codes factors95 (by decide +kernel)

theorem peak_properties (i : PoweredBeta.Pole 96) (hi : i ∈ peaks) : properties i.val := by
  have hp := (peak_mem i).mp hi
  unfold peak at hp
  generalize i.val = n at hp ⊢
  obtain ⟨hl,hu⟩ := hp
  interval_cases n
  · exact weight68.1
  · exact weight69.1
  · exact weight70.1
  · exact weight71.1
  · exact weight72.1
  · exact weight73.1
  · exact weight74.1
  · exact weight75.1
  · exact weight76.1
  · exact weight77.1
  · exact weight78.1
  · exact weight79.1
  · exact weight80.1
  · exact weight81.1
  · exact weight82.1
  · exact weight83.1
  · exact weight84.1
  · exact weight85.1
  · exact weight86.1
  · exact weight87.1
  · exact weight88.1
  · exact weight89.1
  · exact weight90.1
  · exact weight91.1
  · exact weight92.1
  · exact weight93.1
  · exact weight94.1
  · exact weight95.1

end UniformBeta.Numeric
