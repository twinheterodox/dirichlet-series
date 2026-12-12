module

public import UniformBeta.Numeric

@[expose] public section
namespace UniformBeta.Numeric

def bands1 : List (Nat × Nat) := [
  (299,336), (301,338), (303,340), (305,343),
  (308,346), (311,349), (313,352), (316,355),
  (319,358), (321,361), (324,364), (327,367)]

set_option maxHeartbeats 5000000 in
theorem bands1_pass : passes bands1 = true := by decide +kernel

end UniformBeta.Numeric
