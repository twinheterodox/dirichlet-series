module

public import UniformBeta.Numeric

@[expose] public section
namespace UniformBeta.Numeric

def bands8 : List (Nat × Nat) := [
  (665,748), (672,756), (679,763), (686,771),
  (693,779), (700,787), (707,795), (714,803),
  (722,812), (730,821), (738,830), (746,839)]

set_option maxHeartbeats 5000000 in
theorem bands8_pass : passes bands8 = true := by decide +kernel

end UniformBeta.Numeric
