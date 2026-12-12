module

public import UniformBeta.Numeric

@[expose] public section
namespace UniformBeta.Numeric

def bands24 : List (Nat × Nat) := [
  (5488,6174), (5551,6244), (5614,6315), (5678,6387),
  (5743,6460), (5809,6535), (5876,6610), (5944,6687),
  (6013,6764), (6082,6842), (6152,6921), (6223,7000)]

set_option maxHeartbeats 5000000 in
theorem bands24_pass : passes bands24 = true := by decide +kernel

end UniformBeta.Numeric
