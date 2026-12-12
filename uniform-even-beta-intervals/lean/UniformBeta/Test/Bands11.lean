module

public import UniformBeta.Numeric

@[expose] public section
namespace UniformBeta.Numeric

def bands11 : List (Nat × Nat) := [
  (967,1087), (977,1099), (988,1111), (999,1123),
  (1009,1135), (1020,1147), (1031,1159), (1042,1172),
  (1053,1184), (1064,1197), (1076,1210), (1088,1224)]

set_option maxHeartbeats 5000000 in
theorem bands11_pass : passes bands11 = true := by decide +kernel

end UniformBeta.Numeric
