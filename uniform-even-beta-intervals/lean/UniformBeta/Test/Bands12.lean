module

public import UniformBeta.Numeric

@[expose] public section
namespace UniformBeta.Numeric

def bands12 : List (Nat × Nat) := [
  (1100,1237), (1112,1251), (1124,1264), (1136,1278),
  (1149,1292), (1161,1306), (1174,1320), (1187,1335),
  (1200,1350), (1214,1365), (1227,1380), (1240,1395)]

set_option maxHeartbeats 5000000 in
theorem bands12_pass : passes bands12 = true := by decide +kernel

end UniformBeta.Numeric
