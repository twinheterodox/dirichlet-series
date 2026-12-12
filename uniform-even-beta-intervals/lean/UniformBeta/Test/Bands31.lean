module

public import UniformBeta.Numeric

@[expose] public section
namespace UniformBeta.Numeric

def bands31 : List (Nat × Nat) := [
  (14396,16195), (14563,16383), (14732,16573), (14903,16765),
  (15074,16958), (15249,17155), (15426,17354), (15605,17555),
  (15786,17759), (15969,17965), (16155,18174), (16342,18384)]

set_option maxHeartbeats 5000000 in
theorem bands31_pass : passes bands31 = true := by decide +kernel

end UniformBeta.Numeric
