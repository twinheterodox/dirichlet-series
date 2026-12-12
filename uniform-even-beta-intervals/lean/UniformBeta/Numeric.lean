module

@[expose] public section
noncomputable section
namespace UniformBeta.Numeric

/-- Base for the coefficient blocks in a product of four small powers. -/
def B : Nat := 2^1792

def digit (y n : Nat) := (y >>> (1792*n)) % B % 67

def low (n x z t h : Nat) : Nat :=
  let y := h * (1+66*B)^(x%67) * (1+B)^(z%67) * (64+B)^(z%67) * (65+B)^(t%67)
  digit y n + B * (digit y (n+67) + B * (digit y (n+134) + B * digit y (n+201)))

/-- Keep only the coefficients in the required residue class, then repeat. -/
def iterate (g : Nat → Nat → Nat → Nat → Nat → Nat) (v k : Nat) : Nat → Nat → Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat)
    (fun _ _ _ _ h => h % v % 67)
    (fun _ step n x z t h => step (n/67) (x/67) (z/67) (t/67) (g (n%67) x z t h)) k

theorem iterate_next (g : Nat → Nat → Nat → Nat → Nat → Nat) (v k n x z t h : Nat) :
    iterate g v (k+1) n x z t h =
      iterate g v k (n/67) (x/67) (z/67) (t/67) (g (n%67) x z t h) := rfl

abbrev packed := iterate low B

theorem packed_next (k n x z t h : Nat) :
    packed (k+1) n x z t h =
      packed k (n/67) (x/67) (z/67) (t/67) (low (n%67) x z t h) :=
  iterate_next low B k n x z t h

def row (a r b u : Nat) : Nat :=
  ((if b%2 == 1 then 34 else 33) * (67-u)^(a%66) *
    packed 4 (b*a-1) (3*a-2*r-1) (3*a) (67^4 - (31-b)*a) 1) % 67

def weights : List (Nat × Nat) := [
(29,1), (28,66), (27,30), (26,46), (25,17), (24,39), (23,43), (22,39), (21,12), (20,52), (19,60), (18,25), (17,24), (16,43), (15,43), (14,24), (13,25), (12,60), (11,52), (10,12), (9,39), (8,43), (7,39), (6,17), (5,46), (4,30), (3,66), (2,1)]

def check (a r : Nat) := ((weights.map fun i ↦ row a r i.1 i.2).sum % 67)

def pass (a r : Nat) : Bool :=
  decide (0 < a ∧ a ≤ r ∧ 8*r ≤ 9*a ∧ a ≤ 18000) && check a r != 0

def passes (l : List (Nat × Nat)) : Bool := l.all fun i => pass i.1 i.2

end UniformBeta.Numeric
