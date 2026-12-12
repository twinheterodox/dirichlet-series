module

public import PoweredBeta.Bound.Envelope

@[expose] public section

namespace BetaIrr.I3.Bound

structure Point where
  num : ℤ
  den : ℤ
deriving DecidableEq

def Point.val (z : Point) : ℚ := z.num / (z.den : ℚ)

def diff (o r : ℤ × ℤ) : ℤ × ℤ := (o.1 - r.1, o.2 - r.2)
def scaled (z : Point) (o : ℤ × ℤ) := 2 * o.1 * z.num + 480 * o.2 * z.den

def up (a b : Point) (o : ℤ × ℤ) : ℤ :=
  let z := if 0 < o.1 then b else a
  (scaled z o - (if o.1 = 0 then 0 else 1)) / (960 * z.den)

def low (a b : Point) (o : ℤ × ℤ) : ℤ :=
  let z := if 0 < o.1 then a else b
  scaled z o / (960 * z.den)

/-- Use natural numbers for the two inner floors, which account for most
of the certificate arithmetic. Truncating at zero only raises an upper bound. -/
def padded (a b : Point) (s r t u : ℕ) : ℕ :=
  let z := if r < s then b else a
  (2 * s * z.num.toNat + 480 * t * z.den.toNat + 983040 * z.den.toNat -
    (2 * r * z.num.toNat + 480 * u * z.den.toNat + (if s = r then 0 else 1))) /
    (960 * z.den.toNat)

def pair (a b : Point) (o : ℤ × ℤ) (d : ℕ × ℕ) : ℕ :=
  let s := o.1.toNat
  let t := (o.2 + 1).toNat
  d.2 * (1 + padded a b s (3*d.1) t 1 + padded a b 480 (3*d.1+s) 1 t)

def fastFloor (a b c d s r t u : ℕ) : ℕ :=
  let p := cond (Nat.ble s r) a c
  let q := cond (Nat.ble s r) b d
  Nat.div (Nat.sub (Nat.add (Nat.mul (Nat.mul 2 s) p) (Nat.mul (Nat.add 983040 (Nat.mul 480 t)) q))
    (Nat.add (Nat.add (Nat.mul (Nat.mul 2 r) p) (Nat.mul (Nat.mul 480 u) q)) (cond (Nat.beq s r) 0 1))) (Nat.mul 960 q)

def fastPair (a b c d s t : ℕ) (z : ℕ × ℕ) : ℕ :=
  let j := Nat.mul 3 z.1
  Nat.mul z.2 (Nat.add (Nat.add 1 (fastFloor a b c d s j t 1))
    (fastFloor a b c d 480 (Nat.add j s) 1 t))

noncomputable def subtotal (a b : Point) (o : ℤ × ℤ) (l : List (ℕ × ℕ)) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun z _ v =>
    Nat.add (fastPair a.num.toNat a.den.toNat b.num.toNat b.den.toNat
      o.1.toNat (o.2 + 1).toNat z) v) l

noncomputable section

def upperF (a b : Point) (o : ℤ × ℤ) : ℤ :=
  2 + (subtotal a b o blocks : ℕ) - 71680 -
    3 * (low a b (diff o (-560,-1)) - up a b (diff o (1040,-1)))

def bounded (a b : Point) (h : ℤ) : Bool :=
  let w := h + 179 * (a.num / a.den)
  decide (0 ≤ w) && candidates.all (fun o =>
    decide (10 * upperF a b o ≤ w))

structure Cell where
  stop : Point
  height : ℤ
  units : ℤ

def valid (a : Point) (c : Cell) : Bool :=
  let b := c.stop
  decide (0 < a.den) && decide (0 < a.num) && decide (0 < b.den) && decide (0 < b.num) &&
  decide (a.num * b.den < b.num * a.den) &&
  decide (c.height * 68719476736 * (b.num * a.den - a.num * b.den) ≤ 10 * c.units * a.num * b.num) &&
  bounded a b c.height

def checks (last : Point) : Point → ℤ → List Cell → Bool
  | a, u, [] => decide (a = last) && decide (u = 0)
  | a, u, c :: cs => valid a c && checks last c.stop (u - c.units) cs

end
end BetaIrr.I3.Bound
