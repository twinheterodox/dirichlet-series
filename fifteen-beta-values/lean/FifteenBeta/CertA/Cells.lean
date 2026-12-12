module

public import FifteenBeta.CertA.Envelope

@[expose] public section

namespace BetaIrr.Fifteen.CertA

structure Point where
  num : ℤ
  den : ℤ
deriving DecidableEq

def Point.val (z : Point) : ℚ := z.num / (z.den : ℚ)

def diff (o r : ℤ × ℤ) : ℤ × ℤ := (o.1 - r.1, o.2 - r.2)
def scaled (z : Point) (o : ℤ × ℤ) := 2 * o.1 * z.num + 96 * o.2 * z.den

def up (a b : Point) (o : ℤ × ℤ) : ℤ :=
  let z := if 0 < o.1 then b else a
  (scaled z o - (if o.1 = 0 then 0 else 1)) / (192 * z.den)

def low (a b : Point) (o : ℤ × ℤ) : ℤ :=
  let z := if 0 < o.1 then a else b
  scaled z o / (192 * z.den)

/-- Use natural numbers for the two inner floors, which account for most
of the certificate arithmetic. Truncating at zero only raises an upper bound. -/
def padded (a b : Point) (s r t u : ℕ) : ℕ :=
  let z := if r < s then b else a
  (2 * s * z.num.toNat + 96 * t * z.den.toNat + 98304 * z.den.toNat -
    (2 * r * z.num.toNat + 96 * u * z.den.toNat + (if s = r then 0 else 1))) /
    (192 * z.den.toNat)

def pair (a b : Point) (o : ℤ × ℤ) (d : ℕ × ℕ) : ℕ :=
  let s := o.1.toNat
  let t := (o.2 + 1).toNat
  d.2 * (1 + padded a b s d.1 t 1 + padded a b 96 (d.1+s) 1 t)

def upperF (a b : Point) (o : ℤ × ℤ) : ℤ :=
  2 + ((blocks.map (pair a b o)).sum : ℕ) - 31744 -
    3 * (low a b (diff o (-72,-1)) - up a b (diff o (168,-1)))

def bounded (a b : Point) (h : ℤ) : Bool :=
  let w := h + 221 * (a.num / a.den)
  decide (0 ≤ w) && candidates.all (fun o =>
    decide (up a b o + up a b (diff (96,0) o) < 1) ||
    decide (16 * upperF a b o ≤ w))

structure Cell where
  stop : Point
  height : ℤ
  units : ℤ

def valid (a : Point) (c : Cell) : Bool :=
  let b := c.stop
  decide (0 < a.den) && decide (0 < a.num) && decide (0 < b.den) && decide (0 < b.num) &&
  decide (a.num * b.den < b.num * a.den) &&
  decide (c.height * 268435456 * (b.num * a.den - a.num * b.den) ≤ c.units * a.num * b.num) &&
  bounded a b c.height

def checks (last : Point) : Point → ℤ → List Cell → Bool
  | a, u, [] => decide (a = last) && decide (u = 0)
  | a, u, c :: cs => valid a c && checks last c.stop (u - c.units) cs

end BetaIrr.Fifteen.CertA
