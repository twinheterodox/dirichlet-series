module

/- Adapted from beta-4-22-irrationality, Beta22/Arith/GlobalCheck.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Mathlib.Tactic.Linter.Header

@[expose] public section

namespace Beta38.Arith.GL

def fn {α : Sort _} (x : Nat) (f : Nat → α) : α :=
  match x with
  | 0 => f 0
  | k + 1 => f (k + 1)

theorem fn_eq {α : Sort _} (x : Nat) (f : Nat → α) : fn x f = f x := by
  cases x <;> rfl

def famsT : List (Nat × Nat) :=
  [(111400000, 7), (111200000, 7), (111000000, 2), (110800000, 1), (110000000, 1), (109000000, 1), (107600000, 1), (106200000, 1), (104800000, 1), (103600000, 1), (102400000, 1), (101600000, 1), (100800000, 1), (99800000, 1), (99000000, 1), (97800000, 1), (96200000, 1), (94400000, 1), (92400000, 1), (90600000, 1), (88600000, 1)]

def qmaxN (dP dN lo hi : Nat) : Nat :=
  bif Nat.ble dP dN then 0 else
  fn (dP - dN) fun D =>
  bif Nat.ble (2 * hi) D then D * hi - hi * hi
  else bif Nat.ble D (2 * lo) then D * lo - lo * lo
  else D * D / 4

def hboxN (TP TN nP nN Z cap : Nat) (good : Bool) : Nat :=
  bif good then
    fn (cap - 5 * Z) fun s0 =>
    max (bif Nat.ble (TN + nP) (TP + nN) then (TP + nN - (TN + nP)) * s0 else 0)
      (qmaxN (TP + nN + cap) (TN + nP + 5 * Z) s0 cap)
  else qmaxN (TP + nN + cap + 5) (TN + nP + 5 * Z) 0 cap

def zloN (G2 l h yl yh : Nat) : Nat :=
  bif Nat.ble yh G2 then (G2 + yl) / (2 * h) + (G2 - yh) / (2 * h) + 1
  else (G2 + yl) / (2 * h) + 1 - (yh - G2 + 2 * l - 1) / (2 * l)

def phiN (l h yl yh a2 : Nat) : Nat :=
  bif Nat.ble yl a2 then
    bif Nat.ble (yl + l + 1) a2 then
      (a2 - yl - l - 1) / (2 * l) + (a2 + yh + l - 1) / (2 * l) + 1
    else (a2 + yh + l - 1) / (2 * l) + 1 - (yl + 3 * l - a2) / (2 * l)
  else (a2 + yh + l - 1) / (2 * l) + 1 - (yl + 3 * h - a2) / (2 * h)

def capN (l h yl yh : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | f :: fs => fn (f.2 * phiN l h yl yh f.1) fun v => v + capN l h yl yh fs

def nuPos (h : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | f :: fs => f.2 * (f.1 / h) + nuPos h fs

def boxH (l h TP TN nP nN yl yh : Nat) : Nat :=
  fn (capN l h yl yh famsT) fun cap =>
  fn (zloN 200000000 l h yl yh) fun Z =>
  hboxN TP TN nP nN Z cap (Nat.ble (phiN l h yl yh 111400000) 1)

def bsum (bh : Nat → Nat → Nat) (h : Nat) : List Nat → Option Nat
  | [] => none
  | [y] => bif Nat.beq y h then some 0 else none
  | y1 :: y2 :: ys =>
    bif Nat.ble y1 y2 then
      match bsum bh h (y2 :: ys) with
      | some s => fn ((y2 - y1) * bh y1 y2) fun v => some (v + s)
      | none => none
    else none

def unpack (h : Nat) : Nat → Nat → List Nat
  | 0, _ => [h]
  | fuel + 1, c => bif Nat.beq c 0 then [h] else (c % 4294967296) :: unpack h fuel (c / 4294967296)

def lnum (l h TP TN c : Nat) : Option (Nat × Nat) :=
  fn (940000000 / l) fun j0 =>
  fn (nuPos h famsT) fun nP =>
  fn (5 * (200000000 / l)) fun nN =>
  match bsum (boxH l h TP TN nP nN) h (0 :: unpack h 120 c) with
  | some s => some (TP * 940000000 + l * j0 * (j0 + 1), TN * 940000000 + s + 2 * 940000000 * j0)
  | none => none

def chunkSum : Nat → List (Nat × Int × Nat) → Option (Nat × Nat × Nat)
  | l, [] => some (0, 0, l)
  | l, (h, T, c) :: cs =>
    fn h fun h => fn T.toNat fun TP => fn (-T).toNat fun TN =>
    bif Nat.blt 0 l && Nat.blt l h then
      match chunkSum h cs, lnum l h TP TN c with
      | some (sp, sn, e), some (a, b) =>
        fn (a * (h - l) + sp) fun P => fn (b * (h - l) + sn) fun N => some (P, N, e)
      | _, _ => none
    else none

def chunkOK (l e SP SN : Nat) (cs : List (Nat × Int × Nat)) : Bool :=
  match chunkSum l cs with
  | some (P, N, e') => Nat.ble (SP + N) (P + SN) && Nat.beq e' e
  | none => false

end Beta38.Arith.GL
