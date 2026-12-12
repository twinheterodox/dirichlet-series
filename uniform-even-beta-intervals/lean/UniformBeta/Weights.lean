module

public import UniformBeta.Seed
public import UniformBeta.Numeric

@[expose] public section
noncomputable section
namespace UniformBeta.Numeric
open PowerSeries FifteenBeta.IntervalSeed

def shape (b : ℕ) : List ℤ :=
  ([-1,1,-3,-1,1,-3,-1,1,-3] ++ List.replicate (31-b) 0) ++ List.replicate b (-2)

theorem perm_product {l k : List ℤ} (h : l.Perm k) : product l = product k := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [product,product,ih]
  | swap a b l => simp only [product]; rw [mul_left_comm]
  | trans _ _ h k => exact h.trans k

theorem rep_product (z : ℤ) (n : ℕ) :
    product (List.replicate n z) = (C (z:F) + X)^n := by
  induction n with
  | zero => simp [product]
  | succ n ih => rw [List.replicate_succ,product,ih,pow_succ']

def basePoly : PowerSeries F := (1-X)^3 * (1+X)^3 * (C (-3)+X)^3

theorem shape_product (b : ℕ) :
    product (shape b) = -basePoly * X^(31-b) * (C (-2)+X)^b := by
  rw [shape,product_append,product_append,rep_product,rep_product]
  simp only [Int.cast_neg,Int.cast_zero,Int.cast_ofNat,map_zero,zero_add]
  congr 2
  simp only [product,Int.cast_neg,Int.cast_one,Int.cast_ofNat,map_neg,map_one,basePoly]
  ring

def properties (i : ℕ) := (numCode i).v = 40 ∧ (denCode i).v = 1 ∧
    (denCode i).roots = [-2] ∧ constantCoeff (raw (denCode i)) ≠ 0

def validRow (i b u : ℕ) := properties i ∧
  (numCode i).roots.Perm (shape b) ∧
  ((numCode i).u : F) = (u:F) * ((denCode i).u : F)^31 ∧
  1 ≤ b ∧ b ≤ 29 ∧ u < 67 ∧ (u:F) ≠ 0 ∧
  ((if b%2 == 1 then 34 else 33 : ℕ) : F) * (-2) = (-1:F)^i * (-1)

theorem valid_from_codes {i b u : ℕ} {a d : Code}
    (he : numCode i = a ∧ denCode i = d)
    (hv : a.v = 40 ∧ d.v = 1 ∧ d.roots = [-2] ∧ (-2:F) * (d.u : F) ≠ 0 ∧
      a.roots.Perm (shape b) ∧ (a.u : F) = (u:F) * (d.u : F)^31 ∧
      1 ≤ b ∧ b ≤ 29 ∧ u < 67 ∧ (u:F) ≠ 0 ∧
      ((if b%2 == 1 then 34 else 33 : ℕ) : F) * (-2) = (-1:F)^i * (-1)) :
    validRow i b u := by
  rw [validRow,properties,he.1,he.2]
  refine ⟨⟨hv.1,hv.2.1,hv.2.2.1,?_⟩,hv.2.2.2.2⟩
  simpa [raw,hv.2.2.1,product] using hv.2.2.2.1

theorem cleared {i b u : ℕ} (h : validRow i b u) :
    fraction (numCode i) (denCode i) * (C (-2)+X)^(31-b) =
    C (-(u:F)) * X^(31-b) * basePoly := by
  obtain ⟨⟨_,_,hr,hn⟩,hp,hu,_,hb,_⟩ := h
  have hd : raw (denCode i) = (C (-2)+X) * C ((denCode i).u : F) := by
    simp [raw,hr,product]
  have ha : raw (numCode i) * (C (-2)+X)^(31-b) =
      C (-(u:F)) * X^(31-b) * basePoly * (raw (denCode i))^31 := by
    rw [hd,raw,perm_product hp,shape_product,hu,map_mul,map_pow,map_neg _ (u:F),mul_pow _ _ 31,
        mul_right_comm (_ * (C (-2)+X)^b),mul_assoc _ ((C (-2)+X)^b),← pow_add,
        Nat.add_sub_of_le (by omega : b ≤ 31)]
    ring
  rw [fraction,mul_right_comm,ha,mul_assoc,PowerSeries.mul_inv_cancel _
    (by rw [map_pow]; exact pow_ne_zero _ hn),mul_one]

theorem weight68 : validRow 68 29 1 := valid_from_codes factors68 (by decide +kernel)

end UniformBeta.Numeric
