module

public import UniformBeta.Pack

@[expose] public section
noncomputable section
namespace UniformBeta.Numeric
open PowerSeries Finset

def castPS (p : Polynomial ℕ) : PowerSeries F :=
  (p.map (Nat.castRingHom F) : Polynomial F)

theorem coeff_castPS (p : Polynomial ℕ) (n : ℕ) :
    coeff n (castPS p) = (p.coeff n : F) := by
  rw [castPS,Polynomial.coeff_coe,Polynomial.coeff_map]
  rfl

def products (x z t : ℕ) : PowerSeries F :=
  (1-X)^x * (1+X)^z * (C (-3)+X)^z * (C (-2)+X)^t

theorem cast_small (p : Polynomial ℕ) (x z t : ℕ) :
    castPS (small p x z t) = castPS p * products (x%67) (z%67) (t%67) := by
  simp only [castPS,small,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,
    Polynomial.map_one, Polynomial.map_C,Polynomial.map_X,Polynomial.coe_mul,Polynomial.coe_pow,
    Polynomial.coe_add, Polynomial.coe_one,Polynomial.coe_C,Polynomial.coe_X]
  simp only [products,mul_assoc,
    show (Nat.castRingHom F) 66 = -1 by decide,
    show (Nat.castRingHom F) 64 = -3 by decide,show (Nat.castRingHom F) 65 = -2 by decide,map_neg,map_one,neg_one_mul,
    ← sub_eq_add_neg]

theorem split_products (p : Polynomial ℕ) (x z t : ℕ) :
    castPS p * products x z t =
    expand 67 (by decide) (products (x/67) (z/67) (t/67)) * castPS (small p x z t) := by
  rw [cast_small,← frobenius_series]
  have decomp (f : PowerSeries F) (n : ℕ) : f^n = f^(n%67) * (f^(n/67))^67 := by
    rw [← pow_mul, Nat.mul_comm (n/67),← pow_add,Nat.mod_add_div]
  unfold products
  rw [decomp (1-X) x,decomp (1+X) z,decomp (C (-3)+X) z,decomp (C (-2)+X) t,
    mul_pow _ _ 67, mul_pow _ _ 67, mul_pow _ _ 67]
  ring

theorem slice_step (f : PowerSeries F) (p : Polynomial ℕ) (h : p.natDegree ≤ 267) (n : ℕ) :
    coeff n (expand 67 (by decide) f * castPS p) =
      coeff (n/67) (castPS (slice p (n%67)) * f) := by
  rw [mul_comm (castPS _),coeff_mul,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  let s := (range (n/67+1)).image (fun j ↦ 67*j)
  have hs : s ⊆ range (n+1) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [mem_range] at hj ⊢
    omega
  rw [← sum_subset hs (by
    intro i hi he
    dsimp
    rw [coeff_expand_of_not_dvd,zero_mul]
    rintro ⟨j,rfl⟩
    rw [mem_range] at hi
    exact he (mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩))]
  unfold s
  rw [sum_image (by intro i _ j _ he; dsimp at he; omega)]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  simp only [coeff_expand_mul,coeff_castPS,slice_coeff p h,ZMod.natCast_mod,
    show n - 67*j = n%67 + 67*(n/67-j) by omega]

end UniformBeta.Numeric
