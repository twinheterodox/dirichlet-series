module

/- Adapted from beta-4-22-irrationality, Beta22/Rank/PearsonIdentity.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Rank.PearsonLaurent

@[expose] public section

noncomputable section

namespace Beta38.Rank.PE

open Polynomial Beta38

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem oddCompress_coeff (f : K[X]) (k : ℕ) : (oddCompress f).coeff k = f.coeff (2 * k + 1) := by
  change (Polynomial.contract 2 f.divX).coeff k = _
  rw [Polynomial.coeff_contract two_ne_zero, Polynomial.coeff_divX, mul_comm]

omit [CharZero K] in
theorem comp_neg_X_coeff (f : K[X]) (m : ℕ) : (f.comp (-X)).coeff m = (-1) ^ m * f.coeff m := by
  have h : (-X : K[X]) = C (-1) * X := by simp
  rw [h, Polynomial.comp_C_mul_X_coeff, mul_comm]

omit [CharZero K] in
theorem oddCompress_comp_neg (f : K[X]) : oddCompress (f.comp (-X)) = -oddCompress f := by
  ext k
  rw [Polynomial.coeff_neg, oddCompress_coeff, oddCompress_coeff, comp_neg_X_coeff, pow_succ,
    pow_mul]
  simp

omit [CharZero K] in
theorem oddCompress_X_mul_expand (g : K[X]) : oddCompress (X * expand K 2 g) = g := by
  ext k
  rw [oddCompress_coeff, Polynomial.coeff_X_mul, Polynomial.coeff_expand two_pos]
  simp

omit [CharZero K] in
theorem oddCompress_expand (g : K[X]) : oddCompress (expand K 2 g) = 0 := by
  ext k
  rw [oddCompress_coeff, Polynomial.coeff_expand two_pos, ite_eq_right (by omega)]
  simp

omit [CharZero K] in
theorem even_odd_decomp (f : K[X]) :
    f = expand K 2 (Polynomial.contract 2 f) + X * expand K 2 (oddCompress f) := by
  ext m
  rw [Polynomial.coeff_add, Polynomial.coeff_expand two_pos, ← pow_one (X : K[X]),
    Polynomial.coeff_X_pow_mul', Polynomial.coeff_expand two_pos]
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rw [ite_eq_left (by omega), Polynomial.coeff_contract two_ne_zero]
    by_cases hk : k = 0
    · subst hk; simp
    · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
      simp [mul_comm]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega), oddCompress_coeff]
    simp only [zero_add]
    congr 1
    omega

theorem oddCompress_even_mul (g f : K[X]) :
    oddCompress (expand K 2 g * f) = g * oddCompress f := by
  conv_lhs => rw [even_odd_decomp f]
  rw [mul_add, ← map_mul (expand K 2), mul_left_comm, ← map_mul (expand K 2), map_add,
    oddCompress_expand, oddCompress_X_mul_expand, zero_add]

omit [CharZero K] in
theorem expand_comp_neg (g : K[X]) : (expand K 2 g).comp (-X) = expand K 2 g := by
  rw [Polynomial.expand_eq_comp_X_pow, Polynomial.comp_assoc]
  congr 1
  simp

theorem pearsonOp_reassembly (B q : K[X]) :
    X * (pearsonOp B q).comp (X ^ 2) =
      B * q.comp ((X + 1) ^ 2) - (B * q.comp ((X + 1) ^ 2)).comp (-X) := by
  set H := B * q.comp ((X + 1) ^ 2)
  change X * ((2 : K) • oddCompress H).comp (X ^ 2) = H - H.comp (-X)
  have hd := even_odd_decomp H
  set E := Polynomial.contract 2 H
  set O := oddCompress H
  have hneg : H.comp (-X) = expand K 2 E - X * expand K 2 O := by
    conv_lhs => rw [hd]
    rw [Polynomial.add_comp, Polynomial.mul_comp, expand_comp_neg, expand_comp_neg,
      Polynomial.X_comp]
    ring
  rw [hneg]
  conv_rhs => rw [hd]
  rw [Polynomial.smul_comp, ← Polynomial.expand_eq_comp_X_pow, Polynomial.smul_eq_C_mul]
  rw [show (C (2 : K)) = (2 : K[X]) from C_ofNat 2]
  ring

def Bt (n : ℕ) : K[X] :=
  (X + 1) * (X + C (2 * (bN n : K) + 2)) ^ 5 * ∏ i, (X - C (2 * (aN n i : K) - 1))

omit [CharZero K] in
theorem Bpoly_eq (n : ℕ) : (Bpoly n : K[X]) = X * Bt n := by
  simp only [Bpoly, Bt]
  ring

omit [CharZero K] in
theorem Bt_comp (n : ℕ) (p : K[X]) :
    (Bt n : K[X]).comp p =
      (p + 1) * (p + C (2 * (bN n : K) + 2)) ^ 5 * ∏ i, (p - C (2 * (aN n i : K) - 1)) := by
  simp only [Bt, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.add_comp, Polynomial.X_comp,
    Polynomial.one_comp, Polynomial.C_comp, Polynomial.prod_comp, Polynomial.sub_comp]

theorem pearsonOp_physical (n : ℕ) (q : K[X]) :
    ((pearsonOp (Bpoly n) q).comp (C 4 * X)).comp (X ^ 2) =
      (Bt n).comp (C 2 * X) * q.comp ((C 2 * X + 1) ^ 2) +
        (Bt n).comp (-(C 2 * X)) * q.comp ((C 2 * X - 1) ^ 2) := by
  have h := pearsonOp_reassembly (Bpoly n : K[X]) q
  have h2 : (pearsonOp (Bpoly n) q).comp (X ^ 2) =
      Bt n * q.comp ((X + 1) ^ 2) + (Bt n).comp (-X) * q.comp ((-X + 1) ^ 2) := by
    apply mul_left_cancel₀ (X_ne_zero : (X : K[X]) ≠ 0)
    rw [h, Bpoly_eq]
    simp only [Polynomial.mul_comp, Polynomial.X_comp, Polynomial.comp_assoc, Polynomial.pow_comp,
      Polynomial.add_comp, Polynomial.one_comp]
    ring
  have h3 := congrArg (fun p : K[X] => p.comp (C 2 * X)) h2
  simp only [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.add_comp, Polynomial.pow_comp,
    Polynomial.X_comp, Polynomial.one_comp, Polynomial.neg_comp] at h3
  rw [Polynomial.comp_assoc]
  have hx : ((C (4 : K) * X : K[X]).comp (X ^ 2)) = (C (2 : K) * X) ^ 2 := by
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
    rw [mul_pow, ← C_pow]
    norm_num
  rw [hx, h3]
  congr 2
  ring

theorem Icc_succ_eq (b : ℕ) :
    Finset.Icc (-((b + 1 : ℕ) : ℤ)) ((b + 1 : ℕ) : ℤ) =
      insert (-((b + 1 : ℕ) : ℤ)) (insert ((b + 1 : ℕ) : ℤ) (Finset.Icc (-(b : ℤ)) b)) := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_insert]
  push_cast
  omega

omit [CharZero K] in
theorem Dpoly_succ (b : ℕ) :
    (Dpoly (b + 1) : K[X]) = (X - C ((b : K) + 1)) * ((X + C ((b : K) + 1)) * Dpoly b) := by
  rw [Dpoly, Icc_succ_eq, Finset.prod_insert, Finset.prod_insert]
  · push_cast
    rw [Dpoly, map_neg, ← sub_eq_add_neg]
  · simp only [Finset.mem_Icc]; push_cast; omega
  · simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega

theorem Dpoly_shift (b : ℕ) :
    taylor 1 (Dpoly b : K[X]) * (X - C (b : K)) = Dpoly b * (X + C (b : K) + 1) := by
  induction b with
  | zero =>
    have h0 : (Dpoly 0 : K[X]) = X := by simp [Dpoly]
    rw [h0, Polynomial.taylor_X]
    simp
    ring
  | succ b ih =>
    rw [Dpoly_succ, Polynomial.taylor_mul, Polynomial.taylor_mul]
    simp only [map_sub, map_add, Polynomial.taylor_X, Polynomial.taylor_C, Polynomial.taylor_one,
      map_one, Nat.cast_add, Nat.cast_one] at ih ⊢
    linear_combination (X + C (b : K) + 2) * (X - C (b : K) - 1) * ih

theorem Dhpoly_shift (a : ℕ) :
    (Dhpoly a : K[X]) * (X + C ((a : K) + 1 / 2)) =
      taylor 1 (Dhpoly a) * (X - C ((a : K) + 1 / 2) + 1) := by
  have h2 : (2 : K[X]) * C (2⁻¹ : K) = 1 := by
    rw [show (2 : K[X]) = C (2 : K) from (C_ofNat 2).symm, ← C_mul]
    norm_num
  induction a with
  | zero =>
    simp [Dhpoly]
    linear_combination h2
  | succ a ih =>
    rw [Dhpoly, Finset.prod_range_succ, ← Dhpoly, Polynomial.taylor_mul]
    simp only [map_sub, Polynomial.taylor_pow, Polynomial.taylor_X, Polynomial.taylor_C,
      map_one, Nat.cast_add, Nat.cast_one]
    have h1 : C ((a : K) + 1 + 1 / 2) = C ((a : K) + 1 / 2) + 1 := by
      rw [show (a : K) + 1 + 1 / 2 = ((a : K) + 1 / 2) + 1 by ring, map_add, map_one]
    rw [h1, map_pow]
    linear_combination (X - C ((a : K) + 1 / 2)) * (X + C ((a : K) + 1 / 2) + 1) * ih

theorem two_mul_C_half_sub (a : K) :
    C (2 * a - 1) = (2 : K[X]) * C (a + 1 / 2) - 2 := by
  rw [show (2 : K[X]) = C (2 : K) from (C_ofNat 2).symm, ← C_mul, ← C_sub]
  congr 1
  ring

theorem Dhpoly_shift_two (a : ℕ) :
    (Dhpoly a : K[X]) * (-(C 2 * (X + C 1)) - C (2 * (a : K) - 1)) =
      -(taylor 1 (Dhpoly a) * (C 2 * X - C (2 * (a : K) - 1))) := by
  rw [two_mul_C_half_sub, map_one, show (C (2 : K)) = (2 : K[X]) from C_ofNat 2]
  linear_combination (-2 : K[X]) * Dhpoly_shift (K := K) a

omit [CharZero K] in
theorem taylor_prod {ι : Type*} (s : Finset ι) (f : ι → K[X]) (r : K) :
    taylor r (∏ i ∈ s, f i) = ∏ i ∈ s, taylor r (f i) := by
  exact map_prod (taylorAlgHom r) f s

theorem denPoly_shift_prod (n : ℕ) :
    (denPoly n : K[X]) * ∏ i, (-(C 2 * (X + C 1)) - C (2 * (aN n i : K) - 1)) =
      taylor 1 (denPoly n) * ∏ i, (C 2 * X - C (2 * (aN n i : K) - 1)) := by
  rw [denPoly, taylor_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  simp_rw [Dhpoly_shift_two]
  rw [Finset.prod_neg]
  norm_num

theorem weight_pearson (n : ℕ) :
    taylor 1 (numPoly n : K[X]) * (Bt n).comp (-(C 2 * (X + C 1))) * denPoly n =
      numPoly n * (Bt n).comp (C 2 * X) * taylor 1 (denPoly n) := by
  have hD := Dpoly_shift (K := K) (bN n)
  have hP := denPoly_shift_prod (K := K) n
  rw [Bt_comp, Bt_comp]
  unfold numPoly
  rw [Polynomial.taylor_pow]
  set P1 := ∏ i, (-(C 2 * (X + C 1)) - C (2 * (aN n i : K) - 1))
  set P2 := ∏ i, (C 2 * X - C (2 * (aN n i : K) - 1))
  set tD := taylor 1 (Dpoly (bN n) : K[X])
  set D := (Dpoly (bN n) : K[X])
  have hb : C (2 * (bN n : K) + 2) = 2 * C (bN n : K) + 2 := by
    rw [map_add, map_mul, map_ofNat]
  rw [hb, map_one, show (C (2 : K)) = (2 : K[X]) from C_ofNat 2]
  calc tD ^ 5 * ((-(2 * (X + 1)) + 1) * (-(2 * (X + 1)) + (2 * C (bN n : K) + 2)) ^ 5 * P1) *
        denPoly n
      = -32 * (-(2 * X + 1)) * (tD * (X - C (bN n : K))) ^ 5 * (denPoly n * P1) := by ring
    _ = -32 * (-(2 * X + 1)) * (D * (X + C (bN n : K) + 1)) ^ 5 * (taylor 1 (denPoly n) * P2) := by
        rw [hD, hP]
    _ = D ^ 5 * ((2 * X + 1) * (2 * X + (2 * C (bN n : K) + 2)) ^ 5 * P2) *
        taylor 1 (denPoly n) := by ring

end Beta38.Rank.PE
