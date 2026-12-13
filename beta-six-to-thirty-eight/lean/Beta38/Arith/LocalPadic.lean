module

/- Adapted from beta-4-22-irrationality, Beta22/Arith/LocalPadic.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Mathlib

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Beta38.Arith.LO

open Polynomial Finset

def PadicLower (p : ℕ) (b : ℤ) (q : ℚ) : Prop := q = 0 ∨ b ≤ padicValRat p q

variable {p : ℕ} [Fact p.Prime]

theorem PadicLower.zero (b : ℤ) : PadicLower p b 0 := Or.inl rfl

theorem PadicLower.mono {a b : ℤ} {q : ℚ} (h : PadicLower p b q) (hab : a ≤ b) : PadicLower p a q :=
  h.elim Or.inl (fun hq => Or.inr (hab.trans hq))

theorem PadicLower.of_ne_zero {b : ℤ} {q : ℚ} (h : PadicLower p b q) (hq : q ≠ 0) :
    b ≤ padicValRat p q :=
  h.resolve_left hq

theorem PadicLower.neg {b : ℤ} {q : ℚ} (h : PadicLower p b q) : PadicLower p b (-q) := by
  simpa [PadicLower] using h

theorem PadicLower.add {b : ℤ} {q r : ℚ} (hq : PadicLower p b q) (hr : PadicLower p b r) :
    PadicLower p b (q + r) := by
  rcases hq with rfl | hq
  · simpa using hr
  rcases hr with rfl | hr
  · exact Or.inr (by simpa using hq)
  by_cases hz : q + r = 0
  · exact Or.inl hz
  · exact Or.inr ((le_min hq hr).trans (padicValRat.min_le_padicValRat_add hz))

theorem PadicLower.sub {b : ℤ} {q r : ℚ} (hq : PadicLower p b q) (hr : PadicLower p b r) :
    PadicLower p b (q - r) := by
  simpa [sub_eq_add_neg] using hq.add hr.neg

theorem PadicLower.mul {a b : ℤ} {q r : ℚ} (hq : PadicLower p a q) (hr : PadicLower p b r) :
    PadicLower p (a + b) (q * r) := by
  by_cases hq0 : q = 0
  · simp [hq0, PadicLower]
  by_cases hr0 : r = 0
  · simp [hr0, PadicLower]
  right
  rw [padicValRat.mul hq0 hr0]
  exact add_le_add (hq.of_ne_zero hq0) (hr.of_ne_zero hr0)

theorem PadicLower.max {u v : ℤ} {q : ℚ} (hu : PadicLower p u q) (hv : PadicLower p v q) :
    PadicLower p (max u v) q := by
  rcases hu with hz | hu
  · exact Or.inl hz
  rcases hv with hz | hv
  · exact Or.inl hz
  exact Or.inr (max_le hu hv)

theorem PadicLower.intCast (z : ℤ) : PadicLower p 0 (z : ℚ) := by
  right
  simp only [padicValRat.of_int]
  exact Int.natCast_nonneg _

theorem PadicLower.natCast (n : ℕ) : PadicLower p 0 (n : ℚ) := by
  right
  simp

theorem PadicLower.one : PadicLower p 0 (1 : ℚ) := by
  simpa using PadicLower.natCast (p := p) 1

theorem PadicLower.pow {a : ℤ} {q : ℚ} (hq : PadicLower p a q) (k : ℕ) :
    PadicLower p ((k : ℤ) * a) (q ^ k) := by
  induction k with
  | zero => simpa using PadicLower.one (p := p)
  | succ k ih => simpa [pow_succ, add_mul] using ih.mul hq

theorem PadicLower.inv {a : ℤ} {q : ℚ} (hq : padicValRat p q ≤ a) : PadicLower p (-a) q⁻¹ := by
  right
  rw [padicValRat.inv]
  omega

theorem padicLower_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) (b : ℤ)
    (h : ∀ i ∈ s, PadicLower p b (f i)) : PadicLower p b (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (PadicLower.zero (p := p) b)
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

theorem padicLower_prod {ι : Type*} (s : Finset ι) (f : ι → ℚ) (b : ι → ℤ)
    (h : ∀ i ∈ s, PadicLower p (b i) (f i)) :
    PadicLower p (∑ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PadicLower.one (p := p)
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (h i (by simp)).mul (ih (fun j hj => h j (by simp [hj])))

theorem PadicLower.sign_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℚ} {b : ℤ} (h : PadicLower p b q) (σ : Equiv.Perm ι) :
    PadicLower p b (Equiv.Perm.sign σ • q) := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · simpa [hs] using h
  · simpa [hs] using h.neg

theorem padicLower_det_weighted {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℚ) (row col : ι → ℤ) (c : ℤ)
    (hA : ∀ i j, PadicLower p (row i + col j + c) (A i j)) :
    PadicLower p ((∑ i, row i) + (∑ j, col j) + Fintype.card ι * c) A.det := by
  rw [Matrix.det_apply]
  apply padicLower_sum
  intro σ _
  apply PadicLower.sign_smul
  have h := padicLower_prod (p := p) Finset.univ
    (fun i => A (σ i) i) (fun i => row (σ i) + col i + c)
    (fun i _ => hA (σ i) i)
  simpa only [Finset.sum_add_distrib, Equiv.sum_comp, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] using h

theorem padicLower_det_uniform {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℚ) (c : ℤ) (hA : ∀ i j, PadicLower p c (A i j)) :
    PadicLower p (Fintype.card ι * c) A.det := by
  simpa using padicLower_det_weighted A (fun _ => 0) (fun _ => 0) c (fun i j => by simpa using hA i j)

theorem strictMono_fin_nat_lower {n : ℕ} (f : Fin n → ℕ) (hf : StrictMono f) (i : Fin n) :
    i.val ≤ f i := by
  rcases i with ⟨i, hi⟩
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
      have hi' : i < n := by omega
      have hprev := ih hi'
      have hstep := hf (show (⟨i, hi'⟩ : Fin n) < ⟨i + 1, hi⟩ by simp)
      simpa using (Nat.succ_le_of_lt (lt_of_le_of_lt hprev hstep))

theorem sum_injective_nat_lower {k : ℕ} (f : Fin k → ℕ) (hf : Function.Injective f) :
    (∑ i : Fin k, i.val) ≤ ∑ i : Fin k, f i := by
  classical
  let s := Finset.univ.image f
  have hs : s.card = k := by simp [s, Finset.card_image_of_injective _ hf]
  let e := s.orderEmbOfFin hs
  have hsum : (∑ i : Fin k, e i) = ∑ i : Fin k, f i := by
    calc
      _ = ∑ a ∈ s, a := by
        rw [← Finset.image_orderEmbOfFin_univ s hs, Finset.sum_image]
        exact fun a _ b _ h => e.injective h
      _ = _ := by
        dsimp [s]
        rw [Finset.sum_image]
        exact fun a _ b _ h => hf h
  rw [← hsum]
  exact Finset.sum_le_sum (fun i _ => strictMono_fin_nat_lower e e.strictMono i)

theorem twice_sum_injective_nat_lower {k : ℕ} (f : Fin k → ℕ) (hf : Function.Injective f) :
    (k : ℤ) * ((k : ℤ) - 1) ≤ 2 * ∑ i : Fin k, (f i : ℤ) := by
  have h := sum_injective_nat_lower f hf
  have hcast : (∑ i : Fin k, (i.val : ℤ)) ≤ ∑ i : Fin k, (f i : ℤ) := by
    exact_mod_cast h
  have hform : 2 * ∑ i : Fin k, (i.val : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
    clear f hf h hcast
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        push_cast
        nlinarith
  linarith

theorem padicLower_det_distinct_indices {k : ℕ}
    (A : Matrix (Fin k) (Fin k) ℚ) (row col : Fin k → ℕ)
    (hr : Function.Injective row) (hc : Function.Injective col) (c : ℤ)
    (hA : ∀ i j, PadicLower p ((row i : ℤ) + col j + c) (A i j)) :
    PadicLower p ((k : ℤ) ^ 2 + (c - 1) * k) A.det := by
  have h := padicLower_det_weighted A (fun i => (row i : ℤ)) (fun j => (col j : ℤ)) c hA
  apply h.mono
  simp only [Fintype.card_fin]
  have hr' := twice_sum_injective_nat_lower row hr
  have hc' := twice_sum_injective_nat_lower col hc
  nlinarith

theorem rectangular_expansion {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℚ) (B : Matrix κ ι ℚ) :
    (A * B).det = ∑ f : ι → κ, (A.submatrix id f).det * ∏ i, B (f i) i := by
  classical
  simp only [Matrix.det_apply', Matrix.mul_apply, Finset.prod_univ_sum,
    Finset.mul_sum, Fintype.piFinset_univ, Matrix.submatrix_apply, id_eq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.prod_mul_distrib, mul_assoc]

theorem right_integral {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℚ) (B : Matrix κ ι ℚ) (w : ℤ)
    (hA : ∀ f : ι → κ, PadicLower p w (A.submatrix id f).det)
    (hB : ∀ i j, PadicLower p 0 (B i j)) : PadicLower p w (A * B).det := by
  rw [rectangular_expansion]
  apply padicLower_sum
  intro f _
  have hb := padicLower_prod (p := p) univ (fun i => B (f i) i) (fun _ => (0 : ℤ))
    (fun i _ => hB (f i) i)
  simpa using (hA f).mul hb

theorem left_integral {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℚ) (B : Matrix κ ι ℚ) (w : ℤ)
    (hA : ∀ i j, PadicLower p 0 (A i j))
    (hB : ∀ f : ι → κ, PadicLower p w (B.submatrix f id).det) : PadicLower p w (A * B).det := by
  have h := right_integral B.transpose A.transpose w
    (fun f => by simpa only [← Matrix.transpose_submatrix, Matrix.det_transpose] using hB f)
    (fun i j => hA j i)
  simpa only [← Matrix.transpose_mul, Matrix.det_transpose] using h

theorem padicLower_det_integral_change {k d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℚ) (U : Matrix (Fin k) (Fin d) ℚ)
    (V : Matrix (Fin d) (Fin k) ℚ) (w : ℤ)
    (hA : ∀ rows cols : Fin k → Fin d, PadicLower p w (A.submatrix rows cols).det)
    (hU : ∀ i j, PadicLower p 0 (U i j)) (hV : ∀ i j, PadicLower p 0 (V i j)) :
    PadicLower p w (U * A * V).det := by
  apply right_integral _ V w _ hV
  intro cols
  have he : (U * A).submatrix id cols = U * (A.submatrix id cols) := by
    ext i j
    simp [Matrix.mul_apply]
  rw [he]
  apply left_integral U _ w hU
  intro rows
  simpa [Matrix.submatrix_submatrix, Function.comp_def] using hA rows cols

theorem submatrix_det_zero_of_not_injective {k d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℚ) (rows cols : Fin k → Fin d)
    (h : ¬Function.Injective rows ∨ ¬Function.Injective cols) :
    (A.submatrix rows cols).det = 0 := by
  rcases h with h | h
  · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp h
    apply Matrix.det_zero_of_row_eq hne
    funext l
    simp [hij]
  · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp h
    apply Matrix.det_zero_of_column_eq hne
    intro l
    simp [hij]

def MinorLower {ι : Type*} (A : Matrix ι ι ℚ) (bound : ℕ → ℤ) : Prop :=
  ∀ m, ∀ rows cols : Fin m → ι, PadicLower p (bound m) (A.submatrix rows cols).det

theorem minorLower_reindex {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℚ) (bound : ℕ → ℤ) (h : MinorLower (p := p) A bound)
    (rows cols : κ → ι) : PadicLower p (bound (Fintype.card κ)) (A.submatrix rows cols).det := by
  let e := Fintype.equivFin κ
  have hh := h (Fintype.card κ) (rows ∘ e.symm) (cols ∘ e.symm)
  simpa only [← Matrix.submatrix_submatrix, Matrix.det_submatrix_equiv_self] using hh

def blockMatrix {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℚ) :
    Matrix (Fin d × Fin n) (Fin d × Fin n) ℚ :=
  fun i j => if i.1 = j.1 then A i.1 i.2 j.2 else 0

theorem blockMinor_lower {d n k : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℚ)
    (price : ℤ) (pen : Fin d → ℤ)
    (hlocal : ∀ a, MinorLower (p := p) (A a) (fun m => price * m - pen a))
    (rows cols : Fin k → Fin d × Fin n) :
    PadicLower p (price * k - ∑ a, pen a) ((blockMatrix A).submatrix rows cols).det := by
  classical
  let M := (blockMatrix A).submatrix rows cols
  by_cases hz : M.det = 0
  · exact Or.inl hz
  have hs : (∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ * ∏ i, M (σ i) i) ≠ 0 := by
    simpa only [Matrix.det_apply'] using hz
  obtain ⟨σ, hσ, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  have he (i : Fin k) : (rows (σ i)).1 = (cols i).1 := by
    have hp : (∏ j, M (σ j) j) ≠ 0 := (mul_ne_zero_iff.mp hne).2
    have hn := (Finset.prod_ne_zero_iff.mp hp) i (mem_univ _)
    by_contra hh
    exact hn (by simp [M, blockMatrix, hh])
  let B := M.submatrix σ id
  let label := fun i : Fin k => (cols i).1
  have hb : B.BlockTriangular label := by
    intro i j hij
    have hh : (rows (σ i)).1 ≠ (cols j).1 := by rw [he]; exact ne_of_gt hij
    simp [B, M, blockMatrix, hh]
  have hdet := hb.det_fintype
  have hblock (a : Fin d) :
      PadicLower p (price * (Fintype.card {i : Fin k // label i = a}) - pen a)
        (B.toSquareBlock label a).det := by
    have hh := minorLower_reindex (A a) _ (hlocal a)
      (fun i : {i : Fin k // label i = a} => (rows (σ i.val)).2)
      (fun i : {i : Fin k // label i = a} => (cols i.val).2)
    convert hh using 1
    congr 1
    ext i j
    have hi : (rows (σ i.val)).1 = a := (he i.val).trans i.property
    have hj : (cols j.val).1 = a := j.property
    simp [Matrix.toSquareBlock_def, B, M, blockMatrix, hi, hj]
  have hp := padicLower_prod (p := p) univ (fun a => (B.toSquareBlock label a).det)
    (fun a => price * (Fintype.card {i : Fin k // label i = a}) - pen a) (fun a _ => hblock a)
  rw [← hdet] at hp
  have hcard : (∑ a : Fin d, Fintype.card {i : Fin k // label i = a}) = k := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using
      Fintype.card_congr (Equiv.sigmaFiberEquiv label)
  have hw : (∑ a : Fin d, (price * (Fintype.card {i : Fin k // label i = a} : ℤ) - pen a)) =
      price * k - ∑ a, pen a := by
    rw [sum_sub_distrib, ← mul_sum, ← Nat.cast_sum, hcard]
  rw [hw] at hp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · simpa [B, Matrix.det_permute, hs] using hp
  · simpa [B, Matrix.det_permute, hs] using hp.neg

theorem sum_matrix_dual_lower {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℚ)
    (price : ℤ) (pen : Fin d → ℤ)
    (hlocal : ∀ a, MinorLower (p := p) (A a) (fun m => price * m - pen a)) :
    PadicLower p (price * n - ∑ a, pen a) (∑ a, A a).det := by
  classical
  let U : Matrix (Fin n) (Fin d × Fin n) ℚ := fun i j => if i = j.2 then 1 else 0
  let V : Matrix (Fin d × Fin n) (Fin n) ℚ := fun i j => if i.2 = j then 1 else 0
  have hu : ∀ i j, PadicLower p 0 (U i j) := by
    intro i j; dsimp [U]; split_ifs <;> simp [PadicLower]
  have hv : ∀ i j, PadicLower p 0 (V i j) := by
    intro i j; dsimp [V]; split_ifs <;> simp [PadicLower]
  have he : (U * blockMatrix A * V : Matrix (Fin n) (Fin n) ℚ) = ∑ a, A a := by
    ext i j
    simp only [Matrix.sum_apply]
    change (∑ t, (∑ s, U i s * blockMatrix A s t) * V t j) = ∑ a, A a i j
    simp [U, V, blockMatrix, Fintype.sum_prod_type]
  have h : PadicLower p (price * n - ∑ a, pen a) (U * blockMatrix A * V).det := by
    apply right_integral _ V _ _ hv
    intro cols
    have he' : (U * blockMatrix A).submatrix id cols = U * ((blockMatrix A).submatrix id cols) := by
      ext i j; simp [Matrix.mul_apply]
    rw [he']
    apply left_integral U _ _ hu
    intro rows
    simpa only [Matrix.submatrix_submatrix, Function.comp_def, id_eq] using
      blockMinor_lower A price pen hlocal rows cols
  simpa only [he] using h

def polynomialGram {k : ℕ} (L : ℚ[X] →ₗ[ℚ] ℚ) (P Q : Fin k → ℚ[X]) : Matrix (Fin k) (Fin k) ℚ :=
  fun i j => L (P i * Q j)

theorem polynomialGram_rank_le_annihilator {k : ℕ} (L : ℚ[X] →ₗ[ℚ] ℚ)
    (P Q : Fin k → ℚ[X]) (R : ℚ[X]) (hR : R.Monic) (hann : ∀ f, L (R * f) = 0) :
    (polynomialGram L P Q).rank ≤ R.natDegree := by
  by_cases hR1 : R = 1
  · have hL (f : ℚ[X]) : L f = 0 := by simpa [hR1] using hann f
    have he : polynomialGram L P Q = 0 := by ext i j; exact hL _
    simp [he]
  let U : Matrix (Fin k) (Fin R.natDegree) ℚ := fun i l => (P i %ₘ R).coeff l.val
  let V : Matrix (Fin R.natDegree) (Fin k) ℚ := fun l j => L (X ^ l.val * Q j)
  have he : polynomialGram L P Q = U * V := by
    ext i j
    have hmod : L ((P i %ₘ R) * Q j) = L (P i * Q j) := by
      have h := congrArg (fun f => L (f * Q j)) (Polynomial.modByMonic_add_div (P i) R)
      simpa only [add_mul, mul_assoc, map_add, hann, add_zero] using h
    change L (P i * Q j) = _
    rw [← hmod, (P i %ₘ R).as_sum_range_C_mul_X_pow'
      (Polynomial.natDegree_modByMonic_lt _ hR hR1)]
    simp only [Finset.sum_mul, map_sum, ← Fin.sum_univ_eq_sum_range, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro l _
    change L (C ((P i %ₘ R).coeff l.val) * X ^ l.val * Q j) = _
    rw [mul_assoc, ← smul_eq_C_mul, map_smul]
    rfl
  rw [he]
  exact (Matrix.rank_mul_le_left U V).trans (by simpa using Matrix.rank_le_card_width U)

theorem polynomialGram_det_zero_of_capacity {k : ℕ} (L : ℚ[X] →ₗ[ℚ] ℚ)
    (P Q : Fin k → ℚ[X]) (R : ℚ[X]) (hR : R.Monic) (hann : ∀ f, L (R * f) = 0)
    (hk : R.natDegree < k) : (polynomialGram L P Q).det = 0 := by
  by_contra hd
  have hr := polynomialGram_rank_le_annihilator L P Q R hR hann
  rw [Matrix.rank_of_det_ne_zero hd, Fintype.card_fin] at hr
  omega

end Beta38.Arith.LO
