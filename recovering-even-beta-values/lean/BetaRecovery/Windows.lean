module

public import BetaRecovery.Columns

@[expose] public section
noncomputable section
namespace BetaRecovery

open Matrix Polynomial Finset

theorem invert_rows (t u : Table) (P Q : ℚ[X]) {d e : ℕ} (h k : ℕ)
    (hd : P.natDegree = d) (he : Q.natDegree = e) (hc : IsCoprime P Q)
    (hp : presents t P) (hq : ∀ j, ∃ s : ℚ, J u (j+k) = (s:ℝ) + row Q j) :
    recovers P Q d e h (observations t u d e h k) := by
  choose r hr using rational_error t P hp
  choose s hs using hq
  let a : Fin (e+d) → ℚ := Fin.append (fun i : Fin e => r (h+i.val))
    (fun i : Fin d => s (h+i.val))
  have inv := invertible hd he hc h
  have eq : observations t u d e h k = endpoint a +
      act (transform P Q d e h) (window h (e+d)) := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · have hcol := column P Q P d e h i.val d (Fin.castAdd d i) hd (by omega)
        (first_rows P Q d e i)
      simp only [observations, endpoint, a, Pi.add_apply, Fin.append_left, hcol, hr]
    · have hcol := column P Q Q d e h i.val e (Fin.natAdd e i) he (by omega)
        (second_rows P Q d e i)
      simp only [observations, endpoint, a, Pi.add_apply, Fin.append_right, hcol, hs]
  exact ⟨inv, a, eq, (inverse_affine _ inv _ _ _).mp eq⟩

/-- Lemma 3. Every window of consecutive even derivative sums gives
an invertible rational affine transformation of the beta values. -/
theorem recovery (t u : Table) (P Q : ℚ[X]) (hp : presents t P) (hq : presents u Q)
    (d e : ℕ) (hd : P.natDegree = d) (he : Q.natDegree = e)
    (hc : IsCoprime P Q) (h : ℕ) :
    recovers P Q d e h (observations t u d e h 0) :=
  invert_rows t u P Q h 0 hd he hc hp (rational_error u Q hq)

/-- The 34 plus 16 case, including the first row at order zero. -/
theorem fifty_values (t u : Table) (P Q : ℚ[X]) (hp : presents t P) (hq : presents u Q)
    (hd : P.natDegree = 16) (he : Q.natDegree = 34) (hc : IsCoprime P Q) :
    (∀ h, recovers P Q 16 34 h (observations t u 16 34 h 0)) ∧
    ∃ a : Fin 50 → ℚ, beta 2 = ∑ j : Fin 50, ((transform P Q 16 34 0)⁻¹ 0 j : ℝ) *
      (observations t u 16 34 0 0 j - a j) := by
  have res := recovery t u P Q hp hq 16 34 hd he hc
  obtain ⟨a,ha,_⟩ := (res 0).2
  exact ⟨res, a, catalan hd he hc a _ ha⟩

theorem row_shift (P : ℚ[X]) (ne : P ≠ 0) (h : ℕ) : row (X * P) h = row P (h+1) := by
  unfold row
  rw [natDegree_X_mul ne, sum_range_succ']
  simp only [coeff_X_mul, coeff_X_mul_zero, Rat.cast_zero, zero_mul, add_zero]
  exact sum_congr rfl fun j _ => by rw [show h+(j+1) = h+1+j by omega]

theorem order_recovery (t u : Table) (P Q : ℚ[X]) (hp : presents t P) (hq : presents u Q)
    (hd : P.natDegree = 16) (he : Q.natDegree = 34) (hc : IsCoprime P Q)
    (h0 : P.coeff 0 ≠ 0) (h : ℕ) :
    recovers P (X*Q) 16 35 h (observations t u 16 35 h 1) := by
  have ne : Q ≠ 0 := by intro e; simp [e] at he
  refine invert_rows t u P (X*Q) h 1 hd (by rw [natDegree_X_mul ne, he])
    (shifted_coprime hc h0) hp ?_
  intro j
  rw [row_shift _ ne]
  exact rational_error u Q hq (j+1)

/-- The 35 plus 16 window, starting at orders two and four. -/
theorem original_orders (t u : Table) (P Q : ℚ[X]) (hp : presents t P) (hq : presents u Q)
    (hd : P.natDegree = 16) (he : Q.natDegree = 34) (hc : IsCoprime P Q)
    (h0 : P.coeff 0 ≠ 0) :
    recovers P (X*Q) 16 35 1 (observations t u 16 35 1 1) :=
  order_recovery t u P Q hp hq hd he hc h0 1

end BetaRecovery
