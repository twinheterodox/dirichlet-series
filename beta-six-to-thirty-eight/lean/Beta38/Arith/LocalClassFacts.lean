module

/- Adapted from beta-4-22-irrationality, Beta22/Arith/LocalClassFacts.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Arith.LocalTestChart

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Beta38.Arith.LO

open Polynomial Finset

variable {p : ℕ} [Fact p.Prime]

theorem dvd_two_mul_iff (hp2 : p ≠ 2) (x : ℤ) : (p : ℤ) ∣ 2 * x ↔ (p : ℤ) ∣ x := by
  constructor
  · intro h
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
    rcases hpz.dvd_or_dvd h with h2 | h2
    · exfalso
      have h3 : (p : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) h2
      have := (Fact.out : p.Prime).two_le
      omega
    · exact h2
  · intro h; exact h.mul_left 2

theorem dvd_congr' {x y : ℤ} (h : (p : ℤ) ∣ x - y) : (p : ℤ) ∣ x ↔ (p : ℤ) ∣ y := by
  constructor
  · intro hx; have := dvd_sub hx h; simpa using this
  · intro hy; have := dvd_add h hy; simpa using this

theorem key_cases (hp2 : p ≠ 2) (c : ℤ) :
    (p : ℤ) ∣ 2 * c + 1 - 2 * (key p c : ℤ) ∨ (p : ℤ) ∣ 2 * c + 1 + 2 * (key p c : ℤ) := by
  have hodd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp2
  have h1 := res_spec p hodd c
  have h2 := res_lt p (by omega) c
  unfold key
  rcases le_total (res p c) (p - res p c) with h | h
  · rw [min_eq_left h]; left
    convert h1.neg_right using 1; ring
  · rw [min_eq_right h]; right
    have e : ((p - res p c : ℕ) : ℤ) = p - res p c := by omega
    rw [e]
    convert (dvd_mul_right (p : ℤ) 2).sub h1 using 1; ring

theorem mem_classSet {n ρ : ℕ} {c : ℤ} : c ∈ classSet p n ρ ↔ c ∈ win n ∧ key p c = ρ := by
  simp [classSet]

theorem Zcnt_eq (hp2 : p ≠ 2) (n : ℕ) (c : ℤ) : Zcnt p n c = Zc p n (key p c) := by
  unfold Zcnt Zc
  have hk := key_cases hp2 c
  generalize key p c = ρ at hk ⊢
  rcases hk with h | h
  · refine Finset.card_bij' (fun j _ => -j) (fun m _ => -m) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [mem_filter, mem_Icc] at hj ⊢
      refine ⟨by omega, ?_⟩
      rw [Int.modEq_iff_dvd]
      have h3 : (p : ℤ) ∣ 2 * (j + ρ) := (dvd_congr' (by convert h using 1; ring)).mp hj.2
      have h4 := (dvd_two_mul_iff hp2 _).mp h3
      convert h4 using 1; ring
    · intro m hm
      simp only [mem_filter, mem_Icc] at hm ⊢
      refine ⟨by omega, ?_⟩
      have h3 := Int.modEq_iff_dvd.mp hm.2
      have h4 : (p : ℤ) ∣ 2 * (-m + ρ) := ((dvd_two_mul_iff hp2 _).mpr (by convert h3 using 1; ring))
      exact (dvd_congr' (by convert h using 1; ring)).mpr h4
    · intro j _; simp
    · intro m _; simp
  · congr 1
    apply Finset.filter_congr
    intro j _
    rw [Int.modEq_iff_dvd]
    rw [dvd_congr' (x := 2 * c + 1 + 2 * j) (y := 2 * (j - ρ)) (by convert h using 1; ring),
      dvd_two_mul_iff hp2, ← dvd_neg]
    ring_nf

theorem Pcnt_eq (hp2 : p ≠ 2) (n : ℕ) (c : ℤ) : Pcnt p n c = Pc p n (key p c) := by
  unfold Pcnt Pc poleCount
  have hk := key_cases hp2 c
  generalize key p c = ρ at hk ⊢
  apply sum_congr rfl
  intro i _
  rcases hk with h | h
  · apply congrArg
    apply Finset.filter_congr
    intro c' _
    rw [Int.modEq_iff_dvd, ← dvd_two_mul_iff hp2,
      dvd_congr' (x := 2 * (c' - c)) (y := 2 * c' + 1 - 2 * (ρ : ℤ)) (by convert h.neg_right using 1; ring),
      ← dvd_neg]
    ring_nf
  · refine Finset.card_bij' (fun c' _ => -1 - c') (fun c' _ => -1 - c') ?_ ?_ ?_ ?_
    · intro c' hc'
      simp only [mem_filter, mem_Ico] at hc' ⊢
      refine ⟨by omega, ?_⟩
      rw [Int.modEq_iff_dvd]
      have h3 := (dvd_two_mul_iff hp2 _).mpr hc'.2
      exact (dvd_congr' (by convert h.neg_right using 1; ring)).mp h3
    · intro c' hc'
      simp only [mem_filter, mem_Ico] at hc' ⊢
      refine ⟨by omega, ?_⟩
      have h3 := Int.modEq_iff_dvd.mp hc'.2
      have h4 : (p : ℤ) ∣ 2 * (-1 - c' - c) := (dvd_congr' (by convert h.neg_right using 1; ring)).mpr h3
      exact (dvd_two_mul_iff hp2 _).mp h4
    · intro c' _; ring
    · intro c' _; ring

theorem node_unique (hp2 : p ≠ 2) (n : ℕ) (c c' : ℤ) (hc : c ∈ blk n 0) (hc' : c' ∈ blk n 0)
    (hnode : nodes p n (key p c) ≤ 1) (hd : (p : ℤ) ∣ c' - c) : c' = c := by
  unfold nodes poleCount at hnode
  have hk := key_cases hp2 c
  generalize key p c = ρ at hk hnode
  have hone := Finset.card_le_one.mp hnode
  simp only [mem_Ico] at hc hc'
  rcases hk with h | h
  · have m1 : c ∈ (Ico (-(aN n 0 : ℤ)) (aN n 0)).filter (fun x => 2 * x + 1 ≡ 2 * (ρ : ℤ) [ZMOD p]) := by
      simp only [mem_filter, mem_Ico, Int.modEq_iff_dvd]
      exact ⟨hc, by convert h.neg_right using 1; ring⟩
    have m2 : c' ∈ (Ico (-(aN n 0 : ℤ)) (aN n 0)).filter (fun x => 2 * x + 1 ≡ 2 * (ρ : ℤ) [ZMOD p]) := by
      simp only [mem_filter, mem_Ico, Int.modEq_iff_dvd]
      refine ⟨hc', ?_⟩
      have h3 := (dvd_two_mul_iff hp2 _).mpr hd
      exact (dvd_congr' (by convert h using 1; ring)).mp (h3.neg_right)
    exact (hone _ m2 _ m1)
  · have m1 : -1 - c ∈ (Ico (-(aN n 0 : ℤ)) (aN n 0)).filter (fun x => 2 * x + 1 ≡ 2 * (ρ : ℤ) [ZMOD p]) := by
      simp only [mem_filter, mem_Ico, Int.modEq_iff_dvd]
      exact ⟨by omega, by convert h using 1; ring⟩
    have m2 : -1 - c' ∈ (Ico (-(aN n 0 : ℤ)) (aN n 0)).filter (fun x => 2 * x + 1 ≡ 2 * (ρ : ℤ) [ZMOD p]) := by
      simp only [mem_filter, mem_Ico, Int.modEq_iff_dvd]
      refine ⟨by omega, ?_⟩
      have h3 := (dvd_two_mul_iff hp2 _).mpr hd
      exact (dvd_congr' (by convert h.neg_right using 1; ring)).mp h3
    have := hone _ m2 _ m1
    omega

theorem blk_sub_blk0 (n : ℕ) (i : Fin 34) {c : ℤ} (hc : c ∈ blk n i) : c ∈ blk n 0 := by
  have h1 := aN_le_a1 n i
  have h2 := aN_zero n
  simp only [mem_Ico] at hc ⊢
  omega

theorem OrdGe.factor (a : ℚ) (Q : ℚ[X]) : OrdGe a 1 (algebraMap ℚ[X] (RatFunc ℚ) ((X - C a) * Q)) := by
  rw [map_mul]
  simpa using (OrdGe.linear_self a).mul (OrdGe.polynomial a Q)

theorem OrdGe.prod_erase {s : Finset ℤ} {a : ℚ} (f : ℤ → RatFunc ℚ) (x : ℤ) (hx : x ∈ s) (k : ℤ)
    (hk : OrdGe a k (f x)) (hrest : ∀ y ∈ s, y ≠ x → OrdGe a 0 (f y)) : OrdGe a k (∏ y ∈ s, f y) := by
  rw [← mul_prod_erase s f hx]
  have := hk.mul (OrdGe.prod (s.erase x) (fun _ => 0) f
    (fun y hy => hrest y (mem_erase.mp hy).2 (mem_erase.mp hy).1))
  simpa using this

theorem testRat_ordGe (n : ℕ) (c : ℤ) (k : ℤ) (P : ℚ[X])
    (hP : OrdGe (halfPt c) k (algebraMap ℚ[X] (RatFunc ℚ) (P.comp (X ^ 2)))) :
    OrdGe (halfPt c) (k - ∑ i, (if c ∈ blk n i then 1 else 0)) (testRat n P) := by
  rw [testRat_factor]
  have hden : OrdGe (halfPt c) (-∑ i, (if c ∈ blk n i then (1 : ℤ) else 0))
      (∏ i, ∏ c' ∈ Ico (-(aN n i : ℤ)) (aN n i), (algebraMap ℚ[X] (RatFunc ℚ) (X - C (halfPt c')))⁻¹) := by
    rw [← sum_neg_distrib]
    apply OrdGe.prod
    intro i _
    split_ifs with hc
    · exact OrdGe.prod_erase _ c hc _ (OrdGe.inv_self (halfPt c))
        (fun c' _ hne => OrdGe.inv_linear _ _ (fun h => hne (halfPt_injective h)))
    · have h := OrdGe.prod (a := halfPt c) (Ico (-(aN n i : ℤ)) (aN n i)) (fun _ => 0) _
        (fun c' hc' => OrdGe.inv_linear _ _ (fun h => hc (by
          have e : c' = c := halfPt_injective h
          exact e ▸ hc')))
      simpa using h
  have h := (((OrdGe.const (halfPt c) (normConst n : ℚ)).mul ((OrdGe.polynomial (halfPt c)
    (∏ j ∈ Icc (-(bN n : ℤ)) (bN n), (X + C (j : ℚ)))).pow 5)).mul hP).mul hden
  rw [map_prod] at h
  convert h using 1
  ring

theorem kap_eq_zero_of_ordGe {n : ℕ} {P : ℚ[X]} {c : ℤ} (h : OrdGe (halfPt c) 0 (testRat n P)) (l : ℕ)
    (hl : 1 ≤ l) : kap n P c l = 0 :=
  h _ (by omega)

theorem kap_eq_zero_of_not_pole (n : ℕ) (P : ℚ[X]) (c : ℤ) (hc : c ∉ blk n 0) (l : ℕ) (hl : 1 ≤ l) :
    kap n P c l = 0 := by
  apply kap_eq_zero_of_ordGe _ l hl
  have h := testRat_ordGe n c 0 P (OrdGe.polynomial _ _)
  have hs : ∑ i, (if c ∈ blk n i then (1 : ℤ) else 0) = 0 :=
    sum_eq_zero (fun i _ => ite_eq_right (fun h' => hc (blk_sub_blk0 n i h')))
  rw [hs] at h
  simpa using h

theorem Ann_comp (n ρ : ℕ) :
    (Ann p n ρ).comp (X ^ 2) = ∏ i, ∏ c ∈ (blk n i).filter (fun c => (p : ℤ) ∣ 2 * c + 1 - 2 * (ρ : ℤ)),
      ((X - C (halfPt c)) * (X - C (-halfPt c))) := by
  unfold Ann
  simp only [Polynomial.prod_comp]
  apply prod_congr rfl; intro i _
  apply prod_congr rfl; intro c _
  simpa using Q_comp (halfPt c) 1

theorem Ann_monic (n ρ : ℕ) : (Ann p n ρ).Monic :=
  monic_prod_of_monic _ _ (fun _i _ => monic_prod_of_monic _ _ (fun _c _ => monic_X_sub_C _))

theorem Ann_natDegree (n ρ : ℕ) : (Ann p n ρ).natDegree = Pc p n ρ := by
  unfold Ann Pc poleCount
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_prod_of_monic _ _ (fun c _ => monic_X_sub_C _))]
  apply sum_congr rfl; intro i _
  rw [natDegree_prod_of_monic _ _ (fun c _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one]
  congr 1
  apply filter_congr
  intro c _
  rw [Int.modEq_iff_dvd, ← dvd_neg]
  ring_nf

theorem PhiL_Ann (hp2 : p ≠ 2) (n : ℕ) (z : Fin 17 → ℚ) (ρ : ℕ) (f : ℚ[X]) :
    PhiL p n z ρ (Ann p n ρ * f) = 0 := by
  simp only [PhiL, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
  apply sum_eq_zero; intro c hc
  apply sum_eq_zero; intro l hl
  have hl1 : 1 ≤ l := (mem_Icc.mp hl).1
  have hkey := (mem_classSet.mp hc).2
  suffices h : OrdGe (halfPt c) 0 (testRat n (Ann p n ρ * f)) by
    have h0 := kap_eq_zero_of_ordGe h l hl1
    simp only [kap] at h0
    rw [h0, mul_zero]
  have hA : OrdGe (halfPt c) (∑ i, (if c ∈ blk n i then 1 else 0))
      (algebraMap ℚ[X] (RatFunc ℚ) ((Ann p n ρ).comp (X ^ 2))) := by
    rw [Ann_comp, map_prod]
    apply OrdGe.prod
    intro i _
    rw [map_prod]
    split_ifs with hci
    · -- the factor of `c` (or of its mirror) vanishes at `c + ½`
      rcases key_cases hp2 c with h | h
      · have hm : c ∈ (blk n i).filter (fun c => (p : ℤ) ∣ 2 * c + 1 - 2 * (ρ : ℤ)) :=
          mem_filter.mpr ⟨hci, by rw [← hkey]; exact h⟩
        exact OrdGe.prod_erase _ c hm _ (OrdGe.factor (halfPt c) (X - C (-halfPt c)))
          (fun c' _ _ => OrdGe.polynomial (halfPt c) ((X - C (halfPt c')) * (X - C (-halfPt c'))))
      · have hm : -1 - c ∈ (blk n i).filter (fun c => (p : ℤ) ∣ 2 * c + 1 - 2 * (ρ : ℤ)) := by
          refine mem_filter.mpr ⟨by simp only [mem_Ico] at hci ⊢; omega, ?_⟩
          rw [← hkey]; convert h.neg_right using 1; ring
        have he : -halfPt (-1 - c) = (halfPt c : ℚ) := by simp only [halfPt]; push_cast; ring
        refine OrdGe.prod_erase _ (-1 - c) hm _ ?_
          (fun c' _ _ => OrdGe.polynomial (halfPt c) ((X - C (halfPt c')) * (X - C (-halfPt c'))))
        have h1 := OrdGe.factor (halfPt c) (X - C (halfPt (-1 - c)))
        have e2 : (X - C (halfPt (K := ℚ) (-1 - c))) * (X - C (-halfPt (K := ℚ) (-1 - c))) =
            (X - C (halfPt (K := ℚ) c)) * (X - C (halfPt (K := ℚ) (-1 - c))) := by rw [he, mul_comm]
        show OrdGe (halfPt c) 1 (algebraMap ℚ[X] (RatFunc ℚ)
          ((X - C (halfPt (K := ℚ) (-1 - c))) * (X - C (-halfPt (K := ℚ) (-1 - c)))))
        rw [e2]
        exact h1
    · have h1 := OrdGe.prod (a := halfPt c) ((blk n i).filter (fun c => (p : ℤ) ∣ 2 * c + 1 - 2 * (ρ : ℤ)))
        (fun _ => 0) (fun c' => algebraMap ℚ[X] (RatFunc ℚ) ((X - C (halfPt c')) * (X - C (-halfPt c'))))
        (fun c' _ => OrdGe.polynomial (halfPt c) ((X - C (halfPt c')) * (X - C (-halfPt c'))))
      rw [sum_const_zero] at h1
      exact h1
  have h := testRat_ordGe n c (∑ i, (if c ∈ blk n i then (1 : ℤ) else 0)) (Ann p n ρ * f) (by
    rw [mul_comp, map_mul]
    have h2 := hA.mul (OrdGe.polynomial (halfPt c) (f.comp (X ^ 2)))
    rw [add_zero] at h2
    exact h2)
  rwa [sub_self] at h

end Beta38.Arith.LO
