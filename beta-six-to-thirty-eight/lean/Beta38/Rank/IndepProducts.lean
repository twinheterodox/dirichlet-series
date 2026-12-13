module

/- Adapted from beta-4-22-irrationality, Beta22/Rank/IndepProducts.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Rank.IndepLaurent

@[expose] public section

noncomputable section

namespace Beta38.Rank.IN

open Polynomial Beta38

variable {K : Type*} [Field K] [CharZero K]

set_option linter.unusedSectionVars false

def hprod (s : Finset ℤ) : K[X] := ∏ c ∈ s, (X - C (halfPt c : K))

theorem halfPt_injective : Function.Injective (halfPt : ℤ → K) := by
  intro c d h
  simp only [halfPt, add_left_inj, Int.cast_inj] at h
  exact h

theorem hprod_monic (s : Finset ℤ) : (hprod (K := K) s).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)

theorem hprod_natDegree (s : Finset ℤ) : (hprod (K := K) s).natDegree = s.card := by
  rw [hprod, Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
  simp

theorem halfPt_ne_int (c m : ℤ) : (halfPt c : K) ≠ (m : K) := by
  intro h
  simp only [halfPt] at h
  have h2 : ((2 * c + 1 : ℤ) : K) = ((2 * m : ℤ) : K) := by push_cast; linear_combination 2 * h
  have h3 := Int.cast_injective (α := K) h2
  omega

theorem hprod_eval_int_ne_zero (s : Finset ℤ) (m : ℤ) : (hprod (K := K) s).eval (m : K) ≠ 0 := by
  rw [hprod, Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro c _
  simpa [sub_eq_zero] using (halfPt_ne_int (K := K) c m).symm

theorem hprod_dvd_of_subset {s t : Finset ℤ} (h : s ⊆ t) : hprod (K := K) s ∣ hprod t :=
  Finset.prod_dvd_prod_of_subset _ _ _ h

theorem hprod_union {s t : Finset ℤ} (h : Disjoint s t) :
    hprod (K := K) (s ∪ t) = hprod s * hprod t := Finset.prod_union h

theorem Ico_int_top (a b : ℤ) (h : a ≤ b) : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
  ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega

theorem Ico_int_bot (a b : ℤ) (h : a ≤ b) : Finset.Ico (a - 1) b = insert (a - 1) (Finset.Ico a b) := by
  ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega

theorem hprod_insert {s : Finset ℤ} {c : ℤ} (h : c ∉ s) :
    hprod (K := K) (insert c s) = (X - C (halfPt c : K)) * hprod s := Finset.prod_insert h

theorem Dhpoly_eq (a : ℕ) : Dhpoly (K := K) a = hprod (Finset.Ico (-(a : ℤ)) a) := by
  induction a with
  | zero => simp [Dhpoly, hprod]
  | succ a ih =>
    rw [Dhpoly, Finset.prod_range_succ, ← Dhpoly, ih]
    have e1 : Finset.Ico (-((a + 1 : ℕ) : ℤ)) ((a + 1 : ℕ) : ℤ) =
        insert (-(a : ℤ) - 1) (insert (a : ℤ) (Finset.Ico (-(a : ℤ)) a)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; push_cast; omega
    rw [e1, hprod_insert (by simp only [Finset.mem_insert, Finset.mem_Ico]; omega),
      hprod_insert (by simp)]
    simp only [halfPt]
    push_cast
    rw [map_pow]
    have key : ∀ y : K[X], (X - C (-(a : K) - 1 + 1 / 2)) * ((X - C ((a : K) + 1 / 2)) * y) =
        (X ^ 2 - C ((a : K) + 1 / 2) ^ 2) * y := by
      intro y
      rw [show (-(a : K) - 1 + 1 / 2) = -((a : K) + 1 / 2) by ring, map_neg]
      ring
    rw [key, mul_comm]

def DhTrim (a : ℕ) : K[X] := hprod (Finset.Ico (1 - (a : ℤ)) a)

theorem Dhpoly_trim (a : ℕ) (ha : 1 ≤ a) :
    Dhpoly (K := K) a = (X + C ((a : K) - 1 / 2)) * DhTrim a := by
  rw [Dhpoly_eq, DhTrim]
  have e : Finset.Ico (-(a : ℤ)) a = insert (-(a : ℤ)) (Finset.Ico (1 - (a : ℤ)) a) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [e, hprod_insert (by simp only [Finset.mem_Ico]; omega)]
  congr 1
  simp only [halfPt]
  push_cast
  rw [show -(a : K) + 1 / 2 = -((a : K) - 1 / 2) by ring, map_neg, sub_neg_eq_add]

theorem taylor_prod_int (r : K) (s : Finset ℤ) (f : ℤ → K[X]) :
    (∏ i ∈ s, f i).taylor r = ∏ i ∈ s, (f i).taylor r := by
  have h := map_prod (Polynomial.taylorAlgHom r) f s
  exact h

theorem hprod_taylor_one (lo hi : ℤ) :
    (hprod (K := K) (Finset.Ico lo hi)).taylor 1 = hprod (Finset.Ico (lo - 1) (hi - 1)) := by
  rw [hprod, taylor_prod_int]
  have h : ∀ c : ℤ, (X - C (halfPt c : K)).taylor 1 = X - C (halfPt (c + (-1)) : K) := by
    intro c
    rw [map_sub, Polynomial.taylor_X, Polynomial.taylor_C, halfPt, halfPt]
    push_cast
    rw [show ((c : K) + -1 + 1 / 2) = ((c : K) + 1 / 2) - 1 by ring, map_sub, map_one]
    ring
  simp_rw [h]
  rw [Finset.prod_Ico_add' (fun c => (X - C (halfPt c : K))) lo hi (-1)]
  rfl

theorem DhTrim_shift (a : ℕ) (ha : 1 ≤ a) :
    (DhTrim (K := K) a).taylor 1 * (X - C ((a : K) - 1 / 2)) = Dhpoly a := by
  rw [DhTrim, hprod_taylor_one, Dhpoly_eq]
  have e : Finset.Ico (-(a : ℤ)) a = insert ((a : ℤ) - 1) (Finset.Ico (-(a : ℤ)) (a - 1)) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [e, hprod_insert (by simp only [Finset.mem_Ico]; omega),
    show (1 - (a : ℤ) - 1) = -(a : ℤ) by ring]
  rw [mul_comm]
  congr 2
  simp only [halfPt]
  push_cast
  ring

theorem DhTrim_monic (a : ℕ) : (DhTrim (K := K) a).Monic := hprod_monic _

theorem DhTrim_natDegree (a : ℕ) : (DhTrim (K := K) a).natDegree = 2 * a - 1 := by
  rw [DhTrim, hprod_natDegree, Int.card_Ico]
  omega

theorem Dhpoly_monic (a : ℕ) : (Dhpoly (K := K) a).Monic := by
  rw [Dhpoly_eq]; exact hprod_monic _

theorem Dhpoly_natDegree (a : ℕ) : (Dhpoly (K := K) a).natDegree = 2 * a := by
  rw [Dhpoly_eq, hprod_natDegree, Int.card_Ico]
  omega

theorem Icc_eq_Ico (b : ℕ) : Finset.Icc (-(b : ℤ)) b = Finset.Ico (-(b : ℤ)) (b + 1) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega

theorem Dpoly_monic (b : ℕ) : (Dpoly (K := K) b).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_add_C _)

theorem Dpoly_natDegree (b : ℕ) : (Dpoly (K := K) b).natDegree = 2 * b + 1 := by
  rw [Dpoly, Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_add_C _)]
  simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, smul_eq_mul, mul_one, Int.card_Icc]
  omega

theorem Dpoly_shift (b : ℕ) :
    (Dpoly (K := K) b).taylor 1 * (X - C (b : K)) = Dpoly b * (X + C ((b : K) + 1)) := by
  rw [Dpoly, taylor_prod_int]
  have h : ∀ j : ℤ, (X + C (j : K)).taylor 1 = X + C (((j + 1 : ℤ)) : K) := by
    intro j
    rw [map_add, Polynomial.taylor_X, Polynomial.taylor_C]
    push_cast
    rw [map_add, map_one]
    ring
  simp_rw [h]
  rw [Icc_eq_Ico, Finset.prod_Ico_add' (fun j : ℤ => (X + C (j : K))) _ _ (1 : ℤ)]
  have e1 : Finset.Ico (-(b : ℤ) + 1) ((b : ℤ) + 1 + 1) =
      Finset.Ico (-(b : ℤ) + 1) ((b : ℤ) + 1 + 1) := rfl
  have eL : Finset.Ico (-(b : ℤ)) ((b : ℤ) + 1 + 1) =
      insert (-(b : ℤ)) (Finset.Ico (-(b : ℤ) + 1) ((b : ℤ) + 1 + 1)) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have eR : Finset.Ico (-(b : ℤ)) ((b : ℤ) + 1 + 1) =
      insert ((b : ℤ) + 1) (Finset.Ico (-(b : ℤ)) ((b : ℤ) + 1)) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hL := congrArg (fun s : Finset ℤ => ∏ j ∈ s, (X + C (j : K))) eL
  have hR := congrArg (fun s : Finset ℤ => ∏ j ∈ s, (X + C (j : K))) eR
  rw [Finset.prod_insert (by simp), ] at hL
  rw [Finset.prod_insert (by simp)] at hR
  rw [mul_comm, mul_comm (∏ j ∈ Finset.Ico (-(b : ℤ)) ((b : ℤ) + 1), (X + C (j : K)))]
  have hb1 : (X + C (((-(b : ℤ) : ℤ)) : K)) = X - C (b : K) := by
    push_cast; rw [map_neg, sub_eq_add_neg]
  have hb2 : (X + C ((((b : ℤ) + 1 : ℤ)) : K)) = X + C ((b : K) + 1) := by push_cast; rfl
  rw [← hb1, ← hb2, ← hL, hR]

theorem Dpoly_succ_factor (b : ℕ) : ∃ R : K[X], Dpoly (b + 1) = (X - C ((b : K) + 1)) * R := by
  have hmem : (-((b + 1 : ℕ) : ℤ)) ∈ Finset.Icc (-((b + 1 : ℕ) : ℤ)) ((b + 1 : ℕ) : ℤ) := by
    simp only [Finset.mem_Icc]; omega
  obtain ⟨R, hR⟩ := Finset.dvd_prod_of_mem (fun j : ℤ => (X + C (j : K))) hmem
  refine ⟨R, ?_⟩
  rw [Dpoly, hR]
  congr 1
  push_cast
  rw [map_neg, sub_eq_add_neg]

end Beta38.Rank.IN
