module

public import PoweredBeta.Track
public import PoweredBeta.Dilation
public import PoweredBeta.Denominator

@[expose] public section

namespace PoweredBeta

open Finset PowerSeries BetaCommon
noncomputable section
variable {p : ℕ} [Fact p.Prime] {N : ℕ}

omit [Fact p.Prime] in
theorem map_one_at (i : ℕ) (P : Polynomial ℚ) : localMap 1 i P = atPoint (-2*(i:ℚ)) P := by
  simp only [localMap, RingHom.comp_apply, Nat.cast_one, rescale_one, RingHom.id_apply]

theorem tracked_denominator (hp : 2 < p) (N S : ℕ) :
    Tracks p (N*S)
      (fun i : Pole N ↦ localMap p (i.val*p) (otherPoleFactors polePoint S (selected p N i)))
      (fun i : Pole N ↦ localMap 1 i.val (otherPoleFactors polePoint S i)) := by
  let R := (univ : Finset (Pole (N*p))) \ univ.map (selected p N)
  let U (j : Pole (N*p)) (i : Pole N) :=
    localMap p (i.val*p) (Polynomial.X - Polynomial.C (polePoint j))
  have hU (j : Pole (N*p)) (hj : j ∈ R) : Tracks p 0 (U j) (fun _ ↦ 1) := by
    have hn : ¬ p ∣ j.val := by
      rintro ⟨k,hk⟩
      have hle : k ≤ N := Nat.le_of_mul_le_mul_right
        (show k*p ≤ N*p by rw [mul_comm, ← hk]; exact Nat.le_of_lt_succ j.isLt)
        (Fact.out : p.Prime).pos
      exact (mem_sdiff.mp hj).2 (mem_map.mpr ⟨⟨k,Nat.lt_succ_of_le hle⟩,mem_univ _,
        Fin.ext ((mul_comm k p).trans hk.symm)⟩)
    have h := Tracks.unit_factor (p := p) (a := 2*(j.val:ℤ))
      (by rw [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, localNorm_mul, localNorm_two hp,
        localNorm_nat_unit hn, one_mul]) (fun i : Pole N ↦ -2*(i.val:ℤ))
    convert h using 1
    funext i
    dsimp only [U]
    rw [local_pole]
    congr 1
    push_cast
    ring
  have hr := (Tracks.prod R U (fun _ _ ↦ 1) (fun _ ↦ 0) hU).pow S
  simp only [sum_const_zero, zero_mul, prod_const_one, one_pow] at hr
  have hsplit (i : Pole N) : (univ : Finset (Pole (N*p))).erase (selected p N i) =
      R ∪ (univ.erase i).map (selected p N) := by
    rw [map_erase]
    ext j
    simp only [R,mem_union,mem_sdiff,mem_univ,true_and,mem_erase,and_true]
    by_cases he : j = selected p N i
    · subst j; simp
    · tauto
  have hdis (i : Pole N) : Disjoint R ((univ.erase i).map (selected p N)) := by
    refine Finset.disjoint_left.mpr fun j hj hk ↦ (mem_sdiff.mp hj).2 ?_
    obtain ⟨k,_,rfl⟩ := mem_map.mp hk
    exact mem_map.mpr ⟨k, mem_univ _, rfl⟩
  have hs (i k : Pole N) : U (selected p N k) i =
      C (p:ℚ) * localMap 1 i.val (Polynomial.X - Polynomial.C (polePoint k)) := by
    simp only [U,local_pole]
    rw [← Tracks.lin_scale]
    congr 1
    change 2 * (↑(k.val*p:ℕ) - ↑(i.val*p:ℕ)) = (p:ℤ)*(2*((k.val:ℤ)-i.val))
    push_cast
    ring
  have he (i : Pole N) :
      localMap p (i.val*p) (otherPoleFactors polePoint S (selected p N i)) =
      (∏ j ∈ R, U j i)^S * (C ((p:ℚ)^(N*S)) *
        localMap 1 i.val (otherPoleFactors polePoint S i)) := by
    simp only [otherPoleFactors, poleFactor, map_prod, map_pow]
    rw [hsplit, prod_union (hdis i), prod_map, prod_pow]
    change (∏ j ∈ R, U j i)^S * (∏ k ∈ univ.erase i, U (selected p N k) i ^ S) = _
    simp only [hs, mul_pow, prod_mul_distrib, prod_const, card_erase_of_mem (mem_univ i),
      card_univ, Fintype.card_fin, Nat.add_sub_cancel, ← pow_mul, mul_comm S N]
  simp only [he]
  simpa only [zero_add, one_mul] using hr.mul (Tracks.exact_scale (p := p) (k := N*S)
    (B := fun i : Pole N ↦ localMap 1 i.val (otherPoleFactors polePoint S i))
    (A := fun i ↦ C ((p:ℚ)^(N*S)) * localMap 1 i.val (otherPoleFactors polePoint S i))
    (fun _ ↦ rfl))

end
end PoweredBeta
