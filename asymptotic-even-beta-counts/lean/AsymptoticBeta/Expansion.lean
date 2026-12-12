module

public import AsymptoticBeta.PairingPoles
public import AsymptoticBeta.Basis
public import AsymptoticBeta.GridPoly

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Polynomial Finset BetaCommon
variable {s n a b : ℕ} {T : Finset ℚ} {A : ℕ}

def topPoly (T : Finset ℚ) (s A n a b : ℕ) :=
  C ((n.factorial:ℚ)^s) * (gridPoly T n A * basis n a * basis n b)

theorem topPoly_degree (hd : n*T.card + a + b < n*s) :
    (topPoly T s A n a b).degree < ((n+1)*s:ℕ) := by
  apply degree_le_natDegree.trans_lt
  apply WithBot.coe_lt_coe.mpr
  apply (natDegree_mul_le ..).trans_lt
  rw [natDegree_C,zero_add]
  apply (natDegree_mul_le ..).trans_lt
  have h := (natDegree_mul_le (p := gridPoly T n A) (q := basis n a)).trans
    (Nat.add_le_add (gridPoly_degree ..) (basis_degree ..))
  have h' := basis_degree n b
  norm_cast
  rw [Nat.add_mul]; omega

theorem expansion_exists (Q : Finset ℕ) (hn : 0 < n)
    (hd : n*(fractions Q).card + a + b < n*s) :
    ∃ c : Table n s, Expands (topPoly (fractions Q) s (normalizingFactor Q) n a b) c ∧
      integralTable c := by
  obtain ⟨c,hc⟩ := exists_partial_fraction_numerators polePoint (polePoint_injective n)
    (topPoly (fractions Q) s (normalizingFactor Q) n a b) (topPoly_degree hd)
  refine ⟨c,hc,?_⟩
  intro i j
  apply coeff_integral _ hc i j
  rw [map_mul,map_mul,show polePoint i = ((-(i.val:ℤ)):ℚ) by simp [polePoint]]
  exact ((gridPoly_integral Q n _).mul (basis_integral hn a _)).mul (basis_integral hn b _)

def zeros (T : Finset ℚ) (c : Table n s) :=
  ∀ t ∈ T, ∀ i : Pole n, ∀ l : ℕ, l < i.val → value c (l+t-i.val) = 0

theorem expansion_zero {c : Table n s}
    (hc : Expands (topPoly T s A n a b) c)
    (ht : ∀ t ∈ T, 0 < t ∧ t < 1) (hr : ∀ t ∈ T, 1-t ∈ T) :
    zeros T c := by
  intro t hm i l hl
  obtain ⟨hp,hp'⟩ := ht _ hm
  rw [value_eq hc]
  · simp only [topPoly,eval_mul,gridPoly_zero (hr _ hm) (Nat.le_of_lt_succ i.isLt) hl,
      zero_mul,mul_zero,zero_div]
  intro j
  rcases lt_or_ge (l+j.val) i.val with h|h
  · have : (l:ℚ)+j.val+1 ≤ i.val := by exact_mod_cast h
    linarith
  · have : (i.val:ℚ) ≤ l+j.val := by exact_mod_cast h
    linarith

theorem paired_zero {c : Table n s} (hc : zeros T c)
    (hr : ∀ t ∈ T, 1-t ∈ T) : zeros T (paired c) := by
  intro t hm i l hl
  rw [paired_value,hc t hm i l hl,zero_add]
  let j : Pole n := ⟨n,by omega⟩
  have he : -(n:ℚ)-(l+t-i.val) = ((i.val-l-1:ℕ):ℚ)+(1-t)-j.val := by
    rw [Nat.cast_sub (by omega : 1 ≤ i.val-l),Nat.cast_sub hl.le,Nat.cast_one]
    change -(n:ℚ)-(l+t-i.val) = _ + _ - (n:ℚ)
    ring
  rw [he]
  exact hc _ (hr _ hm) j _ (by change i.val-l-1 < n;omega)

end AsymptoticBeta
