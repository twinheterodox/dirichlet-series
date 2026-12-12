module

public import AsymptoticBeta.Reduction
public import Mathlib.Data.Rat.Lemmas

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Finset

def row (q : ℕ) := ((range q).filter q.Coprime).image fun a : ℕ ↦ (a:ℚ)/q
def fractions (Q : Finset ℕ) := Q.biUnion row
def good (Q : Finset ℕ) := ∀ q ∈ Q, 0 < q ∧ 4 ∣ q

theorem mem_row {q : ℕ} {t : ℚ} :
    t ∈ row q ↔ ∃ a : ℕ, a < q ∧ q.Coprime a ∧ (a:ℚ)/q = t := by
  simp only [row,mem_image,mem_filter,mem_range,and_assoc]

theorem row_den {q : ℕ} {t : ℚ} (h : t ∈ row q) : t.den = q := by
  obtain ⟨a,ha,hc,rfl⟩ := mem_row.mp h
  have hh := Rat.den_div_eq_of_coprime
    (show (0:ℤ) < q by omega) (a := (a:ℤ)) (by simpa using hc.symm)
  simpa using hh

theorem row_card (q : ℕ) : (row q).card = q.totient := by
  unfold row
  rw [card_image_of_injOn]
  · rfl
  intro a ha b _ he
  have hp : 0 < q := lt_of_le_of_lt (Nat.zero_le _) (mem_range.mp (mem_filter.mp ha).1)
  exact_mod_cast (div_left_inj₀ (by positivity : (q:ℚ) ≠ 0)).mp he

theorem row_disjoint (Q : Finset ℕ) :
    (Q:Set ℕ).PairwiseDisjoint row := by
  intro q _ r _ h
  exact disjoint_left.mpr fun _ ha hb ↦ h ((row_den ha).symm.trans (row_den hb))

theorem fractions_card (Q : Finset ℕ) :
    (fractions Q).card = ∑ q ∈ Q, q.totient := by
  simp only [fractions,card_biUnion (row_disjoint Q),row_card]

theorem fractions_pos {Q : Finset ℕ} (hQ : good Q) (t : ℚ) (ht : t ∈ fractions Q) :
    0 < t ∧ t < 1 := by
  obtain ⟨q,hq,ht⟩ := mem_biUnion.mp ht
  obtain ⟨a,ha,hc,rfl⟩ := mem_row.mp ht
  obtain ⟨hp,h4⟩ := hQ q hq
  have ha' : 0 < a := by
    by_contra! hn
    have : a = 0 := by omega
    simp [this] at hc
    omega
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by exact_mod_cast ha)⟩

theorem fractions_reflect {Q : Finset ℕ} (hQ : good Q) (t : ℚ) (ht : t ∈ fractions Q) :
    1 - t ∈ fractions Q := by
  have hp := (fractions_pos hQ t ht).1
  obtain ⟨q,hq,ht⟩ := mem_biUnion.mp ht
  obtain ⟨a,ha,hc,rfl⟩ := mem_row.mp ht
  have h := (hQ q hq).1
  have ha' : 0 < a := by
    by_contra! hn
    simp [show a = 0 by omega] at hp
  refine mem_biUnion.mpr ⟨q,hq,mem_row.mpr ⟨q-a,by omega,
    (Nat.coprime_self_sub_right ha.le).mpr hc,?_⟩⟩
  rw [Nat.cast_sub ha.le]
  field_simp

theorem fractions_of_odd {Q : Finset ℕ} (hQ : good Q) (hcl : ClosedGrid Q)
    {q a : ℕ} (hq : q ∈ Q) (ha : a < q) (ho : Odd a) : (a:ℚ)/q ∈ fractions Q := by
  let d := q.gcd a
  have hd : 0 < d := Nat.gcd_pos_of_pos_left a (hQ q hq).1
  have hqa : d ∣ q := Nat.gcd_dvd_left ..
  have haa : d ∣ a := Nat.gcd_dvd_right ..
  have hc : Nat.Coprime 4 d :=
    ((Nat.coprime_two_left.mpr ho).pow_left 2).of_dvd_right haa
  have he : q/d*d = q := Nat.div_mul_cancel hqa
  have he' : a/d*d = a := Nat.div_mul_cancel haa
  have h' : 4 ∣ q/d := hc.dvd_mul_right.mp (he.symm ▸ (hQ q hq).2)
  have hmem : q/d ∈ Q := hcl _ _ h' hc (by rwa [he])
  refine mem_biUnion.mpr ⟨q/d,hmem,mem_row.mpr ⟨a/d,?_,Nat.coprime_div_gcd_div_gcd hd,?_⟩⟩
  · exact lt_of_mul_lt_mul_right (by rwa [he,he']) (Nat.zero_le d)
  · have h1 : (↑(a/d):ℚ)*d = a := by exact_mod_cast he'
    have h2 : (↑(q/d):ℚ)*d = q := by exact_mod_cast he
    exact (mul_div_mul_right (↑(a/d):ℚ) (↑(q/d):ℚ) (show (d:ℚ) ≠ 0 by positivity)).symm.trans
      (by rw [h1,h2])

end AsymptoticBeta
