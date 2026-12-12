module

public import AsymptoticBeta.Grid

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Finset

def ClosedGrid (Q : Finset ℕ) : Prop :=
  ∀ q d : ℕ, 4 ∣ q → Nat.Coprime 4 d → q*d ∈ Q → q ∈ Q

theorem boost_one (P : Finset Nat.Primes) (n : ℕ) : 1 ≤ boost P n := by
  apply one_le_prod₀
  intro p _
  have hp : (1:ℝ) < p.val := by exact_mod_cast p.property.one_lt
  split <;> exact le_add_of_nonneg_right (by positivity)

theorem boost_mul (P : Finset Nat.Primes) (n d : ℕ) :
    boost P (n*d) ≤ boost P n * boost P d := by
  unfold boost
  rw [← prod_mul_distrib]
  apply prod_le_prod₀
  · intro p _
    have hp : (1:ℝ) < p.val := by exact_mod_cast p.property.one_lt
    split <;> positivity
  intro p _
  have hp : (1:ℝ) < p.val := by exact_mod_cast p.property.one_lt
  have h0 : (0:ℝ) ≤ 1 / ((p.val:ℝ)-1) := by positivity
  by_cases h : p.val ∣ n <;> by_cases h' : p.val ∣ d <;>
    simp only [p.property.dvd_mul,h,h',ite_true,ite_false,or_self,or_true,or_false] <;> nlinarith

theorem boost_smaller {P : Finset Nat.Primes} (hP : two ∉ P)
    {d : ℕ} (hd : 1 < d) (hc : Nat.Coprime 4 d) : 2 * boost P d ≤ d := by
  have ht : 2 ≤ Nat.totient d := by
    by_contra! h
    have h2 := Nat.dvd_two_of_totient_le_one (by omega) (by omega : d.totient ≤ 1)
    have he : d = 2 := by have := Nat.le_of_dvd (by decide) h2;omega
    subst d
    contradiction
  have h := (le_div_iff₀ (boost_pos P d)).mp (totient_bound hP (by omega))
  rw [Nat.totient_mul hc,show Nat.totient 4 = 2 by decide,Nat.cast_mul,Nat.cast_ofNat] at h
  nlinarith [mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ d.totient by exact_mod_cast ht)
    (boost_pos P d).le]

theorem grid_upper {P : Finset Nat.Primes} {B : ℝ} (hb : 0 ≤ B) {n : ℕ}
    (h : 4*n ∈ grids P B) : 2*(n:ℝ) ≤ B * boost P n := by
  obtain ⟨⟨j,k⟩,hx,he⟩ := mem_image.mp h
  have he' : j + k*period P = n := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) he
  subst n
  simp only [mem_addresses] at hx
  have hm := period_pos P
  obtain ⟨⟨_,hj⟩,hk⟩ := hx
  have hp := boost_pos P j
  have ht : (↑(k + 1) : ℝ) ≤ B * boost P j / (2 * period P) :=
    le_trans (Nat.cast_le.mpr hk) (Nat.floor_le (by positivity))
  replace ht := (le_div_iff₀ (by positivity)).mp ht
  rw [boost_add]
  push_cast at ht ⊢
  linarith [show (j:ℝ) ≤ period P by exact_mod_cast hj]

theorem grid_inner {P : Finset Nat.Primes} {B : ℝ} (hb : 4*(period P:ℝ) ≤ B)
    {n : ℕ} (hn : 0 < n) (h : 4*(n:ℝ) ≤ B * boost P n) : 4*n ∈ grids P B := by
  let j := (n-1)%period P + 1
  let k := (n-1)/period P
  have hm := period_pos P
  have hj : 1 ≤ j ∧ j ≤ period P := by
    have := Nat.mod_lt (n-1) hm
    unfold j;omega
  have he : j + k*period P = n := by
    have := Nat.mod_add_div (n-1) (period P)
    unfold j k;rw [mul_comm _ (period P)];omega
  refine mem_image.mpr ⟨⟨j,k⟩,mem_addresses.mpr ⟨hj,?_⟩,congrArg (4*·) he⟩
  change k+1 ≤ ⌊B * boost P j / (2 * period P)⌋₊
  apply Nat.le_floor
  rw [le_div_iff₀ (by positivity)]
  have hh : (j:ℝ)+k*period P = n := by exact_mod_cast he
  rw [← he,boost_add] at h
  have hx := le_mul_of_one_le_right (by linarith : (0:ℝ) ≤ B) (boost_one P j)
  push_cast at h ⊢
  linarith [Nat.cast_nonneg (α := ℝ) j]

theorem grids_closed {P : Finset Nat.Primes} (hP : two ∉ P) {B : ℝ}
    (hb : 4*(period P:ℝ) ≤ B) : ClosedGrid (grids P B) := by
  rintro _ d ⟨n,rfl⟩ hc h
  rw [mul_assoc] at h
  have hb' : 0 ≤ B := by linarith [Nat.cast_nonneg (α := ℝ) (period P)]
  have hp := (grids_bound hP hb' h).1
  have hnd := (Nat.pos_of_mul_pos_left hp)
  have hn := Nat.pos_of_mul_pos_right hnd
  have hd := Nat.pos_of_mul_pos_left hnd
  by_cases he : d = 1
  · simpa only [he,mul_one] using h
  apply grid_inner hb hn
  have ht := (grid_upper hb' h).trans (mul_le_mul_of_nonneg_left (boost_mul P n d) hb')
  rw [Nat.cast_mul,←mul_assoc B] at ht
  have hu := mul_le_mul_of_nonneg_left (boost_smaller hP (by omega) hc)
    (mul_nonneg hb' (boost_pos P n).le)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < d by exact_mod_cast hd)
  linarith

end AsymptoticBeta
