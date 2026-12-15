module

public import PeriodicDirichlet.SupportAverage
public import PeriodicDirichlet.System

@[expose] public section
noncomputable section
namespace PeriodicDirichlet
open AsymptoticBeta Finset

def quotients (G : Finset ℕ) (r : ℕ) :=
  (G.filter fun g ↦ r ∣ g).image (· / r)

def supportCut (G : Finset ℕ) (r : ℕ) :=
  if h : (quotients G r).Nonempty then (quotients G r).min' h else 0

def supportCost (D : ℕ) (G : Finset ℕ) : ℝ :=
  ∑ d ∈ D.divisors, (d.totient:ℝ) *
    (∏ p ∈ (D / d).primeFactors, (1 - (p:ℝ)⁻¹)) * ((supportCut G (D / d):ℝ)⁻¹)^2

namespace Support
variable {D : ℕ} [NeZero D] {G : Finset ℕ} {P : Primes} {X : ℝ} {f : ZMod D → ℚ}

def reserve (D : ℕ) (G : Finset ℕ) (P : Primes) : ℝ :=
  ∑ d ∈ D.divisors, (supportCut G (D/d):ℝ) * width P (primesOf (D/d))

def pool (D : ℕ) (G : Finset ℕ) (P : Primes) (X : ℝ) (d : ℕ) :=
  ((indices P (primesOf (D/d)) (X * (supportCut G (D/d):ℝ)⁻¹)).filter
    (clearOf (primesOf (D/d)))).image (d*·)

def grid (D : ℕ) (G : Finset ℕ) (P : Primes) (X : ℝ) :=
  (D.divisors.biUnion (pool D G P X)).filter (1 < ·)

omit [NeZero D] in
theorem cutoff_spec (hG : G ⊆ D.divisors) {g r : ℕ} (hg : g ∈ G) (hr : r ∣ g) :
    0 < supportCut G r ∧ supportCut G r ≤ g/r := by
  have hm : g/r ∈ quotients G r := mem_image.mpr ⟨g,mem_filter.mpr ⟨hg,hr⟩,rfl⟩
  have he : (quotients G r).Nonempty := ⟨_,hm⟩
  rw [supportCut,dite_eq_left he]
  refine ⟨?_,min'_le _ _ hm⟩
  obtain ⟨k,hk,h⟩ := mem_image.mp (min'_mem _ he)
  rw [← h]
  obtain ⟨hk,hd⟩ := mem_filter.mp hk
  have hk' := Nat.pos_of_mem_divisors (hG hk)
  exact Nat.div_pos (Nat.le_of_dvd hk' hd) (Nat.pos_of_dvd_of_pos hd hk')

theorem narrow (hP : Disjoint P (primesOf D)) (hG : G ⊆ D.divisors)
    (hX : (spanD D false P:ℝ) ≤ X - reserve D G P)
    {x b g : ℕ} (hx : x ∈ indices P (primesOf D) (X-reserve D G P-spanD D false P))
    (hg : g ∈ G) (hbg : D ∣ b*g) (hbq : b*g ∣ D*x) (hb : 1 < b) :
    b ∈ grid D G P X := by
  let d := b.gcd D
  let n := b/d
  let r := D/d
  have hd : 0 < d := Nat.gcd_pos_of_pos_right _ (NeZero.pos D)
  have hdD : d ∣ D := Nat.gcd_dvd_right ..
  have hdb : d ∣ b := Nat.gcd_dvd_left ..
  have hdm : d ∈ D.divisors := Nat.mem_divisors.mpr ⟨hdD,NeZero.ne D⟩
  have hdn : d*n = b := Nat.mul_div_cancel' hdb
  have hdr : d*r = D := Nat.mul_div_cancel' hdD
  have hr : 0 < r := Nat.pos_of_mul_pos_left (hdr.symm ▸ NeZero.pos D : 0 < d*r)
  let : NeZero r := ⟨hr.ne'⟩
  have hn : 0 < n := Nat.div_pos (Nat.le_of_dvd (by omega) hdb) hd
  have hnr : n.Coprime r := Nat.coprime_div_gcd_div_gcd hd
  have hrg : r ∣ g := by
    apply hnr.symm.dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left hd
    rwa [hdr,← mul_assoc,hdn]
  obtain ⟨hc,hcg⟩ := cutoff_spec hG hg hrg
  let k := g/r
  have hrk : r*k = g := Nat.mul_div_cancel' hrg
  have hkn : k*n ∣ x := by
    apply Nat.dvd_of_mul_dvd_mul_left (NeZero.pos D)
    have h : D*(k*n) = b*g := by
      calc
        _ = (d*r)*(k*n) := by rw [hdr]
        _ = d*n*(r*k) := by ring
        _ = _ := by rw [hdn,hrk]
    rwa [h]
  have hkd : k ∣ D := (Nat.div_dvd_of_dvd hrg).trans (Nat.mem_divisors.mp (hG hg)).1
  have he : boost P (k*n) = boost P n := by
    refine prod_congr rfl fun p hp ↦ ?_
    have ht : ¬ p.val ∣ k := fun h ↦ disjoint_left.mp hP hp ((mem_primesOf p).mpr (h.trans hkd))
    simp [p.property.dvd_mul,ht]
  have hx' := index_divisor (V := primesOf D) hX hx hkn
  have hu := (index_upper ((Nat.cast_nonneg _).trans hX) hx').2
  rw [he,Nat.cast_mul] at hu
  refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨d,hdm,mem_image.mpr
    ⟨n,mem_filter.mpr ⟨index_inner hn ?_,?_⟩,hdn⟩⟩,hb⟩
  · have hh : (supportCut G r:ℝ) * width P (primesOf r) ≤ reserve D G P :=
      single_le_sum (f := fun j ↦ (supportCut G (D/j):ℝ) * width P (primesOf (D/j)))
        (fun _ _ ↦ by positivity) hdm
    have hc' : (0:ℝ) < supportCut G r := by exact_mod_cast hc
    have hck : (supportCut G r:ℝ) ≤ k := by exact_mod_cast hcg
    change (n:ℝ) ≤ (X * (supportCut G r:ℝ)⁻¹ - width P (primesOf r)) * boost P n
    apply le_of_mul_le_mul_left _ hc'
    rw [← mul_assoc,mul_sub,mul_comm (supportCut G r:ℝ) (X*_),
        mul_assoc,inv_mul_cancel₀ hc'.ne',mul_one]
    exact (mul_le_mul_of_nonneg_right hck (Nat.cast_nonneg _)).trans
      (hu.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hh _) (boost_pos P n).le))
  · intro p hp hpn
    exact p.property.not_dvd_one (show p.val ∣ 1 by
      rw [← hnr.gcd_eq_one]
      exact Nat.dvd_gcd hpn ((mem_primesOf p).mp hp))

theorem system (hP : Disjoint P (primesOf D)) (hG : G ⊆ D.divisors)
    (hX : (spanD D false P:ℝ) ≤ X - reserve D G P)
    (hs : ∀ a : ℕ, f a ≠ 0 → a.gcd D ∈ G) :
    Family (free D false P (X - reserve D G P)) (grid D G P X) f where
  positive q hq := by
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hq
    exact Nat.mul_pos (NeZero.pos D) (index_upper (sub_nonneg.mpr hX) hn).1
  divides q hq := by
    obtain ⟨n,_,rfl⟩ := mem_image.mp hq
    exact dvd_mul_right ..
  large _ h := (mem_filter.mp h).2
  cover q hq a ha haq hf := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    let q := D*x
    let t := q.gcd a
    have ht : 0 < t := Nat.gcd_pos_of_pos_right _ ha
    have hqa : t ∣ q := Nat.gcd_dvd_left ..
    have haa : t ∣ a := Nat.gcd_dvd_right ..
    have he : q/t*t = q := Nat.div_mul_cancel hqa
    have he' : a/t*t = a := Nat.div_mul_cancel haa
    have hi : a/t < q/t := lt_of_mul_lt_mul_right (by rw [he,he']; exact haq) (Nat.zero_le t)
    have hb := Nat.div_pos (Nat.le_of_dvd ha haa) ht
    have hD : D ∣ q := dvd_mul_right ..
    have hg : a.gcd D ∣ t := Nat.dvd_gcd ((Nat.gcd_dvd_right ..).trans hD) (Nat.gcd_dvd_left ..)
    have hbg : D ∣ (q/t)*a.gcd D := by
      rw [← Nat.gcd_mul_left]
      apply Nat.dvd_gcd _ (dvd_mul_left ..)
      exact hD.trans ((dvd_of_eq he.symm).trans (Nat.mul_dvd_mul_left (q/t) haa))
    have hbq : (q/t)*a.gcd D ∣ q := by
      exact (Nat.mul_dvd_mul_left _ hg).trans (dvd_of_eq he)
    refine mem_biUnion.mpr ⟨q/t,narrow hP hG hX hx (hs a hf) hbg hbq (by omega),
      mem_row.mpr ⟨a/t,hi,Nat.coprime_div_gcd_div_gcd ht,?_⟩⟩
    have h1 : (↑(a/t):ℚ)*t = a := by exact_mod_cast he'
    have h2 : (↑(q/t):ℚ)*t = q := by exact_mod_cast he
    exact (mul_div_mul_right (↑(a/t):ℚ) (↑(q/t):ℚ) (show (t:ℚ) ≠ 0 by positivity)).symm.trans
      (by rw [h1,h2])

end Support
end PeriodicDirichlet
