module
public import Counts.Gate
@[expose] public section
noncomputable section
namespace Counts
open Finset
open scoped Classical

namespace Gate

def sift (G : Gate) (p : ℕ) (hp : p.Prime) (_hl : 3 < p) : Gate where
  hit n := G.hit n ∧ ¬p ∣ n
  period := p*G.period
  pos := Nat.mul_pos hp.pos G.pos
  periodic := by
    intro n
    have e : G.hit (n + p*G.period) = G.hit n := G.periodic.nat_mul p n
    simp only [e, ← Nat.dvd_add_iff_left (dvd_mul_right p G.period)]
  keep := fun q hq h n e ↦ ⟨G.keep q hq h n e.1, fun hd ↦ e.2 (dvd_mul_of_dvd_right hd q)⟩
  exitBy := by
    intro n h
    obtain ⟨d, hd, hdv, hne⟩ := G.exitBy n h.1
    exact ⟨d, hd, hdv, fun he ↦ hne he.1⟩
  bound := max G.bound p
  large := by
    intro q hq h n
    have he := G.large q hq (by omega) n
    have hn : ¬p ∣ q := fun h' ↦ (by omega : p ≠ q) ((Nat.prime_dvd_prime_iff_eq hp hq).mp h')
    simp only [he, hp.dvd_mul, hn, false_or]

theorem stable_sift {G : Gate} {p q : ℕ} {hp : p.Prime} {hl : 3 < p}
    (hq : q.Prime) (hne : p ≠ q) (h : Stable G.hit q) : Stable (G.sift p hp hl).hit q := by
  have hn : ¬p ∣ q := fun h' ↦ hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h')
  intro n
  simp only [sift, h n, hp.dvd_mul, hn, false_or]

theorem sift_mass {G : Gate} {p : ℕ} (hp : p.Prime) (h : Stable G.hit p) :
    mass (Icc 1 (p*G.period)) (fun n ↦ G.hit n ∧ p ∣ n) =
      mass (Icc 1 G.period) G.hit := by
  have hpos := hp.pos
  let R := fun n ↦ G.hit n ∧ p ∣ n
  let : DecidablePred R := fun _ ↦ Classical.propDecidable _
  change mass _ R = _
  rw [mass, mass]
  congr 1
  symm
  refine card_bij (fun n _ ↦ p*n) ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn, he⟩ := mem_filter.mp hn
    obtain ⟨hl, hu⟩ := mem_Icc.mp hn
    rw [mem_filter]
    exact ⟨mem_Icc.mpr ⟨Nat.mul_pos hpos hl,Nat.mul_le_mul_left p hu⟩,
      (h n).mpr he,dvd_mul_right _ _⟩
  · intro a _ b _ he; exact Nat.eq_of_mul_eq_mul_left hpos he
  · intro n hn
    rw [mem_filter] at hn
    obtain ⟨hn, he, m, rfl⟩ := hn
    obtain ⟨hl, hu⟩ := mem_Icc.mp hn
    have hm : 1 ≤ m := Nat.pos_of_mul_pos_left hl
    exact ⟨m, mem_filter.mpr ⟨mem_Icc.mpr ⟨hm,Nat.le_of_mul_le_mul_left hu hpos⟩,
      (h m).mp he⟩,rfl⟩

theorem sift_density {G : Gate} {p : ℕ} (hp : p.Prime) (hl : 3 < p)
    (h : Stable G.hit p) :
    (G.sift p hp hl).density = G.density * (1 - 1 / p) := by
  have hpos := hp.pos
  have hg := G.pos
  have he : mass (Icc 1 (p*G.period)) (G.sift p hp hl).hit +
      mass (Icc 1 (p*G.period)) (fun n ↦ G.hit n ∧ p ∣ n) =
      mass (Icc 1 (p*G.period)) G.hit := by
    simp only [mass_sum, ← sum_add_distrib]
    exact sum_congr rfl fun n _ ↦ by
      by_cases h₁ : G.hit n <;> by_cases h₂ : p ∣ n <;> simp [sift,h₁,h₂]
  have hm : freq (p*G.period) G.hit = G.density := by
    rw [density, freq_mean, freq_mean]
    refine periodic_mean ?_ (Nat.mul_pos hpos hg) (dvd_mul_left _ _)
    intro n
    simp only [add_right_comm n G.period 1, G.periodic (n+1)]
  rw [sift_mass hp h, freq_eq hg, freq_eq (Nat.mul_pos hpos hg),
    freq_eq (Nat.mul_pos hpos hg) G.hit, hm, Nat.cast_mul] at he
  change freq (p*G.period) (G.sift p hp hl).hit = _
  change _ + G.density * _ = _ at he
  field_simp
  apply mul_right_cancel₀ (by positivity : (G.period:ℝ) ≠ 0)
  linarith

end Gate
end Counts
