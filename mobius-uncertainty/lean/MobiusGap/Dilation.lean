module
public import MobiusGap.Tuning
@[expose] public section

noncomputable section
open Finset Filter Real
open scoped Topology
namespace MobiusGap

def dilate (a : ℕ) (u : ℕ → ℂ) (n : ℕ) := if a ∣ n then u (n/a) else 0

variable {a : ℕ} {f g : ℕ → ℂ} {x α b : ℝ}

theorem dilate_first (ha : 0 < a) (hg : g 1 = 1) : First a (dilate a g) := by
  refine ⟨ha,by simp [dilate,Nat.div_self ha,hg],fun n hn h => ?_⟩
  exact ite_eq_right fun e => h.not_ge (Nat.le_of_dvd hn e)

theorem Pair.dilate_pair (h : Pair f g) (ha : 0 < a) :
    Pair (dilate a f) (dilate a g) := by
  intro n hn
  by_cases hd : a ∣ n
  · obtain ⟨n,rfl⟩ := hd
    have hn' := Nat.pos_of_mul_pos_left hn
    have he : ((a*n).divisors.filter (a ∣ ·)) = n.divisors.image (a * ·) := by
      ext d
      simp only [mem_filter,Nat.mem_divisors,mem_image,hn.ne',hn'.ne',ne_eq,
        not_false_eq_true,and_true]
      constructor
      · rintro ⟨h₁,⟨d,rfl⟩⟩
        exact ⟨d,(Nat.mul_dvd_mul_iff_left ha).mp h₁,rfl⟩
      · rintro ⟨d,h₁,rfl⟩
        exact ⟨Nat.mul_dvd_mul_left a h₁,dvd_mul_right _ _⟩
    rw [dilate,ite_eq_left (dvd_mul_right _ _),Nat.mul_div_cancel_left _ ha,h n hn']
    unfold dilate
    rw [← sum_filter,he,sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left ha he)]
    simp [Nat.mul_div_cancel_left _ ha]
  · rw [dilate,ite_eq_right hd]
    symm
    exact sum_eq_zero fun _ he => ite_eq_right (fun hh => hd (dvd_trans hh (Nat.mem_divisors.mp he).1))

theorem dilate_count (ha : 0 < a) (hx : 0 ≤ x) (g : ℕ → ℂ) :
    count (dilate a g) x = count g (x/a) := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have he : supp (dilate a g) x = (supp g (x/a)).image (a * ·) := by
    ext n
    rw [mem_supp hx,mem_image]
    constructor
    · rintro ⟨hn,hl,hg⟩
      obtain ⟨n,rfl⟩ : a ∣ n := by
        by_contra hh
        exact hg (ite_eq_right hh)
      refine ⟨n,(mem_supp (div_nonneg hx ha'.le)).mpr ⟨Nat.pos_of_mul_pos_left hn,
        (le_div_iff₀ ha').mpr ?_,?_⟩,rfl⟩
      · rwa [Nat.cast_mul,mul_comm] at hl
      · simpa [dilate,Nat.mul_div_cancel_left _ ha] using hg
    · rintro ⟨n,hn,rfl⟩
      obtain ⟨hp,hl,hg⟩ := (mem_supp (div_nonneg hx ha'.le)).mp hn
      refine ⟨mul_pos ha hp,?_,by simp [dilate,Nat.mul_div_cancel_left _ ha,hg]⟩
      rw [Nat.cast_mul,mul_comm]
      exact (le_div_iff₀ ha').mp hl
  rw [count,count,he,card_image_of_injective _ (fun _ _ he => Nat.eq_of_mul_eq_mul_left ha he)]

theorem dilate_limit (ha : 0 < a) (h : Tendsto (rate g α) atTop (𝓝 b)) :
    Tendsto (rate (dilate a g) α) atTop (𝓝 (b/a)) := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have ht : Tendsto (fun x : ℝ => x / a) atTop atTop := tendsto_id.atTop_div_const ha'
  have hr : Tendsto (fun x : ℝ => log x / log (x/a)) atTop (𝓝 1) := by
    have hv := ((tendsto_inv_atTop_zero.comp (tendsto_log_atTop.comp ht)).const_mul
      (log a)).const_add 1
    rw [mul_zero,add_zero] at hv
    refine hv.congr' ?_
    filter_upwards [ht.eventually (eventually_gt_atTop 1),eventually_gt_atTop 0] with x hl hp
    have hl' := (log_pos hl).ne'
    simp only [Function.comp_apply]
    field_simp
    rw [log_div hp.ne' ha'.ne']
    ring
  have hv := ((h.comp ht).mul (hr.rpow_const (p := α) (Or.inl one_ne_zero))).div_const (a:ℝ)
  rw [one_rpow,mul_one] at hv
  refine hv.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 1),eventually_gt_atTop 1] with x hl hp
  have hx : 0 < x := by linarith
  have hl' := log_pos hl
  simp only [Function.comp_apply,rate,dilate_count ha hx.le,Real.div_rpow (log_pos hp).le hl'.le]
  have hh := rpow_pos_of_pos hl' α
  field_simp

end MobiusGap
