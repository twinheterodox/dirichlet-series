module

public import GrowingPeriod.Limits

@[expose] public section
noncomputable section
namespace GrowingPeriod
open AsymptoticBeta PeriodicDirichlet Finset Real Filter
open scoped Topology
variable {D : ℕ} [NeZero D] {P V : Primes} {u : Bool} {η x a δ : ℝ}

theorem drag_pos (V : Primes) : 0 < drag V := by
  refine prod_pos fun p _ ↦ ?_
  have ht : 1 < (p.val:ℝ) := by exact_mod_cast p.property.one_lt
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_pow₀ ht (by decide)))

def coefficient (P V : Primes) (δ : ℝ) := (gain P * drag V + δ) / 2

def height (δ : ℝ) := (1+δ)*(1+2*δ)/2 + δ

theorem coefficient_pos (P V : Primes) (hδ : 0 < δ) : 0 < coefficient P V δ := by
  have := gain_pos P
  have := drag_pos V
  unfold coefficient
  positivity

theorem choose_scale (P V : Primes) (t : ℝ) (ht : t < 2*sqrt (gain P/drag V)) :
    ∃ a δ : ℝ, 0 < a ∧ 0 < δ ∧ t < a * gain P ∧
      coefficient P V δ * a^2 * height δ < 1 := by
  have hg := gain_pos P
  have hv := drag_pos V
  obtain ⟨v,hv₁,hv₂⟩ := exists_between (max_lt (by positivity) ht)
  have hp := (le_max_left 0 t).trans_lt hv₁
  let a := v/gain P
  have ha : 0 < a := div_pos hp hg
  have h : coefficient P V 0 * a^2 * height 0 < 1 := by
    have he := sq_lt_sq₀ hp.le (by positivity) |>.mpr hv₂
    rw [mul_pow,sq_sqrt (by positivity)] at he
    unfold coefficient height a
    field_simp at he ⊢
    nlinarith
  have hc : Continuous (fun d ↦ coefficient P V d * a^2 * height d) := by
    unfold coefficient height
    fun_prop
  obtain ⟨δ,hδ,h₀⟩ := ((hc.continuousWithinAt (s := Set.Ioi 0) (x := 0) |>.tendsto
    |>.eventually (gt_mem_nhds h)).and self_mem_nhdsWithin).exists
  refine ⟨a,δ,ha,h₀,?_,hδ⟩
  rw [show a * gain P = v from div_mul_cancel₀ _ hg.ne']
  exact (le_max_right 0 t).trans_lt hv₁

theorem cap (w : Range η x D) (ha : 0 < a) (hδ : 0 < δ)
    (hu : (width P V:ℝ) ≤ δ * (a*window x D u)) :
    a*window x D u / 2 * (a*window x D u * (gain P * (factorD D u * drag V)) +
      factorD D u * width P V) ≤
        coefficient P V δ * a^2 * (window x D u ^ 2 * factorD D u) := by
  have hf := factorD_pos D u
  have hw := w.window_pos u
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left hu hf.le) _) (by positivity))
  unfold coefficient
  exact le_of_eq (by ring)

theorem bounds (g : 0 < η) (ha : 0 < a) (hδ : 0 < δ) (P V : Primes) :
    ∀ᶠ x : ℝ in atTop, ∀ (D : ℕ) [NeZero D], Range η x D →
      ∀ u : Bool, Disjoint P (primesOf D) → V ⊆ localPrimes D u →
      let X := a*window x D u
      (width P V:ℝ) ≤ X ∧
      (∑ q ∈ shifts D u P V X, (q.totient:ℝ)) ≤
        coefficient P V δ * a^2 * (cutoff 1 x)^2 ∧
      log (normalizingFactor (shifts D u P V X)) ≤
        coefficient P V δ * a^2 * height δ * normalizer x := by
  obtain ⟨C,hC,hc⟩ := log_charge_bound P hδ
  filter_upwards [window_height g a ha hδ C,window_top g (max (width P V:ℝ) (width P V/δ)/a)]
    with x hh ht
  intro D _ w u hp hv X
  have hb := (div_lt_iff₀ ha).mp (ht D w u)
  rw [mul_comm _ a] at hb
  have hw : (width P V:ℝ) < X := (le_max_left ..).trans_lt hb
  have hu : (width P V:ℝ) ≤ δ*X := by
    rw [mul_comm];exact ((div_lt_iff₀ hδ).mp ((le_max_right ..).trans_lt hb)).le
  have hx : 1 < X := (show (1:ℝ) ≤ width P V by exact_mod_cast width_pos P V).trans_lt hw
  have hs := cap (P := P) (V := V) (u := u) w ha hδ hu
  have hd := coefficient_pos P V hδ
  have hf := factorD_pos D u
  have hX : 0 < X := by linarith
  refine ⟨hw.le,(shifts_cost hp hv hX.le).trans (hs.trans ?_),(hc D u V hp hv X hx).trans ?_⟩
  · exact mul_le_mul_of_nonneg_left (w.small_window g u) (by positivity)
  have hl : 0 ≤ log (D*X) := log_nonneg
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast NeZero.pos D) hx.le)
  refine (mul_le_mul hs (hh D w u) (by positivity) (by positivity)).trans_eq ?_
  rw [← w.square u,height]
  ring

end GrowingPeriod
