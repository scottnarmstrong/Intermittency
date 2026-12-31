module

public import MatrixChaos.Common.Euler.Defs.Driver
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # Restarts of a driver held constant after `Λ`

A Step-1 driver `D` on `[0, Λ]` is extended to `ℝ≥0` by `D(min t Λ)`. All its restarts
`r ↦ D(min(s + r, Λ)) - D(min(s, Λ))` are Step-1 drivers on every `[0, T]`, with the density
`Sig(s + ·)` cut off after `Λ` and one common bound. This is the hypothesis of
`Brownian.exists_continuousVersion_of_dyadicLimit` (continuous versions of the Euler limits).
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Λ : ℝ≥0} {C₀ : ℝ}
  {D : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}

/-- The covariance density cut off after `Λ`. -/
@[expose] noncomputable def clipSig (Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ) (Λ : ℝ≥0) (ρ : ℝ)
    (k l k' l' : Fin d) : ℝ :=
  if ρ ≤ Λ then Sig ρ k l k' l' else 0

private theorem intervalIntegrable_of_bound {f : ℝ → ℝ} (hm : Measurable f) {x C : ℝ} (hx : 0 ≤ x)
    (hb : ∀ ρ ∈ Set.Icc 0 x, |f ρ| ≤ C) : IntervalIntegrable f volume 0 x := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
  refine Measure.integrableOn_of_bounded (M := C) measure_Ioc_lt_top.ne hm.aestronglyMeasurable ?_
  exact (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun ρ hρ => hb ρ ⟨hρ.1.le, hρ.2⟩)

private theorem intervalIntegrable_clipSig (h : IsEulerDriver P Λ C₀ D Sig) {x : ℝ} (hx : 0 ≤ x)
    (k l k' l' : Fin d) : IntervalIntegrable (fun ρ => clipSig Sig Λ ρ k l k' l') volume 0 x := by
  have hC : 0 ≤ C₀ := (abs_nonneg _).trans (h.sig_bound 0 ⟨le_rfl, Λ.coe_nonneg⟩ k l k' l')
  have hm : Measurable fun ρ => clipSig Sig Λ ρ k l k' l' :=
    Measurable.ite measurableSet_Iic (h.sig_measurable k l k' l') measurable_const
  refine intervalIntegrable_of_bound hm hx (C := C₀) fun ρ hρ => ?_
  by_cases hΛ : ρ ≤ Λ
  · simpa only [clipSig, hΛ, ↓reduceIte] using h.sig_bound ρ ⟨hρ.1, hΛ⟩ k l k' l'
  · simpa only [clipSig, hΛ, ↓reduceIte, abs_zero] using hC

private theorem intervalIntegrable_sig (h : IsEulerDriver P Λ C₀ D Sig) {x : ℝ} (hx : 0 ≤ x)
    (hxΛ : x ≤ Λ) (k l k' l' : Fin d) : IntervalIntegrable (fun ρ => Sig ρ k l k' l') volume 0 x :=
  intervalIntegrable_of_bound (h.sig_measurable k l k' l') hx fun ρ hρ =>
    h.sig_bound ρ ⟨hρ.1, hρ.2.trans hxΛ⟩ k l k' l'

/-- `∫_0^x` of the cut-off density is `∫_0^{min x Λ}` of the density. -/
private theorem integral_clipSig (h : IsEulerDriver P Λ C₀ D Sig) {x : ℝ} (hx : 0 ≤ x)
    (k l k' l' : Fin d) :
    ∫ ρ in (0 : ℝ)..x, clipSig Sig Λ ρ k l k' l' = ∫ ρ in (0 : ℝ)..min x Λ, Sig ρ k l k' l' := by
  have hint := intervalIntegrable_clipSig h hx k l k' l'
  rcases le_total x Λ with hxΛ | hΛx
  · rw [min_eq_left hxΛ]
    refine intervalIntegral.integral_congr fun ρ hρ => ?_
    rw [Set.uIcc_of_le hx] at hρ
    simp only [clipSig, hρ.2.trans hxΛ, ↓reduceIte]
  · rw [min_eq_right hΛx]
    have h1 : IntervalIntegrable (fun ρ => clipSig Sig Λ ρ k l k' l') volume 0 Λ :=
      hint.mono_set (by
        rw [Set.uIcc_of_le hx, Set.uIcc_of_le Λ.coe_nonneg]; exact Set.Icc_subset_Icc le_rfl hΛx)
    have h2 : IntervalIntegrable (fun ρ => clipSig Sig Λ ρ k l k' l') volume Λ x :=
      hint.mono_set (by
        rw [Set.uIcc_of_le hx, Set.uIcc_of_le hΛx]; exact Set.Icc_subset_Icc Λ.coe_nonneg le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have h0 : ∫ ρ in (Λ : ℝ)..x, clipSig Sig Λ ρ k l k' l' = 0 := by
      rw [intervalIntegral.integral_of_le hΛx]
      refine setIntegral_eq_zero_of_forall_eq_zero fun ρ hρ => ?_
      have : ¬ ρ ≤ Λ := not_le.2 hρ.1
      simp only [clipSig, this, ↓reduceIte]
    rw [h0, add_zero]
    refine intervalIntegral.integral_congr fun ρ hρ => ?_
    rw [Set.uIcc_of_le Λ.coe_nonneg] at hρ
    simp only [clipSig, hρ.2, ↓reduceIte]

/-- All restarts of the extension `D(min · Λ)` are Step-1 drivers on every `[0, T]`, with the common
bound `C₀`. -/
theorem IsEulerDriver.clip_restart (h : IsEulerDriver P Λ C₀ D Sig) (s T : ℝ≥0) :
    IsEulerDriver P T C₀ (fun r ω => D (min (s + r) Λ) ω - D (min s Λ) ω)
      (fun ρ => clipSig Sig Λ (s + ρ)) where
  measurable r := by
    have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
      inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
    exact (h.measurable _).sub (h.measurable _)
  continuousOn ω := by
    refine ContinuousOn.sub ((h.continuousOn ω).comp (by fun_prop) fun r _ => ?_) continuousOn_const
    exact Set.mem_Iic.2 (min_le_right _ _)
  zero := .of_forall fun ω => by simp
  gaussian := by
    have hg : IsGaussianProcess (E := Fin d → Fin d → ℝ) (fun τ : Set.Iic Λ => D τ) P := h.gaussian
    classical
    have hr : IsGaussianProcess (E := Fin d → Fin d → ℝ)
        (fun r : Set.Iic T => fun ω => D (min (s + r) Λ) ω - D (min s Λ) ω) P := by
      refine hg.of_isGaussianProcess fun r => ?_
      let c : Set.Iic Λ := ⟨min (s + r) Λ, Set.mem_Iic.2 (min_le_right _ _)⟩
      let e : Set.Iic Λ := ⟨min s Λ, Set.mem_Iic.2 (min_le_right _ _)⟩
      exact ⟨{c, e}, ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : ({c, e} : Finset (Set.Iic Λ)) => Fin d → Fin d → ℝ) ⟨c, by simp⟩ -
        ContinuousLinearMap.proj ⟨e, by simp⟩, fun ω => rfl⟩
    exact hr
  indepIncrements n t ht := by
    let u : Fin (n + 1) → Set.Iic Λ := fun j => ⟨min (s + (t j : ℝ≥0)) Λ, Set.mem_Iic.2 (min_le_right _ _)⟩
    have hu : Monotone u := fun a b hab => Subtype.mk_le_mk.2
      (min_le_min_right _ (add_le_add le_rfl (Subtype.coe_le_coe.2 (ht hab))))
    have h' := h.indepIncrements n u hu
    convert h' using 3 with i
    funext ω
    simp only [u, sub_sub_sub_cancel_right]
  centred r _ k l := by
    have hab : min s Λ ≤ min (s + r) Λ := min_le_min_right _ (le_self_add)
    exact h.integral_increment (min_le_right _ _) (min_le_right _ _) k l
  sig_measurable k l k' l' := by
    have hm : Measurable fun ρ : ℝ => clipSig Sig Λ ρ k l k' l' :=
      Measurable.ite measurableSet_Iic (h.sig_measurable k l k' l') measurable_const
    exact hm.comp (measurable_const.add measurable_id)
  sig_bound ρ hρ k l k' l' := by
    have hC : 0 ≤ C₀ := (abs_nonneg _).trans (h.sig_bound 0 ⟨le_rfl, Λ.coe_nonneg⟩ k l k' l')
    by_cases hΛ : (s : ℝ) + ρ ≤ Λ
    · simpa only [clipSig, hΛ, ↓reduceIte] using
        h.sig_bound _ ⟨add_nonneg s.coe_nonneg hρ.1, hΛ⟩ k l k' l'
    · simpa only [clipSig, hΛ, ↓reduceIte, abs_zero] using hC
  cov r _ k l k' l' := by
    have hab : min s Λ ≤ min (s + r) Λ := min_le_min_right _ le_self_add
    rw [h.integral_increment_mul hab (min_le_right _ _) k l k' l',
      intervalIntegral.integral_comp_add_left (fun ρ => clipSig Sig Λ ρ k l k' l') (s : ℝ),
      add_zero, ← intervalIntegral.integral_interval_sub_left
        (intervalIntegrable_clipSig h (add_nonneg s.coe_nonneg r.coe_nonneg) k l k' l')
        (intervalIntegrable_clipSig h s.coe_nonneg k l k' l'),
      integral_clipSig h (add_nonneg s.coe_nonneg r.coe_nonneg), integral_clipSig h s.coe_nonneg,
      NNReal.coe_min, NNReal.coe_min, NNReal.coe_add]
    exact (intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_sig h (le_min (add_nonneg s.coe_nonneg r.coe_nonneg) Λ.coe_nonneg)
        (min_le_right _ _) k l k' l')
      (intervalIntegrable_sig h (le_min s.coe_nonneg Λ.coe_nonneg) (min_le_right _ _)
        k l k' l')).symm

end MatrixChaos
