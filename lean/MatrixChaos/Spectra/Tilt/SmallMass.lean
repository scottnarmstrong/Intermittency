module

public import MatrixChaos.Spectra.Flow
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Spectra.Tilt.RestartMass
import MatrixChaos.Frozen.SatisfiesK2_apply_zero
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Spectra.Tilt.CubeGeometry
import MatrixChaos.Spectra.Tilt.SeparatedMass
import MatrixChaos.Spectra.Tilt.Uniqueness

/-! The inverse moments of the tilt measures, Lemma 12.5(iv) (`12-spectra.tex:90`): the recursion
for the small masses of unit cubes. -/

public section

open MeasureTheory ProbabilityTheory Matrix Set Filter Topology
open scoped ENNReal NNReal

namespace MatrixChaos.Spectra

universe uLaw

variable {d : ℕ} {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {hd : 2 ≤ d} {hv0 : 0 < energyExponent d σS2 β}
  {θ : Fin d → ℝ} {hθ : θ ∈ sumZero d}
  {Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- The tilt measures of a class with Borel tests have them, whichever version is chosen. -/
theorem tests_of_exists (hE' : IsSmoothContVersion hX β E') {hθ : θ ∈ sumZero d}
    {hΞm : Measurable Ξ} {hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ}
    (H : ∃ τ : Ω → Measure (EuclideanSpace ℝ (Fin d)), IsTiltLimit hX β hd hv0 θ Ξ τ ∧
        (∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Measurable f → (∃ c, ∀ x, |f x| ≤ c) →
          Bornology.IsBounded (Function.support f) →
          ∀ᵐ ω ∂P, Tendsto (fun j : ℕ => ∫ x, f x * tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ Ξ hΞm hΞ
            j ω x (detOneFlow_mul_frame_det_ne_zero hE' hΞ j ω x)) atTop (𝓝 (∫ x, f x ∂τ ω))) ∧
        ∀ A, MeasurableSet A → ∫⁻ ω, τ ω A ∂P = volume A)
    {σ : Ω → Measure (EuclideanSpace ℝ (Fin d))} (hσ : IsTiltLimit hX β hd hv0 θ Ξ σ) :
    (∀ Q : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Q → Bornology.IsBounded Q →
      ∀ᵐ ω ∂P, Tendsto (fun j : ℕ => ∫ x, Q.indicator 1 x *
        tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ Ξ hΞm hΞ j ω x
          (detOneFlow_mul_frame_det_ne_zero hE' hΞ j ω x)) atTop
        (𝓝 (∫ x, Q.indicator 1 x ∂σ ω))) ∧
      ∀ A, MeasurableSet A → ∫⁻ ω, σ ω A ∂P = volume A := by
  obtain ⟨τ, hτ, htest, hmean⟩ := H
  have he := isTiltLimit_ae_unique hτ σ hσ
  refine ⟨fun Q hQ hQb => ?_, fun A hA => ?_⟩
  · filter_upwards [he, htest (Q.indicator 1) (measurable_one.indicator hQ)
      ⟨1, fun x => by by_cases hx : x ∈ Q <;> simp [hx]⟩
      (hQb.subset (support_indicator_subset))] with ω hω h
    rwa [hω]
  · exact (lintegral_congr_ae (he.mono fun ω hω => congrArg (· A) hω)).trans (hmean A hA)

/-- The recursion for the small masses of unit cubes: a restart at the time two, and two
separated unit cubes in the dilated cube. -/
theorem measure_unitCube_small_le {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2) (hk : SatisfiesK2 k₀ 1 φ)
    (hE' : IsSmoothContVersion hX β E') (hv : energyExponent d σS2 β < 2 * d)
    {Θ : Set (Fin d → ℝ)}
    (H : ∀ θ ∈ Θ, ∀ hθ : θ ∈ sumZero d,
      ∀ (Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (hΞm : Measurable Ξ)
      (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ),
      ∃ τ : Ω → Measure (EuclideanSpace ℝ (Fin d)), IsTiltLimit hX β hd hv0 θ Ξ τ ∧
        (∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Measurable f → (∃ c, ∀ x, |f x| ≤ c) →
          Bornology.IsBounded (Function.support f) →
          ∀ᵐ ω ∂P, Tendsto (fun j : ℕ => ∫ x, f x * tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ Ξ hΞm hΞ
            j ω x (detOneFlow_mul_frame_det_ne_zero hE' hΞ j ω x)) atTop (𝓝 (∫ x, f x ∂τ ω))) ∧
        ∀ A, MeasurableSet A → ∫⁻ ω, τ ω A ∂P = volume A)
    (hθΘ : θ ∈ Θ) (hθ : θ ∈ sumZero d)
    (hI : qrRate d hd (energyExponent d σS2 β) hv0
      (tiltPoint d hd (energyExponent d σS2 β) θ hθ) < d)
    {B : ℝ} (hB : 0 < B)
    (hBw : ∀ (Γ O : Matrix (Fin d) (Fin d) ℝ), O ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ hG : (Γ * O).det ≠ 0, Γ.det = 1 → ∀ t : ℝ, 0 ≤ t →
        1 ≤ matrixOpNorm Γ ∧ Real.exp (-(B * t)) * matrixOpNorm Γ ^ (-B) ≤
          Real.exp (θ ⬝ᵥ (qrLog (Γ * O) hG - t • qrDrift d hd (energyExponent d σS2 β)) -
            qrRate d hd (energyExponent d σS2 β) hv0
              (tiltPoint d hd (energyExponent d σS2 β) θ hθ) * t))
    {q C : ℝ} (hq : 0 < q) (a : EuclideanSpace ℝ (Fin d))
    (hCb : let M := flowBallSup σS2 σΩ2 β E' (2 : ℕ) (B * q) a (√d + 1)
      AEMeasurable M P ∧ ∫⁻ ω, M ω ∂P ≤ ENNReal.ofReal C)
    {σ : Ω → Measure (EuclideanSpace ℝ (Fin d))} (hσ : IsTiltLimit hX β hd hv0 θ Ξ σ)
    {m : ℝ} (u : ℝ) {t : ℝ≥0∞}
    (ht : ∀ Ξ' (τ : Ω → Measure (EuclideanSpace ℝ (Fin d))), IsTiltLimit hX β hd hv0 θ Ξ' τ →
      ∀ b, P {ω | τ ω (closedCube b 1 one_pos) ≤ ENNReal.ofReal (Real.exp (-u))} ≤ t) :
    P {ω | σ ω (closedCube a 1 one_pos) ≤
        ENNReal.ofReal (Real.exp (-(u + m + (2 * B + 2 * d))))} ≤
      ENNReal.ofReal (C * Real.exp (-(q * m))) + t ^ 2 := by
  let S := flowBallSup σS2 σΩ2 β E' (2 : ℕ) (B * q) a (√d + 1)
  obtain ⟨Y, Ξ', ρ, hY, hρ, hlow, hlaw⟩ := exists_restart_mass (hθ := hθ) hS hΩ
    (SatisfiesK2.satisfiesK1 hd hk) (SatisfiesK2.apply_zero hd hk) hE' hv hI (H θ hθΘ hθ) hB hBw
    hσ 2 (measurableSet_tiltCube a one_pos) (by positivity : 0 < √(d : ℝ) + 1)
    (tiltCube_subset_ball a one_pos (by linarith : √(d : ℝ) * 1 < √d + 1)) (mul_pos hB hq)
  let e : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(u + 2 * d)))
  -- A small mass comes from a large flow or from a small restarted mass.
  have hsplit : ∀ᵐ ω ∂P, σ ω (closedCube a 1 one_pos) ≤
      ENNReal.ofReal (Real.exp (-(u + m + (2 * B + 2 * d)))) →
        ENNReal.ofReal (Real.exp (q * m)) ≤ S ω ∨ Y ω ≤ e := by
    filter_upwards [hlow] with ω ⟨_, hω⟩ hsmall
    by_contra! hc
    have hSm : ENNReal.ofReal (Real.exp (-m)) ≤ S ω ^ (-(B / (B * q))) := by
      refine le_trans (le_of_eq ?_) (ennreal_rpow_le_rpow_of_nonpos hc.1.le
        (neg_nonpos.2 (by positivity)))
      rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
      congr 2
      field_simp
    have hstrict : ENNReal.ofReal (Real.exp (-(u + m + (2 * B + 2 * d)))) <
        ENNReal.ofReal (Real.exp (-(B * (2 : ℕ)))) * ENNReal.ofReal (Real.exp (-m)) * Y ω := by
      have he : ENNReal.ofReal (Real.exp (-(u + m + (2 * B + 2 * d)))) =
          ENNReal.ofReal (Real.exp (-(B * (2 : ℕ)))) * ENNReal.ofReal (Real.exp (-m)) * e := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (by positivity),
          ← Real.exp_add, ← Real.exp_add]
        congr 2
        push_cast
        ring
      rw [he]
      exact ENNReal.mul_lt_mul_right (by positivity) (by finiteness) hc.2
    refine (hstrict.trans_le ?_).not_ge (hω.trans hsmall)
    gcongr
  have hYe : P {ω | Y ω ≤ e} ≤ t ^ 2 := by
    have hd0 : 0 < d := by omega
    let h : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd0⟩ 2
    let b₀ : EuclideanSpace ℝ (Fin d) := Real.exp ((2 : ℕ) : ℝ) • a + 0
    let b₁ : EuclideanSpace ℝ (Fin d) := Real.exp ((2 : ℕ) : ℝ) • a + h
    have he3 : (3 : ℝ) ≤ Real.exp ((2 : ℕ) : ℝ) * 1 := by
      have := Real.add_one_le_exp ((2 : ℕ) : ℝ)
      push_cast at this ⊢
      linarith
    have hh (i : Fin d) : 0 ≤ h i ∧ h i ≤ 2 := by
      by_cases hi : i = ⟨0, hd0⟩ <;> simp [h, hi]
    have hsub₀ := unitCube_subset_preimage a one_pos 2 0 (fun i => le_rfl)
      (fun i => by simp only [PiLp.zero_apply]; linarith)
    have hsub₁ := unitCube_subset_preimage a one_pos 2 h (fun i => (hh i).1)
      (fun i => by linarith [(hh i).2])
    have hsep : ∀ x ∈ closedCube b₀ 1 one_pos, ∀ y ∈ closedCube b₁ 1 one_pos, 1 ≤ ‖x - y‖ := by
      intro x hx y hy
      have hx' := (mem_tiltCube one_pos).1 hx ⟨0, hd0⟩
      have hy' := (mem_tiltCube one_pos).1 hy ⟨0, hd0⟩
      have hh0 : h ⟨0, hd0⟩ = 2 := by simp [h]
      simp only [b₀, b₁, PiLp.add_apply, PiLp.zero_apply, hh0] at hx' hy'
      have hn := PiLp.norm_apply_le (x - y) ⟨0, hd0⟩
      rw [PiLp.sub_apply, Real.norm_eq_abs, abs_sub_comm] at hn
      exact le_trans (by linarith [le_abs_self (y ⟨0, hd0⟩ - x ⟨0, hd0⟩)]) hn
    have hYm : NullMeasurableSet {ω | Y ω ≤ e} P := hY.nullMeasurableSet_preimage measurableSet_Iic
    have hF : Measurable ((Iic e).indicator (1 : ℝ≥0∞ → ℝ≥0∞)) :=
      measurable_one.indicator measurableSet_Iic
    have hl := hlaw _ hF
    have hl' : P {ω | Y ω ≤ e} = ∫⁻ ω, (Iic e).indicator (1 : ℝ≥0∞ → ℝ≥0∞) (Y ω) ∂P := by
      rw [← lintegral_indicator_one₀ hYm]
      rfl
    rw [hl', hl]
    refine (lintegral_mono_ae (g := fun _ => t ^ 2) ?_).trans (by simp)
    filter_upwards [hρ] with ω hω
    let τ := fun v => ρ (ω, v)
    obtain ⟨hθ', hm', ho', _, _, _, _, hτf, _⟩ := id hω
    obtain ⟨hlim, _⟩ := tests_of_exists hE' (H θ hθΘ hθ (Ξ' ω) hm' ho') hω
    calc
      _ ≤ ∫⁻ v, {v | τ v (closedCube b₀ 1 one_pos) ≤ ENNReal.ofReal (Real.exp (-u)) ∧
          τ v (closedCube b₁ 1 one_pos) ≤ ENNReal.ofReal (Real.exp (-u))}.indicator 1 v ∂P := by
        refine lintegral_mono fun v => ?_
        by_cases hv : ENNReal.ofReal (Real.exp (-(d * ((2 : ℕ) : ℝ)))) * ρ (ω, v)
            ((fun y => Real.exp (-((2 : ℕ) : ℝ)) • y) ⁻¹' closedCube a 1 one_pos) ≤ e
        · have hee : e = ENNReal.ofReal (Real.exp (-(d * ((2 : ℕ) : ℝ)))) *
              ENNReal.ofReal (Real.exp (-u)) := by
            rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
            dsimp only [e]
            congr 2
            push_cast
            ring
          have hv' := hv
          rw [hee, ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
            ENNReal.ofReal_ne_top] at hv'
          have hmem : v ∈ {v | τ v (closedCube b₀ 1 one_pos) ≤ ENNReal.ofReal (Real.exp (-u)) ∧
              τ v (closedCube b₁ 1 one_pos) ≤ ENNReal.ofReal (Real.exp (-u))} :=
            ⟨(measure_mono hsub₀).trans hv', (measure_mono hsub₁).trans hv'⟩
          rw [indicator_of_mem (mem_Iic.2 hv), indicator_of_mem hmem]
          exact le_rfl
        · rw [indicator_of_notMem (fun h => hv (mem_Iic.1 h))]
          exact zero_le
      _ ≤ _ := lintegral_indicator_one_le _
      _ = _ := measure_tiltMass_le_inter hk hE' hτf hsep (measurableSet_tiltCube _ _)
        (isBounded_tiltCube _ _) (measurableSet_tiltCube _ _) (isBounded_tiltCube _ _)
        hlim (Real.exp_nonneg _)
      _ ≤ t * t := mul_le_mul' (ht _ _ hω _) (ht _ _ hω _)
      _ = t ^ 2 := (sq t).symm
  calc
    _ ≤ P ({ω | ENNReal.ofReal (Real.exp (q * m)) ≤ S ω} ∪ {ω | Y ω ≤ e}) :=
      measure_mono_ae (hsplit.mono fun ω h => h)
    _ ≤ P {ω | ENNReal.ofReal (Real.exp (q * m)) ≤ S ω} + P {ω | Y ω ≤ e} := measure_union_le _ _
    _ ≤ _ := by
      refine add_le_add ?_ hYe
      refine (meas_ge_le_lintegral_div hCb.1 (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
        ENNReal.ofReal_ne_top).trans ?_
      refine (ENNReal.div_le_div_right hCb.2 _).trans_eq ?_
      rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), Real.exp_neg, div_eq_mul_inv]

end MatrixChaos.Spectra
