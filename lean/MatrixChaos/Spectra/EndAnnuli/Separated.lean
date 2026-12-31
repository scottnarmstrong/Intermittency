module

public import MatrixChaos.Spectra.EndAnnuli.Fresh
import MatrixChaos.Frozen.SatisfiesK2_apply_zero
import MatrixChaos.Lengths.GramSde.Eq.Orth
import MatrixChaos.Spectra.QR.Algebra
import Mathlib.MeasureTheory.Integral.Prod

/-! # The mass of a set away from the root, under the bias at the root (`12-spectra.tex:179`)

Let `Q` be at distance at least `e^{-l}` from the root `x`. Under the bias `w_T(x)` the fresh mass
`∫_Q w'_T / w'_j` of a second weight with a fixed tilt and a constant frame has mean at most
`|Q| C^{l-j}`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped NNReal ENNReal

namespace MatrixChaos.Spectra

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {R : Matrix (Fin d) (Fin d) ℝ}

variable (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
  {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ) (hβ : β ≠ 0)
  (hv : energyExponent d σS2 β < 2 * d) (hE' : IsSmoothContVersion hX β E')
  (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ)
  (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {θ : ℕ → Fin d → ℝ}
  (hθ : ∀ i, θ i ∈ sumZero d) {e : Fin d → ℝ} (he : e ∈ sumZero d)

private theorem continuous_freshRatio (hd : 2 ≤ d) (hE' : IsSmoothContVersion hX β E')
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (e : Fin d → ℝ) (j T : ℕ) (ω : Ω) :
    Continuous (freshRatio hd hE' (fun _ => hR) (fun _ => e) j T ω) := by
  have h (n : ℕ) : Continuous fun y => rootWeight hd hE' (fun _ => hR) (fun _ => e) n ω y := by
    simp only [rootWeight, variableTilt_const]
    have h₁ := continuous_bandLengths hE' hR n ω
    have h₀ := continuous_bandLengths hE' hR 0 ω
    fun_prop
  exact (h T).div (h j) fun y => (variableTilt_pos hd _ _ _ j).ne'

private theorem measurable_setLIntegral_of_continuous {α : Type*} {m : MeasurableSpace α}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    {f : α → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ y : S, Measurable fun a => f a y)
    (hc : ∀ a, Continuous fun y : S => f a y) :
    Measurable fun a => ∫⁻ y in S, ENNReal.ofReal (f a y) := by
  have hm := measurable_uncurry_of_continuous_of_measurable (u := fun (y : S) a => f a y) hc hf
  have : SigmaFinite (volume.comap ((↑) : S → EuclideanSpace ℝ (Fin d))) := by
    refine .of_map _ measurable_subtype_coe.aemeasurable ?_
    rw [(MeasurableEmbedding.subtype_coe hS).map_comap]
    infer_instance
  simp only [← lintegral_subtype_comap hS]
  exact Measurable.lintegral_prod_right' (f := fun p : α × S => ENNReal.ofReal (f p.1 p.2))
    (hm.comp measurable_swap).ennreal_ofReal

private theorem measurable_exp_tilt_div {α : Type*} {m : MeasurableSpace α} (e ℓ : Fin d → ℝ)
    (c : ℝ) {L₁ L₂ L₀ : α → Fin d → ℝ} (h₁ : Measurable L₁) (h₂ : Measurable L₂)
    (h₀ : Measurable L₀) (a b : ℝ) :
    Measurable fun ω => Real.exp (e ⬝ᵥ (L₁ ω - L₀ ω - a • ℓ) - c * a) /
      Real.exp (e ⬝ᵥ (L₂ ω - L₀ ω - b • ℓ) - c * b) := by
  have hf {L : α → Fin d → ℝ} (h : Measurable L) (a : ℝ) :
      Measurable fun ω => Real.exp (e ⬝ᵥ (L ω - L₀ ω - a • ℓ) - c * a) := by
    refine Real.measurable_exp.comp (Measurable.sub_const ?_ _)
    exact Finset.measurable_fun_sum _ fun i _ =>
      ((((measurable_pi_apply i).comp h).sub ((measurable_pi_apply i).comp h₀)).sub_const
        _).const_mul _
  exact (hf h₁ a).div (hf h₂ b)

/-- The fresh part at a point of `S` is a function of the past at `l ≥ j` and of the flow on
`S`. -/
private theorem measurable_freshRatio_away (hk₀1 : k₀ 0 = 1) (hd : 2 ≤ d)
    (hE' : IsSmoothContVersion hX β E') (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (e : Fin d → ℝ) {j l : ℕ} (hjl : j ≤ l) (T : ℕ) {S : Set (EuclideanSpace ℝ (Fin d))}
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ S) :
    Measurable[awayField hX β E' l T S]
      fun ω => freshRatio hd hE' (fun _ => hR) (fun _ => e) j T ω y := by
  have hpast {n : ℕ} (h : n ≤ l) : Measurable[awayField hX β E' l T S]
      fun ω => bandLengths hE' (fun _ => hR) n ω y :=
    (measurable_bandLengths hk₀1 hE' (fun _ => hR) y n).mono
      (((bandPast hX).mono h).trans le_sup_left) le_rfl
  have hflow : Measurable[awayField hX β E' l T S] fun ω => detOneFlow σS2 σΩ2 β E' T ω y :=
    Measurable.of_comap_le ((le_iSup (fun y : S => MeasurableSpace.comap
      (fun ω => detOneFlow σS2 σΩ2 β E' T ω y) inferInstance) ⟨y, hy⟩).trans le_sup_right)
  have hT : Measurable[awayField hX β E' l T S] fun ω => bandLengths hE' (fun _ => hR) T ω y :=
    @measurable_qrLog _ _ (awayField hX β E' l T S) _ (gram_measurable_mul hflow
      (@measurable_const _ _ _ (awayField hX β E' l T S) _)) _
  simp only [freshRatio, rootWeight, variableTilt_const]
  exact measurable_exp_tilt_div e _ _ hT (hpast hjl) (hpast (Nat.zero_le _)) T j

theorem measurable_lintegral_freshRatio_away (hk₀1 : k₀ 0 = 1) (hd : 2 ≤ d)
    (hE' : IsSmoothContVersion hX β E') (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (e : Fin d → ℝ) {j l : ℕ} (hjl : j ≤ l) (T : ℕ) {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) :
    Measurable[awayField hX β E' l T S] fun ω => ∫⁻ y in S,
      ENNReal.ofReal (freshRatio hd hE' (fun _ => hR) (fun _ => e) j T ω y) := by
  have h (y : S) := measurable_freshRatio_away hk₀1 hd hE' hR e hjl T y.2
  have hc (ω : Ω) : Continuous fun y : S =>
      freshRatio hd hE' (fun _ => hR) (fun _ => e) j T ω y :=
    (continuous_freshRatio hd hE' hR e j T ω).comp continuous_subtype_val
  exact measurable_setLIntegral_of_continuous hS h hc

include hd hS hΩ hk₀ hβ hv hθ he in
/-- The mean of the fresh mass away from the root. -/
theorem lintegral_rootWeight_mul_freshMass_le {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : MeasurableSet Q) {x : EuclideanSpace ℝ (Fin d)} {j l T : ℕ} (hjl : j ≤ l) (hlT : l ≤ T)
    (hsep : ∀ y ∈ Q, Real.exp (-(l : ℝ)) ≤ ‖x - y‖) :
    ∫⁻ ω, ENNReal.ofReal (rootWeight hd hE' hΞ θ T ω x) * (∫⁻ y in Q,
        ENNReal.ofReal (freshRatio hd hE' (fun _ => hR) (fun _ => e) j T ω y)) ∂P ≤
      volume Q * ENNReal.ofReal (Real.exp (
        (tiltCost d hd (energyExponent d σS2 β) θ l - tiltCost d hd (energyExponent d σS2 β) θ j) +
        (tiltCost d hd (energyExponent d σS2 β) (fun _ => e) l -
          tiltCost d hd (energyExponent d σS2 β) (fun _ => e) j))) := by
  have hk0 := hk₀.apply_zero hd
  rw [lintegral_rootWeight_mul_away hd hS hΩ hk₀ hβ hv hE' hΞ hθ hlT hsep
    (measurable_lintegral_freshRatio_away hk0 hd hE' hR e hjl T hQ)]
  have hm : Measurable (Function.uncurry (freshRatio hd hE' (fun _ => hR) (fun _ => e) j T)) :=
    (measurable_freshRatio_past hk0 hd hE' measurable_const (fun _ => hR) _
      (hjl.trans hlT)).mono (sup_le_sup (MeasurableSpace.comap_mono ((bandPast hX).le T)) le_rfl)
        le_rfl
  have hwx : Measurable[bandPast hX l] fun ω => ENNReal.ofReal (rootWeight hd hE' hΞ θ l ω x) :=
    (measurable_variableTilt (measurable_bandLengths hk0 hE' hΞ x) l).ennreal_ofReal
  have hwx' := hwx.mono ((bandPast hX).le l) le_rfl
  calc
    _ = ∫⁻ ω, ∫⁻ y in Q, ENNReal.ofReal (rootWeight hd hE' hΞ θ l ω x) *
        ENNReal.ofReal (freshRatio hd hE' (fun _ => hR) (fun _ => e) j T ω y) ∂volume ∂P :=
      lintegral_congr fun ω => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ = ∫⁻ y in Q, ∫⁻ ω, ENNReal.ofReal (rootWeight hd hE' hΞ θ l ω x) *
        ENNReal.ofReal (freshRatio hd hE' (fun _ => hR) (fun _ => e) j T ω y) ∂P :=
      lintegral_lintegral_swap
        ((hwx'.comp measurable_fst).mul hm.ennreal_ofReal).aemeasurable
    _ ≤ ∫⁻ y in Q, ENNReal.ofReal (Real.exp (
        (tiltCost d hd (energyExponent d σS2 β) θ l - tiltCost d hd (energyExponent d σS2 β) θ j) +
        (tiltCost d hd (energyExponent d σS2 β) (fun _ => e) l -
          tiltCost d hd (energyExponent d σS2 β) (fun _ => e) j))) := by
      refine lintegral_mono fun y => ?_
      let W (n : ℕ) (ω : Ω) := rootWeight hd hE' (fun _ => hR) (fun _ => e) n ω y
      have hW (n : ℕ) (ω : Ω) : 0 < W n ω := variableTilt_pos hd _ _ _ n
      have hWm : Measurable[bandPast hX j] fun ω => ENNReal.ofReal (W j ω) :=
        (measurable_variableTilt
          (measurable_bandLengths hk0 hE' (fun _ => hR) y) j).ennreal_ofReal
      have hr (n : ℕ) (ω : Ω) : ENNReal.ofReal (rootWeight hd hE' hΞ θ l ω x) *
          ENNReal.ofReal (freshRatio hd hE' (fun _ => hR) (fun _ => e) j n ω y) =
          ENNReal.ofReal (W n ω) * (ENNReal.ofReal (rootWeight hd hE' hΞ θ l ω x) *
            (ENNReal.ofReal (W j ω))⁻¹) := by
        rw [freshRatio, div_eq_mul_inv, ENNReal.ofReal_mul (hW n ω).le,
          ENNReal.ofReal_inv_of_pos (hW j ω)]
        ring
      simp only [hr T]
      refine (lintegral_rootWeight_mul_past hd hS hΩ hk₀ hβ hv hE' (fun _ => hR) (fun _ => he) y hlT
        (hwx.mul (hWm.inv.mono ((bandPast hX).mono hjl) le_rfl))).trans_le ?_
      refine (lintegral_congr fun ω => (hr l ω).symm).trans_le ?_
      have h := lintegral_rootWeight_mul_freshRatio_rpow_le hd hS hΩ hk₀ hβ hv hE' hΞ
        (fun _ => hR) hθ (fun _ => he) x y hjl 1
      simp only [Real.rpow_one] at h
      refine h.trans_eq ?_
      congr 3
      ring
    _ = _ := by rw [setLIntegral_const, mul_comm]

end MatrixChaos.Spectra
