module

public import MatrixChaos.Spectra.TiltUniform.ComplexWeight
public import MatrixChaos.Spectra.TiltAssembly.FrameLog
public import MatrixChaos.Separable.Restart.Chaos
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import MatrixChaos.Spectra.TiltAssembly.ComplexMean
import MatrixChaos.Spectra.Tilt.Weight
import MatrixChaos.Separable.Restart.Process
import MatrixChaos.Common.FieldLaw.Freezing
import MatrixChaos.Common.Law.NullSets
import MatrixChaos.Spectra.QR.Algebra

/-! The two band properties of the complex tilt increment (`12-spectra.tex:157`): it is a function
of the past and of its own band, and it is conditionally centred when independent bands are
revealed. -/

public section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped NNReal

namespace MatrixChaos.Spectra

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {Ξ₀ : Matrix (Fin d) (Fin d) ℝ}

/-- The increment of the complex tilt weight over the band `j` (`12-spectra.tex:157`). -/
@[expose] noncomputable def complexTiltIncrement (hd : 2 ≤ d)
    (hE' : IsSmoothContVersion hX β E') (hΞ₀ : Ξ₀ ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (ζ : Fin d → ℂ) (j : ℕ) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  let v := energyExponent d σS2 β
  complexTiltWeight (spectraK d hd v) ((j : ℝ) + 1)
      (frameLog hE' hΞ₀ (j + 1 : ℕ) ω x - ((j : ℝ) + 1) • qrDrift d hd v) ζ -
    complexTiltWeight (spectraK d hd v) j
      (frameLog hE' hΞ₀ j ω x - (j : ℝ) • qrDrift d hd v) ζ

private noncomputable def logTest (G : Matrix (Fin d) (Fin d) ℝ) : Fin d → ℝ :=
  if h : G.det ≠ 0 then qrLog G h else 0

private theorem measurable_logTest : Measurable (logTest (d := d)) := by
  have hm := measurable_qrLog (measurable_subtype_coe
    (p := fun G : Matrix (Fin d) (Fin d) ℝ => G ∈ {G | G.det ≠ 0})) Subtype.property
  exact hm.dite (g := fun _ => 0) measurable_const
    (continuous_id.matrix_det.measurable (measurableSet_singleton (0 : ℝ))).compl

private theorem measurable_matrixMul :
    Measurable fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ => p.2 * p.1 :=
  let _ : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  (continuous_snd.matrix_mul continuous_fst).measurable

private noncomputable def complexBandTest (k a : ℝ) (ℓ : Fin d → ℝ) (ζ : Fin d → ℂ)
    (p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) : ℂ :=
  complexTiltWeight k (a + 1) (logTest (p.2 * p.1) - (a + 1) • ℓ) ζ -
    complexTiltWeight k a (logTest p.1 - a • ℓ) ζ

private theorem measurable_complexWeight_log (k t : ℝ) (ζ : Fin d → ℂ) :
    Measurable fun L : Fin d → ℝ => complexTiltWeight k t L ζ := by
  unfold complexTiltWeight
  fun_prop

private theorem measurable_complexBandTest (k a : ℝ) (ℓ : Fin d → ℝ) (ζ : Fin d → ℂ) :
    Measurable (complexBandTest k a ℓ ζ) :=
  ((measurable_complexWeight_log k _ ζ).comp
    ((measurable_logTest.comp measurable_matrixMul).sub_const _)).sub
    ((measurable_complexWeight_log k _ ζ).comp
      ((measurable_logTest.comp measurable_fst).sub_const _))

/-- The cocycle rule: the increment is the past weight times a centred factor in the frame of the
past. -/
private theorem complexBandTest_eq (k a : ℝ) (ℓ : Fin d → ℝ) (ζ : Fin d → ℂ)
    {G B : Matrix (Fin d) (Fin d) ℝ} (hG : G.det ≠ 0) (hB : B.det ≠ 0) :
    complexBandTest k a ℓ ζ (G, B) = complexTiltWeight k a (logTest G - a • ℓ) ζ *
      (complexTiltWeight k 1 (logTest (B * qrFrame G hG) - (1 : ℝ) • ℓ) ζ - 1) := by
  have hBG : (B * G).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hB hG
  have hBO : (B * qrFrame G hG).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero hB (Matrix.UnitaryGroup.det_isUnit
      ⟨qrFrame G hG, qrFrame_mem_orthogonalGroup G hG⟩).ne_zero
  have hL : logTest (B * G) = logTest (B * qrFrame G hG) + logTest G := by
    simp only [logTest, dite_eq_left hBG, dite_eq_left hBO, dite_eq_left hG]
    exact qrLog_mul B G hB hG
  rw [complexBandTest, mul_sub, mul_one, hL]
  congr 1
  simp only [complexTiltWeight, ← Complex.exp_add]
  congr 1
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one, mul_sub, mul_add, add_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- Rescaling and rotating a matrix is measurable. -/
private theorem measurable_smul_mul (s : ℝ) (O : Matrix (Fin d) (Fin d) ℝ) :
    Measurable fun A : Matrix (Fin d) (Fin d) ℝ => (s • A) * O :=
  (((continuous_const_smul s).matrix_mul continuous_const) :
    Continuous fun A : Matrix (Fin d) (Fin d) ℝ => (s • A) * O).measurable

private theorem measurable_matrixSmul (s : ℝ) :
    Measurable fun A : Matrix (Fin d) (Fin d) ℝ => s • A :=
  (continuous_const_smul s : Continuous fun A : Matrix (Fin d) (Fin d) ℝ => s • A).measurable

private theorem measurable_frameLog_apply (hE' : IsSmoothContVersion hX β E')
    (hΞ₀ : Ξ₀ ∈ Matrix.orthogonalGroup (Fin d) ℝ) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable fun ω => frameLog hE' hΞ₀ t ω x := by
  have hp : Measurable fun ω : Ω => (ω, x) := measurable_id.prodMk measurable_const
  have h := (measurable_frameLog hE' hΞ₀ t).comp hp
  simpa only [Function.comp_def, Function.uncurry_apply_pair] using h

private theorem measurable_frameWeight (hE' : IsSmoothContVersion hX β E')
    (hΞ₀ : Ξ₀ ∈ Matrix.orthogonalGroup (Fin d) ℝ) (k u : ℝ) (t : ℝ≥0) (ℓ : Fin d → ℝ)
    (ζ : Fin d → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable fun ω => complexTiltWeight k u (frameLog hE' hΞ₀ t ω x - ℓ) ζ :=
  (measurable_complexWeight_log k u ζ).comp ((measurable_frameLog_apply hE' hΞ₀ t x).sub_const ℓ)

variable {hd : 2 ≤ d}

private theorem measurable_complexTiltIncrement (hE' : IsSmoothContVersion hX β E')
    (hΞ₀ : Ξ₀ ∈ Matrix.orthogonalGroup (Fin d) ℝ) (ζ : Fin d → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    Measurable fun ω => complexTiltIncrement hd hE' hΞ₀ ζ j ω x := by
  unfold complexTiltIncrement
  exact (measurable_frameWeight hE' hΞ₀ _ _ _ _ ζ x).sub
    (measurable_frameWeight hE' hΞ₀ _ _ _ _ ζ x)

/-- The normalized flow in the frame is adapted to the augmented past. -/
private theorem measurable_flow_past (hE' : IsSmoothContVersion hX β E') (hk0 : k₀ 0 = 1)
    (x : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    Measurable[augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u)) j]
      (fun ω => detOneFlow σS2 σΩ2 β E' j ω x * Ξ₀) := by
  let : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  exact (measurable_smul_mul (Real.exp (β ^ 2 * tensorH σS2 σΩ2 * (j : ℝ≥0) / 2)) Ξ₀).comp
    (Separable.stronglyMeasurable_sepChaos_filtration hX hk0 β hE'.1.2.2 j x).measurable

private theorem integrable_frameWeight (hE' : IsSmoothContVersion hX β E')
    (hv : 0 < energyExponent d σS2 β) {O : Matrix (Fin d) (Fin d) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin d))
    (hL : IsDriftedBrownian (fun t ω => frameLog hE' hO t ω y)
      (qrDrift d hd (energyExponent d σS2 β)) (Matrix.of fun i j =>
        spectraK d hd (energyExponent d σS2 β) * projSumZero d (Pi.single j 1) i) P)
    {ζ : Fin d → ℂ} (hre : (fun i => (ζ i).re) ∈ sumZero d) (t : ℝ≥0) :
    Integrable (fun ω => complexTiltWeight (spectraK d hd (energyExponent d σS2 β)) t
      (frameLog hE' hO t ω y - (t : ℝ) • qrDrift d hd (energyExponent d σS2 β)) ζ) P := by
  have H := (integral_norm_rpow_complexTiltWeight hv hL ζ hre t 1).1
  simp only [Real.rpow_one] at H
  exact (integrable_norm_iff
    (measurable_frameWeight hE' hO _ t t _ ζ y).aestronglyMeasurable).1 H

private theorem ae_complexTiltIncrement_eq_bandTest (hE' : IsSmoothContVersion hX β E')
    (hΞ₀ : Ξ₀ ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hk : SatisfiesK1 k₀) (hk0 : k₀ 0 = 1)
    (ζ : Fin d → ℂ) (x : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    let c := β ^ 2 * tensorH σS2 σΩ2 / 2
    let B := sepChaos (Separable.isSepNoise_restart hX j hk.1) β 1 (Real.exp (j : ℝ) • x)
    let v := energyExponent d σS2 β
    (fun ω => complexTiltIncrement hd hE' hΞ₀ ζ j ω x) =ᵐ[P] fun ω =>
      complexBandTest (spectraK d hd v) j (qrDrift d hd v) ζ
        (detOneFlow σS2 σΩ2 β E' j ω x * Ξ₀, Real.exp c • B ω) := by
  intro c B v
  have hlog (t : ℝ≥0) (ω : Ω) :
      logTest (detOneFlow σS2 σΩ2 β E' t ω x * Ξ₀) = frameLog hE' hΞ₀ t ω x :=
    dite_eq_left (detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hΞ₀) t ω x)
  filter_upwards [hE'.1.2.2.2 ((j : ℝ≥0) + 1) x, hE'.1.2.2.2 j x,
    Separable.sepChaos_restart_ae hX hk hk0 β j 1 x] with ω ht hs hr
  have he : E' ((j : ℝ≥0) + 1) ω x = B ω * E' j ω x :=
    ht.trans (hr.trans (congrArg (B ω * ·) hs.symm))
  have hrest : detOneFlow σS2 σΩ2 β E' (j + 1 : ℕ) ω x * Ξ₀ =
      (Real.exp c • B ω) * (detOneFlow σS2 σΩ2 β E' j ω x * Ξ₀) := by
    have hc : β ^ 2 * tensorH σS2 σΩ2 * (((j : ℝ≥0) + 1 : ℝ≥0) : ℝ) / 2 =
        c + β ^ 2 * tensorH σS2 σΩ2 * ((j : ℝ≥0) : ℝ) / 2 := by
      push_cast
      ring
    rw [show ((j + 1 : ℕ) : ℝ≥0) = (j : ℝ≥0) + 1 from Nat.cast_succ j]
    simp only [detOneFlow, hc, he, Real.exp_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_assoc]
    rw [mul_comm (Real.exp c)]
  simp only [complexBandTest, ← hrest, hlog, complexTiltIncrement, v]

/-- The complex increment is measurable for the augmented past together with its own band. -/
theorem measurable_complexTiltIncrement_of_band (hE' : IsSmoothContVersion hX β E')
    (hΞ₀ : Ξ₀ ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hk : SatisfiesK1 k₀) (hk0 : k₀ 0 = 1)
    (ζ : Fin d → ℂ) (x : EuclideanSpace ℝ (Fin d)) (j : ℕ)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) :
    letI : MeasurableSpace Ω := mΩ
    ∀ (_ : (augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u)) j :
      MeasurableSpace Ω) ≤ m)
    (_ : Measurable[m] (sepChaos (Separable.isSepNoise_restart hX j hk.1) β 1
      (Real.exp (j : ℝ) • x) : Ω → Matrix (Fin d) (Fin d) ℝ)),
    Measurable[m] (fun ω => complexTiltIncrement hd hE' hΞ₀ ζ j ω x) := by
  let _ : MeasurableSpace Ω := mΩ
  intro hpast hband
  have hG := (measurable_flow_past (Ξ₀ := Ξ₀) hE' hk0 x j).mono hpast le_rfl
  have hg := (measurable_complexBandTest (spectraK d hd (energyExponent d σS2 β)) j
    (qrDrift d hd (energyExponent d σS2 β)) ζ).comp
      (hG.prodMk ((measurable_matrixSmul (Real.exp (β ^ 2 * tensorH σS2 σΩ2 / 2))).comp hband))
  have hnull : MeasurableSpace.generateFrom {a | MeasurableSet[mΩ] a ∧ P a = 0} ≤ m :=
    le_sup_right.trans hpast
  exact (measurable_sup_nullSets_of_ae_eq hm (measurable_complexTiltIncrement hE' hΞ₀ ζ x j) hg
    (ae_complexTiltIncrement_eq_bandTest hE' hΞ₀ hk hk0 ζ x j)).mono (sup_le le_rfl hnull) le_rfl

private theorem identDistrib_restart_one (hE' : IsSmoothContVersion hX β E')
    (hk : SatisfiesK1 k₀) (x : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    IdentDistrib (sepChaos (Separable.isSepNoise_restart hX j hk.1) β 1 (Real.exp (j : ℝ) • x))
      (fun ω => E' 1 ω (0 : EuclideanSpace ℝ (Fin d))) P P := by
  have H := (Separable.identDistrib_sepChaos_restart_center hX hk β j x).comp
    (measurable_pi_apply (1, (0 : EuclideanSpace ℝ (Fin d))))
  have H' : IdentDistrib (sepChaos (Separable.isSepNoise_restart hX j hk.1) β 1
      (Real.exp (j : ℝ) • x)) (sepChaos hX β 1 0) P P := by
    simpa only [Function.comp_def, smul_zero, add_zero, NNReal.coe_natCast] using H
  exact ⟨H'.aemeasurable_fst, H'.aemeasurable_snd.congr (hE'.1.2.2.2 1 0).symm,
    H'.map_eq.trans (Measure.map_congr (hE'.1.2.2.2 1 0).symm)⟩

/-- For a frozen past the mean over the fresh band vanishes. -/
private theorem integral_complexBandTest (hE' : IsSmoothContVersion hX β E')
    (hk : SatisfiesK1 k₀) (hv : 0 < energyExponent d σS2 β)
    (hL : ∀ (O : Matrix (Fin d) (Fin d) ℝ) (hO : O ∈ Matrix.orthogonalGroup (Fin d) ℝ),
      IsDriftedBrownian (fun t ω => frameLog hE' hO t ω 0)
        (qrDrift d hd (energyExponent d σS2 β)) (Matrix.of fun i j =>
          spectraK d hd (energyExponent d σS2 β) * projSumZero d (Pi.single j 1) i) P)
    {ζ : Fin d → ℂ} (hre : (fun i => (ζ i).re) ∈ sumZero d) (him : (fun i => (ζ i).im) ∈ sumZero d)
    (x : EuclideanSpace ℝ (Fin d)) (j : ℕ) {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.det ≠ 0) :
    (∫ u, complexBandTest (spectraK d hd (energyExponent d σS2 β)) j
      (qrDrift d hd (energyExponent d σS2 β)) ζ
      (G, Real.exp (β ^ 2 * tensorH σS2 σΩ2 / 2) •
        sepChaos (Separable.isSepNoise_restart hX j hk.1) β 1 (Real.exp (j : ℝ) • x) u)
          ∂P) = 0 := by
  let k := spectraK d hd (energyExponent d σS2 β)
  let ℓ := qrDrift d hd (energyExponent d σS2 β)
  let c := β ^ 2 * tensorH σS2 σΩ2 / 2
  have hO := qrFrame_mem_orthogonalGroup G hG
  have hh : Measurable fun M : Matrix (Fin d) (Fin d) ℝ =>
      complexBandTest k j ℓ ζ (G, Real.exp c • M) :=
    (measurable_complexBandTest k j ℓ ζ).comp (measurable_const.prodMk (measurable_matrixSmul _))
  refine ((identDistrib_restart_one hE' hk x j).comp hh).integral_eq.trans ?_
  have hterm (u : Ω) : complexBandTest k j ℓ ζ (G, Real.exp c • E' 1 u 0) =
      complexTiltWeight k j (logTest G - (j : ℝ) • ℓ) ζ *
        (complexTiltWeight k (1 : ℝ≥0) (frameLog hE' hO 1 u 0 - ((1 : ℝ≥0) : ℝ) • ℓ) ζ - 1) := by
    have hc : Real.exp c • E' 1 u (0 : EuclideanSpace ℝ (Fin d)) =
        detOneFlow σS2 σΩ2 β E' 1 u 0 := by simp [detOneFlow, c]
    have hlog : logTest (detOneFlow σS2 σΩ2 β E' 1 u 0 * qrFrame G hG) = frameLog hE' hO 1 u 0 :=
      dite_eq_left (detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hO) 1 u 0)
    rw [hc, complexBandTest_eq k j ℓ ζ hG (detOneFlow_det_ne_zero hE' 1 u 0), NNReal.coe_one, hlog]
  change (∫ u, complexBandTest k j ℓ ζ (G, Real.exp c • E' 1 u 0) ∂P) = 0
  simp_rw [hterm]
  rw [integral_const_mul, integral_sub (integrable_frameWeight hE' hv hO 0 (hL _ hO) hre 1)
    (integrable_const _), integral_complexTiltWeight hv (hL _ hO) hre him 1]
  simp

private theorem integrable_complexTiltIncrement (hE' : IsSmoothContVersion hX β E')
    (hΞ₀ : Ξ₀ ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hv : 0 < energyExponent d σS2 β)
    (x : EuclideanSpace ℝ (Fin d))
    (hL : IsDriftedBrownian (fun t ω => frameLog hE' hΞ₀ t ω x)
      (qrDrift d hd (energyExponent d σS2 β)) (Matrix.of fun i j =>
        spectraK d hd (energyExponent d σS2 β) * projSumZero d (Pi.single j 1) i) P)
    {ζ : Fin d → ℂ} (hre : (fun i => (ζ i).re) ∈ sumZero d) (j : ℕ) :
    Integrable (fun ω => complexTiltIncrement hd hE' hΞ₀ ζ j ω x) P := by
  have h₁ := integrable_frameWeight hE' hv hΞ₀ x hL hre (j + 1 : ℕ)
  have h₂ := integrable_frameWeight hE' hv hΞ₀ x hL hre j
  simp only [NNReal.coe_natCast, Nat.cast_add, Nat.cast_one] at h₁ h₂
  unfold complexTiltIncrement
  simp only [Nat.cast_add, Nat.cast_one]
  exact h₁.sub h₂

/-- Revealing independent bands elsewhere leaves both components of the complex increment
conditionally centred. The Brownian input is the fixed-frame law of Lemma 12.4(i). -/
theorem condExp_complexTiltIncrement (hE' : IsSmoothContVersion hX β E')
    (hΞ₀ : Ξ₀ ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hk : SatisfiesK1 k₀) (hk0 : k₀ 0 = 1)
    (hv : 0 < energyExponent d σS2 β)
    (hL : ∀ (y : EuclideanSpace ℝ (Fin d)) (O : Matrix (Fin d) (Fin d) ℝ)
      (hO : O ∈ Matrix.orthogonalGroup (Fin d) ℝ),
      let v := energyExponent d σS2 β
      IsDriftedBrownian (fun t ω => frameLog hE' hO t ω y) (qrDrift d hd v)
        (Matrix.of fun i j => spectraK d hd v * projSumZero d (Pi.single j 1) i) P)
    {ζ : Fin d → ℂ} (hre : (fun i => (ζ i).re) ∈ sumZero d) (him : (fun i => (ζ i).im) ∈ sumZero d)
    (x : EuclideanSpace ℝ (Fin d)) (j : ℕ) {m : MeasurableSpace Ω} (hm : m ≤ mΩ) :
    letI : MeasurableSpace Ω := mΩ
    ∀ (_ : (augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u)) j :
      MeasurableSpace Ω) ≤ m)
    (_ : Indep (MeasurableSpace.comap
      (sepChaos (Separable.isSepNoise_restart hX j hk.1) β 1 (Real.exp (j : ℝ) • x))
        inferInstance) m P),
    P[(fun ω => (complexTiltIncrement hd hE' hΞ₀ ζ j ω x).re) | m] =ᵐ[P] 0 ∧
      P[(fun ω => (complexTiltIncrement hd hE' hΞ₀ ζ j ω x).im) | m] =ᵐ[P] 0 := by
  let _ : MeasurableSpace Ω := mΩ
  intro hpast hband
  let : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hG := (measurable_flow_past (Ξ₀ := Ξ₀) hE' hk0 x j).mono hpast le_rfl
  have hD := integrable_complexTiltIncrement (Ξ₀ := Ξ₀) hE' hΞ₀ hv x (hL x Ξ₀ hΞ₀) hre j
  have he := ae_complexTiltIncrement_eq_bandTest (hd := hd) hE' hΞ₀ hk hk0 ζ x j
  let h (p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) : ℂ :=
    complexBandTest (spectraK d hd (energyExponent d σS2 β)) j
      (qrDrift d hd (energyExponent d σS2 β)) ζ
      (p.1, Real.exp (β ^ 2 * tensorH σS2 σΩ2 / 2) • p.2)
  have hh : Measurable h :=
    (measurable_complexBandTest _ _ _ ζ).comp
      (measurable_fst.prodMk ((measurable_matrixSmul _).comp measurable_snd))
  have hC : P[(fun ω => complexTiltIncrement hd hE' hΞ₀ ζ j ω x) | m] =ᵐ[P] 0 := by
    refine ((condExp_congr_ae (m := m) he).trans (condExp_comp_indep_eq (h := h) hm hG
      (sepChaos (Separable.isSepNoise_restart hX j hk.1) β 1 (Real.exp (j : ℝ) • x)).measurable
      hband hh (hD.congr he))).trans (.of_forall fun ω => ?_)
    exact integral_complexBandTest hE' hk hv (fun O hO => hL 0 O hO) hre him x j
      (detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hΞ₀) j ω x)
  have hcomp (T : ℂ →L[ℝ] ℝ) :
      P[(fun ω => T (complexTiltIncrement hd hE' hΞ₀ ζ j ω x)) | m] =ᵐ[P] 0 := by
    filter_upwards [T.comp_condExp_comm (m := m) hD, hC] with ω h₁ h₂
    refine h₁.symm.trans ?_
    change T _ = 0
    rw [h₂, Pi.zero_apply, map_zero]
  exact ⟨hcomp Complex.reCLM, hcomp Complex.imCLM⟩

end MatrixChaos.Spectra
