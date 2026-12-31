module

public import MatrixChaos.Spectra.Flow
public import MatrixChaos.Separable.Restart.Chaos
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import MatrixChaos.Spectra.Tilt.Weight
import MatrixChaos.Separable.Restart.Process
import MatrixChaos.Common.FieldLaw.Freezing
import MatrixChaos.Spectra.QR.Algebra
import MatrixChaos.Common.Law.NullSets

/-! Conditional centering of a tilt increment when other separated bands are revealed. -/

public section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal NNReal

namespace MatrixChaos.Spectra

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {hd : 2 ≤ d} {hv0 : 0 < energyExponent d σS2 β}
  {θ : Fin d → ℝ} {hθ : θ ∈ sumZero d}
  {Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {hΞm : Measurable Ξ} {hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ}

/-- The normalized exponential tilt of a frame matrix `G` at scale time `t`, set to `0` when `G` is singular. -/
@[expose] noncomputable def tiltTest (hd : 2 ≤ d) {v : ℝ} (hv : 0 < v)
    (θ : Fin d → ℝ) (hθ : θ ∈ sumZero d) (t : ℝ≥0) (G : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  if hG : G.det ≠ 0 then Real.exp (θ ⬝ᵥ (qrLog G hG - (t : ℝ) • qrDrift d hd v) -
    qrRate d hd v hv (tiltPoint d hd v θ hθ) * t) else 0

/-- The normalized exponential tilt is a measurable function of the frame matrix. -/
theorem measurable_tiltTest {v : ℝ} (hv : 0 < v) (t : ℝ≥0) :
    Measurable (tiltTest hd hv θ hθ t) := by
  let S : Set (Matrix (Fin d) (Fin d) ℝ) := {G | G.det ≠ 0}
  have hS : MeasurableSet S := (continuous_id.matrix_det.measurable
    (measurableSet_singleton (0 : ℝ))).compl
  have hm := measurable_qrLog (measurable_subtype_coe (p := fun G : Matrix (Fin d) (Fin d) ℝ => G ∈ S)) (fun G => G.property)
  have hf : Measurable fun G : S => Real.exp
      (θ ⬝ᵥ (qrLog G.val G.property - (t : ℝ) • qrDrift d hd v) -
        qrRate d hd v hv (tiltPoint d hd v θ hθ) * t) := by
    apply Real.measurable_exp.comp
    apply Measurable.sub_const
    exact Finset.measurable_fun_sum _ fun i _ => ((hm.eval (a := i)).sub_const _).const_mul _
  unfold tiltTest
  exact hf.dite (g := fun _ => 0) measurable_const hS

/-- Cocycle rule: the tilt of a product is the tilt of the first factor times the tilt of the second in the rotated frame. -/
theorem tiltTest_mul {v : ℝ} (hv : 0 < v) (a b : ℝ≥0)
    (B G : Matrix (Fin d) (Fin d) ℝ) (hG : G.det ≠ 0) :
    tiltTest hd hv θ hθ (a + b) (B * G) =
      tiltTest hd hv θ hθ a G * tiltTest hd hv θ hθ b (B * qrFrame G hG) := by
  have hO := (Matrix.UnitaryGroup.det_isUnit
    ⟨qrFrame G hG, qrFrame_mem_orthogonalGroup G hG⟩).ne_zero
  by_cases hB : B.det = 0
  · simp [tiltTest, Matrix.det_mul, hB]
  have hBG : (B * G).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hB hG
  have hBO : (B * qrFrame G hG).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hB hO
  rw [tiltTest, dite_eq_left hBG, tiltTest, dite_eq_left hG, tiltTest, dite_eq_left hBO,
    ← Real.exp_add, qrLog_mul B G hB hG, NNReal.coe_add, add_smul]
  congr 1
  simp only [dotProduct, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

private noncomputable def tiltBandTest {v : ℝ} (hv : 0 < v) (hd : 2 ≤ d) (θ : Fin d → ℝ)
    (hθ : θ ∈ sumZero d) (a : ℝ≥0) (c : ℝ) (F : Matrix (Fin d) (Fin d) ℝ)
    (p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  let G := (Real.exp (c * a) • p.1) * F
  tiltTest hd hv θ hθ (a + 1) ((Real.exp c • p.2) * G) - tiltTest hd hv θ hθ a G

private theorem measurable_tiltBandTest {v : ℝ} (hv : 0 < v) (a : ℝ≥0) (c : ℝ)
    (F : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (tiltBandTest hv hd θ hθ a c F) := by
  let G (p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) :=
    (Real.exp (c * a) • p.1) * F
  have h₁ (i j : Fin d) : Measurable fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ =>
      p.1 i j := measurable_fst.eval.eval
  have h₂ (i j : Fin d) : Measurable fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ =>
      p.2 i j := measurable_snd.eval.eval
  have hG : Measurable G := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    simp only [G, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.measurable_fun_sum _ fun k _ => ((h₁ i k).const_mul _).mul_const _
  refine ((measurable_tiltTest hv _).comp (Measurable.of_eval fun i => Measurable.of_eval fun j => ?_)).sub
    ((measurable_tiltTest hv _).comp hG)
  change Measurable fun p => ((Real.exp c • p.2) * G p) i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.measurable_fun_sum _ fun k _ => ((h₂ i k).const_mul _).mul (hG.eval.eval)

private theorem ae_tiltWeight_sub_eq_bandTest (hE' : IsSmoothContVersion hX β E')
    (hk : SatisfiesK1 k₀) (hk0 : k₀ 0 = 1) (x : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    let w := fun t ω => tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ Ξ hΞm hΞ t ω x
      (detOneFlow_mul_frame_det_ne_zero hE' hΞ t ω x)
    let B := sepChaos (Separable.isSepNoise_restart hX j hk.1) β 1 (Real.exp (j : ℝ) • x)
    (fun ω => w (j + 1 : ℕ) ω - w j ω) =ᵐ[P] fun ω =>
      tiltBandTest hv0 hd θ hθ j (β ^ 2 * tensorH σS2 σΩ2 / 2) (Ξ x) (E' j ω x, B ω) := by
  intro w B
  let a : ℝ≥0 := j
  let c := β ^ 2 * tensorH σS2 σΩ2 / 2
  have htw (t : ℝ≥0) (ω : Ω) :
      tiltTest hd hv0 θ hθ t (detOneFlow σS2 σΩ2 β E' t ω x * Ξ x) = w t ω :=
    dite_eq_left (detOneFlow_mul_frame_det_ne_zero hE' hΞ t ω x)
  filter_upwards [hE'.1.2.2.2 (a + 1) x, hE'.1.2.2.2 a x,
    Separable.sepChaos_restart_ae hX hk hk0 β a 1 x] with ω ht hs hr
  have he : E' (a + 1) ω x = B ω * E' a ω x := ht.trans (hr.trans (congrArg (B ω * ·) hs.symm))
  rw [show ((j + 1 : ℕ) : ℝ≥0) = a + 1 by simp [a]]
  have hu (t : ℝ≥0) : β ^ 2 * tensorH σS2 σΩ2 * t / 2 = c * t := by dsimp [c]; ring
  have hc : β ^ 2 * tensorH σS2 σΩ2 * ((a + 1 : ℝ≥0) : ℝ) / 2 = c * a + c := by
    rw [hu, NNReal.coe_add, NNReal.coe_one, mul_add, mul_one]
  have hrest : detOneFlow σS2 σΩ2 β E' (a + 1) ω x * Ξ x =
      (Real.exp c • B ω) * (detOneFlow σS2 σΩ2 β E' a ω x * Ξ x) := by
    simp only [detOneFlow, hc, hu, he, Real.exp_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_assoc]
  have hbase : (Real.exp (c * a) • E' a ω x) * Ξ x =
      detOneFlow σS2 σΩ2 β E' a ω x * Ξ x := by rw [detOneFlow, hu]
  change w (a + 1) ω - w a ω = tiltBandTest hv0 hd θ hθ a c (Ξ x) (E' a ω x, B ω)
  rw [← htw, ← htw, hrest]
  simp only [tiltBandTest, hbase]

/-- A tilt increment is measurable for the augmented past and its own band. -/
theorem measurable_tiltWeight_sub_of_band (hE' : IsSmoothContVersion hX β E')
    (hk : SatisfiesK1 k₀) (hk0 : k₀ 0 = 1) (x : EuclideanSpace ℝ (Fin d)) (j : ℕ)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) :
    letI : MeasurableSpace Ω := mΩ
    ∀ (_ : (augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u)) j :
      MeasurableSpace Ω) ≤ m)
    (_ : Measurable[m] (sepChaos (Separable.isSepNoise_restart hX j hk.1) β 1
      (Real.exp (j : ℝ) • x) : Ω → Matrix (Fin d) (Fin d) ℝ)),
    let w := fun t ω => tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ Ξ hΞm hΞ t ω x
      (detOneFlow_mul_frame_det_ne_zero hE' hΞ t ω x)
    Measurable[m] (fun ω => w (j + 1 : ℕ) ω - w j ω) := by
  let _ : MeasurableSpace Ω := mΩ
  intro hpast hband w
  let : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let B : Ω → Matrix (Fin d) (Fin d) ℝ :=
    sepChaos (Separable.isSepNoise_restart hX j hk.1) β 1 (Real.exp (j : ℝ) • x)
  let g := tiltBandTest hv0 hd θ hθ j (β ^ 2 * tensorH σS2 σΩ2 / 2) (Ξ x)
  have hA : Measurable[m] (fun ω => E' j ω x) :=
    (Separable.stronglyMeasurable_sepChaos_filtration hX hk0 β hE'.1.2.2 j x).measurable.mono
      hpast le_rfl
  have hG : Measurable[m] (fun ω => g (E' j ω x, B ω)) :=
    (measurable_tiltBandTest hv0 j _ _).comp (hA.prodMk hband)
  have hw (t : ℝ≥0) : Measurable[mΩ] (w t) := by
    have H := measurable_tiltWeight hE' (hd := hd) (hθ := hθ) (hv0 := hv0) (hΞm := hΞm) (hΞ := hΞ) t
    have hp : Measurable[mΩ] (fun ω : Ω => (ω, x)) := measurable_id.prodMk measurable_const
    have H' := H.comp hp
    simpa only [w, Function.comp_def] using H'
  have he : (fun ω => w (j + 1 : ℕ) ω - w j ω) =ᵐ[P] fun ω => g (E' j ω x, B ω) :=
    ae_tiltWeight_sub_eq_bandTest hE' hk hk0 x j
  have hnull : MeasurableSpace.generateFrom {a | MeasurableSet[mΩ] a ∧ P a = 0} ≤ m :=
    le_sup_right.trans hpast
  exact (measurable_sup_nullSets_of_ae_eq hm ((hw (j + 1 : ℕ)).sub (hw j)) hG he).mono
    (sup_le le_rfl hnull) le_rfl

/-- Revealing independent bands elsewhere does not change the conditional mean of a tilt
increment. The Brownian-law input here is its fixed-frame marginal. -/
theorem condExp_tiltWeight_sub_eq_zero (hE' : IsSmoothContVersion hX β E')
    (hk : SatisfiesK1 k₀) (hk0 : k₀ 0 = 1)
    (x : EuclideanSpace ℝ (Fin d)) (j : ℕ)
    (hL : ∀ (y : EuclideanSpace ℝ (Fin d)) (O : Matrix (Fin d) (Fin d) ℝ) (hO : O ∈ Matrix.orthogonalGroup (Fin d) ℝ),
      let v := energyExponent d σS2 β
      IsDriftedBrownian
        (fun t ω => qrLog (detOneFlow σS2 σΩ2 β E' t ω y * O)
          (detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hO) t ω y))
        (qrDrift d hd v) (Matrix.of fun i j => spectraK d hd v * projSumZero d (Pi.single j 1) i) P)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) :
    letI : MeasurableSpace Ω := mΩ
    ∀ (_ : (augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u)) j :
      MeasurableSpace Ω) ≤ m)
    (_ : Indep (MeasurableSpace.comap
      (sepChaos (Separable.isSepNoise_restart hX j hk.1) β 1 (Real.exp (j : ℝ) • x))
        inferInstance) m P),
    let w := fun t ω => tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ Ξ hΞm hΞ t ω x
      (detOneFlow_mul_frame_det_ne_zero hE' hΞ t ω x)
    P[(fun ω => w (j + 1 : ℕ) ω - w j ω) | m] =ᵐ[P] 0 := by
  let _ : MeasurableSpace Ω := mΩ
  intro hpast hband w
  let : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let a : ℝ≥0 := j
  let c := β ^ 2 * tensorH σS2 σΩ2 / 2
  let B := sepChaos (Separable.isSepNoise_restart hX a hk.1) β 1 (Real.exp (a : ℝ) • x)
  let T := tiltTest hd hv0 θ hθ
  let A (ω : Ω) := E' a ω x
  let g := tiltBandTest hv0 hd θ hθ a c (Ξ x)
  have hT (t : ℝ≥0) : Measurable (T t) := measurable_tiltTest hv0 t
  have hg : Measurable g := measurable_tiltBandTest hv0 a c _
  have hA : Measurable[m] A :=
    (Separable.stronglyMeasurable_sepChaos_filtration hX hk0 β hE'.1.2.2 a x).measurable.mono
      hpast le_rfl
  have hwi (t : ℝ≥0) : Integrable (w t) P := by
    simpa only [w, tiltWeight, Real.rpow_one] using (integral_rpow_tilt_exponential hv0
      (hθ := hθ) (hL x (Ξ x) (hΞ x)) t 1).1
  have he : (fun ω => w (j + 1 : ℕ) ω - w j ω) =ᵐ[P] fun ω => g (A ω, B ω) :=
    ae_tiltWeight_sub_eq_bandTest hE' hk hk0 x j
  refine ((condExp_congr_ae (m := m) he).trans
    (condExp_comp_indep_eq hm hA B.measurable hband hg
      (((hwi _).sub (hwi _)).congr he))).trans ?_
  have hLaw : IdentDistrib B (fun ω => E' 1 ω (0 : EuclideanSpace ℝ (Fin d))) P P := by
    have H := (Separable.identDistrib_sepChaos_restart_center hX hk β a x).comp
      (measurable_pi_apply (1, (0 : EuclideanSpace ℝ (Fin d))))
    have H' : IdentDistrib B (sepChaos hX β 1 0) P P := by
      simpa only [Function.comp_def, smul_zero, add_zero, B] using H
    exact ⟨H'.aemeasurable_fst, H'.aemeasurable_snd.congr (hE'.1.2.2.2 1 0).symm,
      H'.map_eq.trans (Measure.map_congr (hE'.1.2.2.2 1 0).symm)⟩
  refine Filter.Eventually.of_forall fun ω => ?_
  let G := detOneFlow σS2 σΩ2 β E' a ω x * Ξ x
  have hG : G.det ≠ 0 := detOneFlow_mul_frame_det_ne_zero hE' hΞ a ω x
  let O := qrFrame G hG
  have hO : O ∈ Matrix.orthogonalGroup (Fin d) ℝ := qrFrame_mem_orthogonalGroup G hG
  have htestM : Measurable fun M : Matrix (Fin d) (Fin d) ℝ => T 1 ((Real.exp c • M) * O) := by
    apply (hT 1).comp
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    have hM : Measurable (id : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) := measurable_id
    exact Finset.measurable_fun_sum _ fun k _ =>
      ((hM.eval (a := i) |>.eval (a := k)).const_mul _).mul_const _
  have hprim (u : Ω) :
      T 1 ((Real.exp c • E' 1 u 0) * O) =
      Real.exp (θ ⬝ᵥ (qrLog (detOneFlow σS2 σΩ2 β E' 1 u 0 * O)
        (detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hO) 1 u 0) -
        ((1 : ℝ≥0) : ℝ) • qrDrift d hd (energyExponent d σS2 β)) -
          qrRate d hd (energyExponent d σS2 β) hv0
            (tiltPoint d hd (energyExponent d σS2 β) θ hθ) * (1 : ℝ≥0)) := by
    have hc : Real.exp c • E' 1 u (0 : EuclideanSpace ℝ (Fin d)) =
        detOneFlow σS2 σΩ2 β E' 1 u 0 := by simp [detOneFlow, c]
    rw [hc]
    exact dite_eq_left (detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hO) 1 u 0)
  have hJ := integral_rpow_tilt_exponential hv0 (hθ := hθ) (hL 0 O hO) 1 1
  have hI : Integrable (fun u => T 1 ((Real.exp c • E' 1 u 0) * O)) P := by
    simp_rw [hprim]
    simpa only [Real.rpow_one] using hJ.1
  have hmean : (∫ u, T 1 ((Real.exp c • E' 1 u 0) * O) ∂P) = 1 := by
    simp_rw [hprim]
    simpa using hJ.2
  have hBand := hLaw.comp htestM
  have hG' : (Real.exp (c * a) • A ω) * Ξ x = G := by
    have hc : c * (a : ℝ) = β ^ 2 * tensorH σS2 σΩ2 * a / 2 := by
      dsimp only [c]
      ring
    simp only [A, G, detOneFlow, hc]
  simp only [Pi.zero_apply, g, tiltBandTest, hG']
  have hmul (u : Ω) : T (a + 1) ((Real.exp c • B u) * G) =
      T a G * T 1 ((Real.exp c • B u) * O) :=
    tiltTest_mul (hd := hd) (hθ := hθ) hv0 a 1 _ G hG
  change (∫ u, T (a + 1) ((Real.exp c • B u) * G) - T a G ∂P) = 0
  simp only [hmul]
  have hIB : Integrable (fun u => T 1 ((Real.exp c • B u) * O)) P := hBand.integrable_iff.mpr hI
  have heq : (∫ u, T 1 ((Real.exp c • B u) * O) ∂P) =
      (∫ u, T 1 ((Real.exp c • E' 1 u 0) * O) ∂P) := hBand.integral_eq
  rw [integral_sub (hIB.const_mul (T a G)) (integrable_const (T a G)), integral_const_mul,
    heq, hmean, integral_const, probReal_univ, one_smul, mul_one, sub_self]

end MatrixChaos.Spectra
