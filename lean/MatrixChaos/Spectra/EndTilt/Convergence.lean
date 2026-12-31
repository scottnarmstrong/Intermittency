module

public import MatrixChaos.Spectra.EndTilt.Weight
public import Mathlib.Topology.ContinuousMap.CompactlySupported
import MatrixChaos.Frozen.SatisfiesK2_apply_zero
import MatrixChaos.Spectra.EndTilt.Restart
import MatrixChaos.Spectra.Tilt.Convergence
import MatrixChaos.Spectra.Tilt.MeanMeasure
import MatrixChaos.Spectra.Tilt.VagueLimit
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Integral.Prod

/-! # The random measure of a varying tilt (`12-spectra.tex:173`)

If the increments of the test integrals of the weights `w_n` of a varying tilt are summable in
`L¹`, then `w_n(x) dx` converges vaguely to a random measure `σ`; its test integrals are close to
the Lebesgue integrals when the sums are small, and `σ` restarts at every integer time. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology Set
open scoped NNReal ENNReal CompactlySupported

namespace MatrixChaos.Spectra

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {R : Matrix (Fin d) (Fin d) ℝ}

variable (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
  {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ) (hβ : β ≠ 0)
  (hv : energyExponent d σS2 β < 2 * d) (hE' : IsSmoothContVersion hX β E')
  (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {θ : ℕ → Fin d → ℝ} (hθ : ∀ i, θ i ∈ sumZero d)

theorem continuous_rootWeight (hd : 2 ≤ d) (hE' : IsSmoothContVersion hX β E')
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (θ : ℕ → Fin d → ℝ) (n : ℕ) (ω : Ω) :
    Continuous (rootWeight hd hE' (fun _ => hR) θ n ω) := by
  have hL (i : ℕ) := continuous_bandLengths hE' hR i ω
  change Continuous fun y => rootWeight hd hE' (fun _ => hR) θ n ω y
  simp only [rootWeight, variableTilt]
  fun_prop

include hS hΩ hk₀ hβ hv hθ in
/-- The test integrals of the weights are integrable. -/
private theorem integrable_test_rootWeight (f : C_c(EuclideanSpace ℝ (Fin d), ℝ)) (n : ℕ) :
    Integrable (fun ω => ∫ x, f x * rootWeight hd hE' (fun _ => hR) θ n ω x) P := by
  let K := tsupport f
  have hK : IsCompact K := f.hasCompactSupport
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  have h := (memLp_rootWeight hd hS hΩ hk₀ hβ hv hE' measurable_const (fun _ => hR) hθ n
    one_pos (μ := volume.restrict K))
  rw [ENNReal.ofReal_one, memLp_one_iff_integrable] at h
  obtain ⟨C, hC⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  have hi := (h.bdd_mul (c := C) (f := fun p => f p.2)
    (f.continuous.measurable.comp measurable_snd).aestronglyMeasurable
    (.of_forall fun p => hC p.2)).integral_prod_left
  refine hi.congr (.of_forall fun ω => setIntegral_eq_integral_of_forall_compl_eq_zero
    fun x hx => ?_)
  rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]

include hS hΩ hk₀ hβ hv hθ in
/-- The mean of a test integral on an event of the past. -/
private theorem setLIntegral_test_rootWeight {f : C_c(EuclideanSpace ℝ (Fin d), ℝ)} (hf : 0 ≤ f)
    {m n : ℕ} (hmn : m ≤ n) {A : Set Ω} (hA : MeasurableSet[bandPast hX m] A) :
    ∫⁻ ω in A, ENNReal.ofReal (∫ x, f x * rootWeight hd hE' (fun _ => hR) θ n ω x) ∂P =
      ∫⁻ x, ENNReal.ofReal (f x) *
        ∫⁻ ω in A, ENNReal.ofReal (rootWeight hd hE' (fun _ => hR) θ m ω x) ∂P := by
  have hA' := (bandPast hX).le m _ hA
  have hw := measurable_rootWeight (hk₀.apply_zero hd) hd hE' measurable_const (fun _ => hR) θ n
  have h0 (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) :
      0 < rootWeight hd hE' (fun _ => hR) θ n ω x := variableTilt_pos hd _ _ _ n
  calc
    _ = ∫⁻ ω in A, ∫⁻ x, ENNReal.ofReal (f x) *
        ENNReal.ofReal (rootWeight hd hE' (fun _ => hR) θ n ω x) ∂volume ∂P := by
      refine lintegral_congr fun ω => ?_
      have hi : Integrable fun x => f x * rootWeight hd hE' (fun _ => hR) θ n ω x :=
        (f.continuous.mul (continuous_rootWeight hd hE' hR θ n ω)).integrable_of_hasCompactSupport
          f.hasCompactSupport.mul_right
      rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x =>
        mul_nonneg (hf x) (h0 ω x).le)]
      exact lintegral_congr fun x => ENNReal.ofReal_mul (hf x)
    _ = ∫⁻ x, ∫⁻ ω in A, ENNReal.ofReal (f x) *
        ENNReal.ofReal (rootWeight hd hE' (fun _ => hR) θ n ω x) ∂P :=
      lintegral_lintegral_swap ((f.continuous.measurable.comp measurable_snd).ennreal_ofReal.mul
        hw.ennreal_ofReal).aemeasurable
    _ = _ := by
      refine lintegral_congr fun x => ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      have hAm : Measurable[bandPast hX m] (A.indicator fun _ => (1 : ℝ≥0∞)) :=
        measurable_const.indicator hA
      have h := lintegral_rootWeight_mul_past hd hS hΩ hk₀ hβ hv hE' (fun _ => hR) hθ x hmn hAm
      rw [← lintegral_indicator hA', ← lintegral_indicator hA']
      refine (lintegral_congr fun ω => ?_).trans (h.trans (lintegral_congr fun ω => ?_)) <;>
        by_cases hω : ω ∈ A <;> simp [hω]

include hS hΩ hk₀ hβ hv hθ in
/-- **The random measure of a varying tilt** (`12-spectra.tex:173`). -/
theorem exists_rootMeasure
    (hinc : ∀ f : C_c(EuclideanSpace ℝ (Fin d), ℝ), ∑' j, eLpNorm (fun ω =>
      (∫ x, f x * rootWeight hd hE' (fun _ => hR) θ (j + 1) ω x) -
        ∫ x, f x * rootWeight hd hE' (fun _ => hR) θ j ω x) 1 P ≠ ∞) :
    ∃ σ : Ω → Measure (EuclideanSpace ℝ (Fin d)),
      (∀ ω, IsLocallyFiniteMeasure (σ ω)) ∧ Measurable σ ∧
      (∀ f : C_c(EuclideanSpace ℝ (Fin d), ℝ), eLpNorm (fun ω => (∫ x, f x ∂σ ω) - ∫ x, f x) 1 P ≤
        ∑' j, eLpNorm (fun ω => (∫ x, f x * rootWeight hd hE' (fun _ => hR) θ (j + 1) ω x) -
          ∫ x, f x * rootWeight hd hE' (fun _ => hR) θ j ω x) 1 P) ∧
      ∀ n, ∃ σn : Ω → Measure (EuclideanSpace ℝ (Fin d)), AEMeasurable σn P ∧
        (∀ᵐ ω ∂P, IsLocallyFiniteMeasure (σn ω)) ∧
        (∀ Q : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Q → ∀ A : Set Ω,
          MeasurableSet[bandPast hX n] A → ∫⁻ ω in A, σn ω Q ∂P = P A * volume Q) ∧
        ∀ᵐ ω ∂P, σ ω = (σn ω).withDensity fun x =>
          ENNReal.ofReal (rootWeight hd hE' (fun _ => hR) θ n ω x) := by
  have hk0 := hk₀.apply_zero hd
  let w (n : ℕ) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) := rootWeight hd hE' (fun _ => hR) θ n ω x
  let U (f : C_c(EuclideanSpace ℝ (Fin d), ℝ)) (n : ℕ) (ω : Ω) := ∫ x, f x * w n ω x
  have hw0 (n : ℕ) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) : 0 < w n ω x :=
    variableTilt_pos hd _ _ _ n
  have hwm (n : ℕ) : Measurable (Function.uncurry (w n)) :=
    measurable_rootWeight hk0 hd hE' measurable_const (fun _ => hR) θ n
  have hU (f : C_c(EuclideanSpace ℝ (Fin d), ℝ)) (n : ℕ) : Integrable (U f n) P :=
    integrable_test_rootWeight hd hS hΩ hk₀ hβ hv hE' hR hθ f n
  choose L hL1 hLae hLn using fun f => exists_tendsto_of_tilt_summable_increments le_rfl
    (fun j => memLp_one_iff_integrable.2 (hU f j)) (hinc f)
  obtain ⟨σ, hσm, hσf, hσt⟩ := exists_randomMeasure_of_test_tendsto (P := P) (ν := volume)
    (0 : EuclideanSpace ℝ (Fin d)) hwm (fun j ω x => (hw0 j ω x).le)
    (fun j => .of_forall fun ω => (continuous_rootWeight hd hE' hR θ j ω).locallyIntegrable)
    fun f => (hLae f).mono fun ω h => ⟨_, h⟩
  have hLσ (f : C_c(EuclideanSpace ℝ (Fin d), ℝ)) : L f =ᵐ[P] fun ω => ∫ x, f x ∂σ ω := by
    filter_upwards [hLae f, hσt] with ω h₁ h₂
    exact tendsto_nhds_unique h₁ (h₂ f)
  refine ⟨σ, hσf, hσm, fun f => ?_, fun n => ?_⟩
  · -- the distance to the Lebesgue integral
    let S := ∑' j, eLpNorm (U f (j + 1) - U f j) 1 P
    have hU0 (ω : Ω) : U f 0 ω = ∫ x, f x := by simp [U, w, rootWeight, variableTilt]
    have hstep (n : ℕ) : eLpNorm (U f n - U f 0) 1 P ≤
        ∑ j ∈ Finset.range n, eLpNorm (U f (j + 1) - U f j) 1 P := by
      rw [← Finset.sum_range_sub (U f) n]
      exact eLpNorm_sum_le le_rfl
    have hbd (n : ℕ) : eLpNorm (L f - U f 0) 1 P ≤ eLpNorm (U f n - L f) 1 P + S := by
      have h : L f - U f 0 = (L f - U f n) + (U f n - U f 0) := (sub_add_sub_cancel _ _ _).symm
      rw [h]
      refine (eLpNorm_add_le le_rfl).trans ?_
      rw [eLpNorm_sub_comm]
      exact add_le_add le_rfl ((hstep n).trans (ENNReal.sum_le_tsum _))
    have h := ge_of_tendsto' ((hLn f).add_const S) hbd
    rw [zero_add] at h
    refine le_trans (eLpNorm_congr_ae ?_).le h
    filter_upwards [hLσ f] with ω hω
    rw [Pi.sub_apply, hU0, hω]
  · refine exists_restart_of_mean_density ((bandPast hX).le n) hσm hσf
      (W := fun p => ENNReal.ofReal (w n p.1 p.2))
      (measurable_rootDensity hk0 hE' measurable_const (fun _ => hR) hd _ θ n)
      (fun p => (ENNReal.ofReal_pos.2 (hw0 n _ _)).ne') (fun p => ENNReal.ofReal_ne_top)
      (fun Q hQ A hA => ?_) fun r => ?_
    · have hA' := (bandPast hX).le n _ hA
      let g (x : EuclideanSpace ℝ (Fin d)) := ∫⁻ ω in A, ENNReal.ofReal (w n ω x) ∂P
      have hg : Measurable g := (hwm n).ennreal_ofReal.lintegral_prod_left'
      have hg1 (x : EuclideanSpace ℝ (Fin d)) : g x ≤ 1 :=
        (setLIntegral_le_lintegral _ _).trans_eq
          (lintegral_rootWeight hd hS hΩ hk₀ hβ hv hE' (fun _ => hR) hθ x n)
      have : IsLocallyFiniteMeasure (volume.withDensity g) :=
        Measure.isLocallyFiniteMeasure_of_le ((withDensity_mono (.of_forall hg1)).trans_eq withDensity_one)
      have h := bind_eq_of_tilt_test_means (P := P.restrict A) hσm.aemeasurable
        (ν := volume.withDensity g) fun f hf => ?_
      · have h' := congrArg (fun μ => μ Q) h
        simp only [Measure.bind_apply hQ hσm.aemeasurable, withDensity_apply _ hQ, g] at h'
        rw [h']
        exact lintegral_lintegral_swap (f := fun x ω => ENNReal.ofReal (w n ω x))
          ((hwm n).comp measurable_swap).ennreal_ofReal.aemeasurable
      · have hfm := f.continuous.measurable.ennreal_ofReal
        have ht := tendsto_setIntegral_of_L1' (L f) (.of_forall fun j => hU f j) (hLn f) A
        have hU0 (T : ℕ) (ω : Ω) : 0 ≤ U f T ω :=
          integral_nonneg fun x => mul_nonneg (hf x) (hw0 T ω x).le
        have hconst (T : ℕ) (hT : n ≤ T) : ENNReal.ofReal (∫ ω in A, U f T ω ∂P) =
            ∫⁻ x, ENNReal.ofReal (f x) * g x := by
          rw [ofReal_integral_eq_lintegral_ofReal (hU f T).integrableOn (.of_forall (hU0 T))]
          exact setLIntegral_test_rootWeight hd hS hΩ hk₀ hβ hv hE' hR hθ hf hT hA
        have hlim := tendsto_nhds_unique (ENNReal.tendsto_ofReal ht)
          (tendsto_const_nhds.congr' ((eventually_ge_atTop n).mono fun T hT => (hconst T hT).symm))
        have hσi (ω : Ω) : Integrable f (σ ω) := f.integrable
        have hL0 : 0 ≤ᵐ[P.restrict A] L f := ae_restrict_of_ae <| (hLσ f).mono fun ω h => by
          rw [h]
          exact integral_nonneg hf
        rw [ofReal_integral_eq_lintegral_ofReal
          (memLp_one_iff_integrable.1 (hL1 f)).integrableOn hL0] at hlim
        refine Eq.trans (lintegral_congr_ae (ae_restrict_of_ae ((hLσ f).mono fun ω h => ?_)))
          (hlim.trans ?_)
        · rw [h, ofReal_integral_eq_lintegral_ofReal (hσi ω) (.of_forall hf)]
        · refine ((lintegral_withDensity_eq_lintegral_mul _ hg hfm).trans
            (lintegral_congr fun x => mul_comm _ _)).symm
    · rw [lintegral_lintegral_swap (hwm n).ennreal_ofReal.aemeasurable]
      have h (x : EuclideanSpace ℝ (Fin d)) : ∫⁻ ω, ENNReal.ofReal (w n ω x) ∂P = 1 :=
        lintegral_rootWeight hd hS hΩ hk₀ hβ hv hE' (fun _ => hR) hθ x n
      simp only [h, setLIntegral_one]
      exact measure_ball_lt_top.ne

end MatrixChaos.Spectra
