module

public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Spectra.RootedBands.RootTail
import MatrixChaos.Spectra.BadCells.Cube
import MatrixChaos.Spectra.BadCells.Grid
import MatrixChaos.Spectra.BadCells.Restart
import MatrixChaos.Spectra.Moments.Cube
import MatrixChaos.Spectra.Tilt.CubeGeometry
import MatrixChaos.Spectra.Tilt.Weight
import MatrixChaos.Spectra.Variational.Direction
import MatrixChaos.Spectra.Version.SmoothCont

/-! # The expected bad mass of a grid (`12-spectra.tex:143`)

The per-cube bound is summed over the cells of a grid inside a bounded open cube. The cells overlap
in null sets only, so the sum of their volumes is at most the volume of the cube. -/

public section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal NNReal

namespace MatrixChaos.Spectra

universe uLaw

variable {d : ℕ}

/-- For one admissible tilt and a constant frame, tilt limits exist and have measurable masses. -/
private theorem tiltLimit_exists_aemeasurable [NeZero d] (hd : 2 ≤ d) {σS2 σΩ2 β : ℝ}
    (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2) (hβ : β ≠ 0) {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv0 : 0 < energyExponent d σS2 β) (hv : energyExponent d σS2 β < 2 * d) {θ : Fin d → ℝ}
    (hθ : θ ∈ sumZero d) (hI : qrRate d hd (energyExponent d σS2 β) hv0
      (tiltPoint d hd (energyExponent d σS2 β) θ hθ) < d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk : SatisfiesK2 k₀ 1 φ)
    {Ω : Type uLaw} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hX : IsSepNoise P X σS2 σΩ2 k₀) {Ξ : Matrix (Fin d) (Fin d) ℝ}
    (hΞ : Ξ ∈ orthogonalGroup (Fin d) ℝ) :
    (∃ σ, IsTiltLimit hX β hd hv0 θ (fun _ => Ξ) σ) ∧
      ∀ σ : Ω → Measure (EuclideanSpace ℝ (Fin d)), IsTiltLimit hX β hd hv0 θ (fun _ => Ξ) σ →
        ∀ A, MeasurableSet A → AEMeasurable (fun ω => σ ω A) P := by
  have hne : Nonempty (Fin d) := ⟨0⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set J := qrRate d hd (energyExponent d σS2 β) hv0
    (tiltPoint d hd (energyExponent d σS2 β) θ hθ) with hJ
  have hJ0 : 0 ≤ J := tiltRate_nonneg hv0 hd θ hθ
  have hx : 0 < (d - J) / (2 * d) := div_pos (sub_pos.2 hI) (by positivity)
  have hxd : (d - J) / (2 * d) * d = (d - J) / 2 := by field_simp
  have hs : (1 + (d - J) / (2 * d)) * J < d := by
    nlinarith [mul_le_mul_of_nonneg_left hI.le hx.le]
  have hs2 : 1 + (d - J) / (2 * d) ≤ 2 := by
    by_contra h
    push Not at h
    nlinarith
  obtain ⟨_, _, _, _, h⟩ := exists_restart_cube_moments.{uLaw} hd hS hΩ hβ k₀ hv0 hv
    (show 1 < 1 + (d - J) / (2 * d) by linarith) hs2 (isCompact_singleton (x := θ))
    (by rintro _ rfl; exact ⟨hθ, hs⟩)
  obtain ⟨E', hE'⟩ := exists_isSmoothContVersion hd hS.le hΩ
    (fun h => hS.ne' (congrArg Prod.fst h)) hk hX β
  obtain ⟨hex, h⟩ := h φ hk P X hX E' hE' θ rfl hθ (fun _ => Ξ) measurable_const fun _ => hΞ
  exact ⟨hex, fun σ hσ A hA => ((h σ hσ).1 A hA).1⟩

/-- The bad event of one cell is null measurable if the masses are measurable. -/
private theorem nullMeasurableSet_isBadCube {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ σ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : ∀ A, MeasurableSet A → AEMeasurable (fun ω => μ ω A) P)
    (hσ : ∀ A, MeasurableSet A → AEMeasurable (fun ω => σ ω A) P) (α I : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (k : Fin d → ℤ) :
    NullMeasurableSet {ω | IsBadCube (μ ω) (σ ω) α I δ hδ a r hr hr1 k} P := by
  have hQ := hμ _ (measurableSet_tiltCube (a + WithLp.toLp 2 fun i => r * k i) hr)
  have hT := hμ _ (measurableSet_badTriple (a + WithLp.toLp 2 fun i => r * k i) hr)
  have hS := hσ _ (measurableSet_badTriple (a + WithLp.toLp 2 fun i => r * k i) hr)
  exact ((nullMeasurableSet_le aemeasurable_const hQ).inter
    (nullMeasurableSet_le hQ aemeasurable_const)).compl.union
      (((nullMeasurableSet_le aemeasurable_const hT).inter
        (nullMeasurableSet_le hT aemeasurable_const)).compl.union
          (nullMeasurableSet_lt aemeasurable_const hS))

/-- Summation of a per-cell bound over the bad cells inside a set. -/
private theorem lintegral_tsum_bad_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {B : Ω → (Fin d → ℤ) → Prop}
    (hσ : ∀ A, MeasurableSet A → AEMeasurable (fun ω => σ ω A) P)
    (hB : ∀ k, NullMeasurableSet {ω | B ω k} P)
    (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) (U : Set (EuclideanSpace ℝ (Fin d)))
    {K : ℝ≥0∞} (h : ∀ k, ∫⁻ ω, {ω | B ω k}.indicator (fun ω => σ ω (gridCube a r hr k)) ω ∂P ≤
      K * volume (gridCube a r hr k)) :
    AEMeasurable (fun ω => ∑' k, {k | gridCube a r hr k ⊆ U ∧ B ω k}.indicator
        (fun k => σ ω (gridCube a r hr k)) k) P ∧
      ∫⁻ ω, ∑' k, {k | gridCube a r hr k ⊆ U ∧ B ω k}.indicator
        (fun k => σ ω (gridCube a r hr k)) k ∂P ≤ K * volume U := by
  classical
  have he (ω : Ω) (k : Fin d → ℤ) : {k | gridCube a r hr k ⊆ U ∧ B ω k}.indicator
      (fun k => σ ω (gridCube a r hr k)) k = if gridCube a r hr k ⊆ U then
        {ω | B ω k}.indicator (fun ω => σ ω (gridCube a r hr k)) ω else 0 := by
    by_cases h₁ : gridCube a r hr k ⊆ U <;> by_cases h₂ : B ω k <;> simp [h₁, h₂]
  have hm (k : Fin d → ℤ) : AEMeasurable (fun ω => if gridCube a r hr k ⊆ U then
      {ω | B ω k}.indicator (fun ω => σ ω (gridCube a r hr k)) ω else 0) P := by
    split_ifs
    · exact (hσ _ (measurableSet_tiltCube _ hr)).indicator₀ (hB k)
    · exact aemeasurable_const
  simp only [he]
  refine ⟨AEMeasurable.tsum hm, ?_⟩
  rw [lintegral_tsum hm]
  calc
    _ ≤ ∑' k, K * {k | gridCube a r hr k ⊆ U}.indicator
        (fun k => volume (gridCube a r hr k)) k := by
      refine ENNReal.tsum_le_tsum fun k => ?_
      by_cases hk : gridCube a r hr k ⊆ U
      · simpa only [hk, ite_true, indicator_of_mem, mem_ofPred_eq] using h k
      · simp [hk]
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_right (tsum_volume_gridCube_le a hr U) K

/-- **The expected bad mass of a grid** for a measure `μ` that is almost surely the sum of the
tilted measures for `θ_e` in the frames `Ξ i`, in a bounded open cube. -/
theorem exists_lintegral_badGrid_le [NeZero d] (hd : 2 ≤ d) {σS2 σΩ2 β : ℝ} (hS : 0 < σS2)
    (hΩ : 0 ≤ σΩ2) (hβ : β ≠ 0) (k₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hv0 : 0 < energyExponent d σS2 β) (hv : energyExponent d σS2 β < 2 * d)
    {ι : Type*} [Fintype ι] {Ξ : ι → Matrix (Fin d) (Fin d) ℝ}
    (hΞ : ∀ i, Ξ i ∈ orthogonalGroup (Fin d) ℝ) (i₀ : ι)
    {Θ : Set (Fin d → ℝ)} (hΘ : IsCompact Θ)
    (hΘD : ∀ θ ∈ Θ, ∃ hθ : θ ∈ sumZero d, qrRate d hd (energyExponent d σS2 β) hv0
      (tiltPoint d hd (energyExponent d σS2 β) θ hθ) < d)
    (hdom : ∀ θ ∈ Θ, ∀ hθ : θ ∈ sumZero d,
      let z := tiltPoint d hd (energyExponent d σS2 β) θ hθ
      topSum 1 (by omega) z - prefixSum 1 (by omega) z ≤ 1 ∧
      (∀ L ∈ sumZero d, ∀ L' ∈ sumZero d, ∀ κ : ℝ,
        (∀ (m : ℕ) (hm : m ≤ d), topSum m hm z - prefixSum m hm z ≤ 1 →
          |prefixSum m hm L - prefixSum m hm L'| ≤ κ) →
        |θ ⬝ᵥ (L - L')| ≤ (2 * ∑ i, |θ i|) * κ) ∧
      ∀ i ≠ i₀, topSum 1 (by omega) z ≤ z 0)
    (a₁ : EuclideanSpace ℝ (Fin d)) {r₁ : ℝ} (hr₁ : 0 < r₁) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK2 k₀ 1 φ →
      ∀ {Ω : Type uLaw} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (hX : IsSepNoise P X σS2 σΩ2 k₀) (θ : Fin d → ℝ) (_ : θ ∈ Θ) (hθ : θ ∈ sumZero d)
        (σ : Ω → Measure (EuclideanSpace ℝ (Fin d))),
        IsTiltLimit hX β hd hv0 θ (fun _ => Ξ i₀) σ →
      ∀ μ : Ω → Measure (EuclideanSpace ℝ (Fin d)),
        (∀ τ : ι → Ω → Measure (EuclideanSpace ℝ (Fin d)),
          (∀ i, IsTiltLimit hX β hd hv0 (thetaE d) (fun _ => Ξ i) (τ i)) →
          ∀ᵐ ω ∂P, μ ω = Measure.sum fun i => τ i ω) →
      ∀ (a : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (hrle : r ≤ 1),
        let z := tiltPoint d hd (energyExponent d σS2 β) θ hθ
        let H := fun ω => ∑' k : Fin d → ℤ, {k | gridCube a r hr k ⊆ openCube a₁ r₁ hr₁ ∧
          IsBadCube (μ ω) (σ ω) (qrLevel d (energyExponent d σS2 β) z)
            (qrRate d hd (energyExponent d σS2 β) hv0 z) δ hδ a r hr hrle k}.indicator
              (fun k => σ ω (gridCube a r hr k)) k
        AEMeasurable H P ∧ ∫⁻ ω, H ω ∂P ≤ ENNReal.ofReal (C * r ^ c) := by
  obtain ⟨C, c, hC, hc, h⟩ := exists_lintegral_badCube_le.{uLaw} hd hS hΩ hβ k₀ hv0 hv hΞ i₀ hΘ
    hΘD hdom hδ
  have hU : volume (openCube a₁ r₁ hr₁) ≤ ENNReal.ofReal (r₁ ^ d) := by
    rw [openCube, (PiLp.volume_preserving_ofLp _).measure_preimage
      Metric.isOpen_ball.measurableSet.nullMeasurableSet, Real.volume_pi_ball _ (by positivity),
      mul_div_cancel₀ r₁ two_ne_zero, Fintype.card_fin]
  refine ⟨C * r₁ ^ d, c, by positivity, hc, ?_⟩
  intro φ hk Ω _ P _ X hX θ hθΘ hθ σ hσ μ hμ a r hr hrle z
  have hθe : thetaE d ∈ sumZero d := by simpa using smul_thetaE_mem_sumZero (d := d) 1
  have hIe : qrRate d hd (energyExponent d σS2 β) hv0
      (tiltPoint d hd (energyExponent d σS2 β) (thetaE d) hθe) < d := by
    have h1 (x : Fin d → ℝ) (hx : x ∈ sumZero d) (h : x = (1 : ℝ) • thetaE d) :
        qrRate d hd (energyExponent d σS2 β) hv0
          (tiltPoint d hd (energyExponent d σS2 β) x hx) = energyExponent d σS2 β / 2 * 1 ^ 2 := by
      subst h
      exact tiltPoint_thetaE_rate hd hv0 1
    rw [h1 _ hθe (one_smul _ _).symm]
    linarith
  have hσm := (tiltLimit_exists_aemeasurable hd hS hΩ hβ hv0 hv hθ (hΘD θ hθΘ).choose_spec hk hX
    (hΞ i₀)).2 σ hσ
  have he (i : ι) := tiltLimit_exists_aemeasurable hd hS hΩ hβ hv0 hv hθe hIe hk hX (hΞ i)
  choose τ hτ using fun i => (he i).1
  have hμm (A : Set (EuclideanSpace ℝ (Fin d))) (hA : MeasurableSet A) :
      AEMeasurable (fun ω => μ ω A) P := by
    refine (Finset.aemeasurable_fun_sum Finset.univ fun i _ =>
      (he i).2 (τ i) (hτ i) A hA).congr ?_
    filter_upwards [hμ τ hτ] with ω hω
    rw [hω, Measure.sum_apply _ hA, tsum_fintype]
  have h2 := lintegral_tsum_bad_le (P := P) hσm
    (fun k => nullMeasurableSet_isBadCube hμm hσm _ _ hδ a hr hrle k) a hr
    (openCube a₁ r₁ hr₁) (h φ hk P X hX θ hθΘ hθ σ hσ μ hμ a r hr hrle)
  refine ⟨h2.1, h2.2.trans ((mul_le_mul_right hU _).trans_eq ?_)⟩
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end MatrixChaos.Spectra
