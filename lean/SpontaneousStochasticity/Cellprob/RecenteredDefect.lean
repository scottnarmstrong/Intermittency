module

public import SpontaneousStochasticity.Cellprob.CompactDefect
public import SpontaneousStochasticity.Cellprob.CutoffMoment
public import Algsuperdiff.Section3.Observable.Comparator
public import Algsuperdiff.Section4.Support.FluxCorrectedRepresentative
import SpontaneousStochasticity.Cellprob.RecenteredStream
import SpontaneousStochasticity.Cellprob.FactorMeasurable
import SpontaneousStochasticity.Viscous.Assembly.Stream
import SpontaneousStochasticity.CoarseObservables.Annealed

/-! # The recentered homogenization error of the anchored coefficient -/

public section

namespace SpontaneousStochasticity.Cellprob

open Homogenization Homogenization.Book.Ch02 Homogenization.Book.Ch04 MeasureTheory Filter
open Algsuperdiff.Section3 Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open Algsuperdiff.Section3.Observable
open CoarseObservables
open scoped ENNReal Matrix.Norms.Elementwise Topology

/-- The average defining the gauge is itself skew. -/
theorem cellGauge_skew {d : ℕ} {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (j : OmegaReg d gamma) (Q : Homogenization.TriadicCube d) :
    matTranspose (cellGauge hg j Q) = -cellGauge hg j Q := by
  ext i l
  let omega := Gauge.cutoffSampleOfOmegaReg hg.1 j
  let f (x : Vec d) := anchoredStream hg j x - cutoff Q.scale omega x
  have he (x : Vec d) : f x l i = -f x i l := by
    have hk := congrFun (congrFun (Viscous.anchoredStream_skew hg j x) i) l
    have hc := congrFun (congrFun (cutoff_skew Q.scale omega x) i) l
    change anchoredStream hg j x l i = -anchoredStream hg j x i l at hk
    change cutoff Q.scale omega x l i = -cutoff Q.scale omega x i l at hc
    change anchoredStream hg j x l i - cutoff Q.scale omega x l i =
      -(anchoredStream hg j x i l - cutoff Q.scale omega x i l)
    rw [hk, hc]
    ring
  change Book.Ch02.average (cubeDomain Q) (fun x => f x l i) =
    -Book.Ch02.average (cubeDomain Q) (fun x => f x i l)
  simp_rw [he]
  rw [Book.Ch02.average, Book.Ch02.average, integral_neg, mul_neg]

/-- The anchored skew stream on the closed cell, with its prescribed mean
gauge removed. -/
noncomputable def cellRecenteredSkew {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (Q : Homogenization.TriadicCube d) : CellCompactSkew Q := by
  refine ⟨Viscous.anchoredStreamRestrict hg (closure (openCubeSet Q)) j -
    ContinuousMap.const _ (cellGauge hg j Q), fun x => ?_⟩
  change Matrix.transpose (anchoredStream hg j x.1 - cellGauge hg j Q) =
    -(anchoredStream hg j x.1 - cellGauge hg j Q)
  rw [Matrix.transpose_sub, show Matrix.transpose (anchoredStream hg j x.1) = _
    from Viscous.anchoredStream_skew hg j x.1,
    show Matrix.transpose (cellGauge hg j Q) = _ from cellGauge_skew hg j Q]
  abel

/-- The finite cutoff skew stream on the closed cell, with the ABK mean gauge removed. -/
noncomputable def cellFiniteRecenteredSkew {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma) (A : ABKModel d) (j : OmegaReg d gamma)
    (Q : Homogenization.TriadicCube d) (L : ℤ) : CellCompactSkew Q := by
  let omega := Gauge.cutoffSampleOfOmegaReg hg j
  let c := fluxIncrementAverage A L Q.scale Q omega
  let f (x : Vec d) := cutoff L omega x - c
  have hc : Matrix.transpose c = -c := by
    ext i l
    exact fluxIncrementAverage_skew A L Q.scale Q omega i l
  have hf : Continuous f :=
    (continuous_matrix fun i l => continuous_cutoff_entry L omega i l).sub continuous_const
  refine ⟨⟨fun x => f x.1, hf.comp continuous_subtype_val⟩, fun x => ?_⟩
  change Matrix.transpose (cutoff L omega x.1 - c) = -(cutoff L omega x.1 - c)
  rw [Matrix.transpose_sub, show Matrix.transpose (cutoff L omega x.1) = _
    from cutoff_skew L omega x.1, hc]
  abel

/-- The finite cutoff skew streams converge in the compact sup norm. -/
theorem cellFiniteRecenteredSkew_tendsto {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (A : ABKModel d) (j : OmegaReg d gamma)
    (Q : Homogenization.TriadicCube d) [CompactSpace (closure (openCubeSet Q))] :
    Tendsto (cellFiniteRecenteredSkew hg.1 A j Q) atTop (𝓝 (cellRecenteredSkew hg j Q)) := by
  apply tendsto_subtype_rng.2
  rw [Metric.tendsto_nhds]
  intro eps heps
  have h := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_cellRecenteredCoeff hg A j Q) (eps / 2) (half_pos heps)
  filter_upwards [h] with L hL
  refine ((ContinuousMap.dist_le (half_pos heps).le).2 (fun x => ?_)).trans_lt (half_lt_self heps)
  have he := (hL x.1 x.2).le
  rw [dist_comm, dist_eq_norm, fluxCorrectedField_apply, coefficientCutoff_apply] at he
  rw [dist_eq_norm]
  refine Eq.trans_le (congrArg norm ?_) he
  change (cutoff L (Gauge.cutoffSampleOfOmegaReg hg.1 j) x.1 -
      fluxIncrementAverage A L Q.scale Q (Gauge.cutoffSampleOfOmegaReg hg.1 j)) -
      (anchoredStream hg j x.1 - cellGauge hg j Q) = _
  abel

/-- The compact finite-cutoff coefficient agrees on each descendant
with the coefficient family used in the ABK response. -/
theorem cellFiniteRecenteredCoeffFamily_ae_eq_descendant {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma) (A : ABKModel d) (j : OmegaReg d gamma) (m L : ℤ)
    [CompactSpace (closure (openCubeSet (originCube d m)))]
    [IsFiniteMeasure (volumeMeasureOn (openCubeSet (originCube d m)))]
    {R : Homogenization.TriadicCube d} (hR : openCubeSet R ⊆ openCubeSet (originCube d m)) :
    let Q := originCube d m
    let omega := Gauge.cutoffSampleOfOmegaReg hg j
    let u := cellFiniteRecenteredSkew hg A j Q L
    let nu : {v : ℝ // 0 < v} := ⟨A.nu, A.nu_pos⟩
    CoeffOn.AEEq ((cellCompactCoeffFamily Q nu u).coeffOn R)
      ((fluxCorrectedCoeffFamily A L m Q omega).coeffOn R) := by
  intro Q omega u nu
  let k (x : Vec d) := cutoff L omega x - fluxIncrementAverage A L m Q omega
  have he := cellCompactCoeffFamily_ae_eq_descendant Q nu u k (fun _ => rfl) hR
  change ((cellCompactCoeffFamily Q nu u).coeffOn R).toCoeffField =ᵐ[
      volumeMeasureOn (openCubeSet R)] _
  unfold fluxCorrectedCoeffFamily
  rw [triadicCoeffFamilyOfAELocallyUniformlyEllipticField_coeffOn_toCoeffField]
  filter_upwards [he] with x hx
  rw [hx, fluxCorrectedRegField_toFun, fluxCorrectedField_apply, coefficientCutoff_apply]
  change A.nu • (1 : Mat d) + (cutoff L omega x - fluxIncrementAverage A L m Q omega) = _
  abel

/-- The source's recentered full-stream error, with the same comparator as
the finite-cutoff errors. -/
noncomputable def cellRecenteredError {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (Q : Homogenization.TriadicCube d) (nu : {v : ℝ // 0 < v}) (a₀ : Mat d) : ℝ := by
  let : CompactSpace (closure (openCubeSet Q)) :=
    isCompact_iff_compactSpace.1 (cutoff_isCompact_closure_openCubeSet Q)
  let : IsFiniteMeasure (volumeMeasureOn (openCubeSet Q)) :=
    (isBoundedDomain_openCubeSet Q).isFiniteMeasure_restrict_volume
  exact Book.Ch02.HomogenizationErrorOnCube Q (1 / 4) .infinity (.finite 2)
    (cellCompactCoeffFamily Q nu (cellRecenteredSkew hg j Q)) a₀

/-- The recentered coefficient is exactly the anchored stream minus its gauge. -/
theorem cellRecenteredSkew_apply {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (Q : Homogenization.TriadicCube d) (x : closure (openCubeSet Q)) :
    (cellRecenteredSkew hg j Q).1 x = anchoredStream hg j x.1 - cellGauge hg j Q := by
  unfold cellRecenteredSkew
  rfl

/-- The continuous compact-field representation of the recentered error. -/
theorem cellRecenteredError_eq {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (Q : Homogenization.TriadicCube d) [CompactSpace (closure (openCubeSet Q))]
    [IsFiniteMeasure (volumeMeasureOn (openCubeSet Q))]
    (nu : {v : ℝ // 0 < v}) (a₀ : Mat d) :
    cellRecenteredError hg j Q nu a₀ =
      Book.Ch02.HomogenizationErrorOnCube Q (1 / 4) .infinity (.finite 2)
        (cellCompactCoeffFamily Q nu (cellRecenteredSkew hg j Q)) a₀ := by
  unfold cellRecenteredError
  rfl

/-- The full-stream recentered error is measurable at fixed positive viscosity. -/
theorem measurable_cellRecenteredError {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (Q : Homogenization.TriadicCube d)
    (nu : {v : ℝ // 0 < v}) (a₀ : Mat d) :
    Measurable (fun j : OmegaReg d gamma => cellRecenteredError hg j Q nu a₀) := by
  let : CompactSpace (closure (openCubeSet Q)) :=
    isCompact_iff_compactSpace.1 (cutoff_isCompact_closure_openCubeSet Q)
  let : IsFiniteMeasure (volumeMeasureOn (openCubeSet Q)) :=
    (isBoundedDomain_openCubeSet Q).isFiniteMeasure_restrict_volume
  have h : Measurable (fun j : OmegaReg d gamma => cellRecenteredSkew hg j Q) := by
    exact ((Viscous.measurable_anchoredStreamRestrict hg _
      (cutoff_isCompact_closure_openCubeSet Q)).sub
        ((ContinuousMap.continuous_const' (X := closure (openCubeSet Q))).measurable.comp
          (measurable_cellGauge hg Q))).subtype_mk
  exact (continuous_cellCompactDefect Q nu a₀).measurable.comp h

/-- The finite recentered errors converge to the literal full-stream error
at the same viscosity and scalar comparator. -/
theorem tendsto_cellRecenteredError {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (A : ABKModel d)
    (j : OmegaReg d gamma) (m : ℤ) :
    Tendsto (fun L : ℤ => fluxCorrectedError A L m (1 / 4)
      (Gauge.cutoffSampleOfOmegaReg hg.1 j)) atTop
      (𝓝 (cellRecenteredError hg j (originCube d m) ⟨A.nu, A.nu_pos⟩
        (isotropicComparatorMatrix (Annealed.sigmaBar A m)))) := by
  let Q := originCube d m
  let omega := Gauge.cutoffSampleOfOmegaReg hg.1 j
  let nu : {v : ℝ // 0 < v} := ⟨A.nu, A.nu_pos⟩
  let a₀ : Mat d := isotropicComparatorMatrix (Annealed.sigmaBar A m)
  let : CompactSpace (closure (openCubeSet Q)) :=
    isCompact_iff_compactSpace.1 (cutoff_isCompact_closure_openCubeSet Q)
  let : IsFiniteMeasure (volumeMeasureOn (openCubeSet Q)) :=
    (isBoundedDomain_openCubeSet Q).isFiniteMeasure_restrict_volume
  have h := (continuous_cellCompactDefect Q nu a₀).continuousAt.tendsto.comp
    (cellFiniteRecenteredSkew_tendsto hg A j Q)
  apply h.congr
  intro L
  let u := cellFiniteRecenteredSkew hg.1 A j Q L
  change HomogenizationErrorOnCube Q (1 / 4) .infinity (.finite 2)
    (cellCompactCoeffFamily Q nu u) a₀ = fluxCorrectedError A L m (1 / 4) omega
  rw [fluxCorrectedError_characterization]
  apply cellprob_defect_eq_of_descendant_aeeq
  intro R hR
  exact cellFiniteRecenteredCoeffFamily_ae_eq_descendant hg.1 A j m L hR

/-- The limiting recentered error inherits the finite-cutoff `8d` moment
uniformly at all positive viscosities. -/
theorem cellprob_recenteredError_moment (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ (gamma0 C : ℝ) (_hgamma0 : 0 < gamma0) (hgamma0Small : gamma0 ≤ 1 / 32), 0 < C ∧
      ∀ (gamma : ℝ) (hg : 0 < gamma) (hsmall : gamma ≤ gamma0)
        (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
        (nu : {v : ℝ // 0 < v}) (m : ℤ),
        let A := cutoffABKModel P hP nu
        (∫⁻ j : OmegaReg d gamma, ENNReal.ofReal
          (cellRecenteredError ⟨hg, hsmall.trans hgamma0Small⟩ j (originCube d m) nu
            (isotropicComparatorMatrix (Annealed.sigmaBar A m))) ^ (8 * (d : ℝ))
              ∂Measure.comap Subtype.val P.toMeasure) ≤
          ENNReal.ofReal (C * Real.sqrt gamma) ^ (8 * (d : ℝ)) := by
  obtain ⟨g₀, C, hg₀, hg₀', hC, hcut⟩ := cellprob_recenteredCutoff_error_moment d cstar hcstar
  refine ⟨g₀, C, hg₀, hg₀', hC, ?_⟩
  intro gamma hg hsmall P hP nu m A
  have hraw := hcut gamma hg hsmall P hP nu m
  refine (lintegral_mono fun j => ENNReal.rpow_le_rpow ?_ (by positivity)).trans hraw
  have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_cellRecenteredError ⟨hg, hsmall.trans hg₀'⟩ A j m)
  refine le_of_tendsto hlim ((eventually_ge_atTop m).mono ?_)
  intro L hL
  exact le_iSup (fun L : {L : ℤ // m ≤ L} => ENNReal.ofReal
    (fluxCorrectedError A L.1 m (1 / 4) (Gauge.cutoffSampleOfOmegaReg hg j))) ⟨L, hL⟩

end SpontaneousStochasticity.Cellprob
