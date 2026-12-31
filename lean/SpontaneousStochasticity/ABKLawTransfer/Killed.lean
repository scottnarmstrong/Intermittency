module

public import SpontaneousStochasticity.ABKLawTransfer.LiveLaw
public import SpontaneousStochasticity.Viscous.Exist.Representative
public import MarkovProcess.Killed.Resolvent
import SpontaneousStochasticity.ABKHomogenization.Gauge
import SpontaneousStochasticity.Resolvent.Weak
import SpontaneousStochasticity.FractionalNecas.OpenCube
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.CruxStreamGeneralDomain
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.PartGreenLimit
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ScalarWeakSolutionRestriction
import MarkovProcess.Killed.ExitTimeIdentification

/-!
# Killed occupation on the ABK compactification

A continuous representative of the anchored Dirichlet solution also
represents the ABK weak solution, because their coefficients differ by a
constant skew matrix. The ABK killed comparison then gives the discounted
occupation, and monotone convergence gives the zero-discount value.
-/

public section

namespace SpontaneousStochasticity.ABKLawTransfer

open Algsuperdiff.Section3 Algsuperdiff.Section3.Cutoff Algsuperdiff.Section5.Field
open DivergenceFormProcess.Form Homogenization MarkovProcess MarkovProcess.Semigroup
  MarkovProcess.SubMarkovKernelSemigroup MeasureTheory Set Filter
open SpontaneousStochasticity.Viscous
open scoped ENNReal NNReal Topology ZeroAtInfty

noncomputable section

variable {d : ℕ} [NeZero d] (M : ABKModel d) (omega : FullSample d M.gamma)

/-- The embedded cube on the one-point compactification. -/
abbrev abkCompactCube (z : Vec d) (r : ℝ) : Set (OnePoint (Vec d)) :=
  ((↑) : Vec d → OnePoint (Vec d)) '' openCube z r

omit [NeZero d] in
theorem isOpen_abkCompactCube (z : Vec d) (r : ℝ) : IsOpen (abkCompactCube z r) :=
  OnePoint.isOpen_image_coe.mpr (viscousCube_domain z r).isOpen

/-- The killed resolvent of the ABK process, evaluated from a Euclidean start. -/
abbrev abkCompactKilled (z : Vec d) (r lam : ℝ)
    (F : OnePoint (Vec d) → ℝ≥0∞) (x : Vec d) : ℝ≥0∞ :=
  let R := streamWholeSpaceResolvent M omega
  let hreg := (streamExhaustionTailInput M omega).toOnePointRegular
  letI := hreg.metricSpace
  letI := hreg.completeSpace
  IsConservative.killedResolvent R.onePointKernelSemigroup R.isConservative_onePointKernelSemigroup
    (abkCompactCube z r) (isOpen_abkCompactCube z r) lam F (x : OnePoint (Vec d))

variable (hg : 0 < M.gamma ∧ M.gamma ≤ (1 : ℝ) / 32)
  (hregular : omega.1.1 ∈ OmegaReg d M.gamma)

private theorem abk_scalarWeak {Q : Set (Vec d)} {F : Vec d → ℝ} {u : H1Function Q}
    (hu : IsScalarForcedWeakSolution (viscousAnalyticData hg ⟨omega.1.1, hregular⟩ ⟨M.nu, M.nu_pos⟩ M.shellPrefix.dimension).a Q F u) :
    IsScalarForcedWeakSolution (streamWholeSpaceAnalyticData M omega).a Q F u := by
  have heq : (viscousAnalyticData hg ⟨omega.1.1, hregular⟩ ⟨M.nu, M.nu_pos⟩ M.shellPrefix.dimension).a =
      fun x => (streamWholeSpaceAnalyticData M omega).a x + cutoff 0 omega.1 0 := by
    funext x
    rw [viscousAnalyticData_a, ABKHomogenization.anchoredStream_eq_abk_add_cutoff_at_origin,
      ← add_assoc]
    rfl
  rw [heq] at hu
  exact (Resolvent.killedWeak_add_skew_const (cutoff_skew 0 omega.1 0)).mp hu

/-- The ABK killed comparison at positive discount, with the representative
taken in the anchored gauge. -/
theorem abkCompactKilled_pos_eq_rep (z : Vec d) {r : ℝ} (hr : 0 < r)
    (lam : PositiveShift) {F : Vec d → ℝ} (hF : Measurable F) (hF0 : ∀ y, 0 ≤ F y)
    {D : ℝ} (hFD : ∀ y, |F y| ≤ D) (hFQ : F =ᵐ[volume] (openCube z r).indicator F)
    {x : Vec d} (hx : x ∈ openCube z r) :
    abkCompactKilled M omega z r lam
      (PositiveC0ContractiveResolvent.onePointLiveExtension (fun y => ENNReal.ofReal (F y))) x =
      ENNReal.ofReal (viscousCubeRep hg ⟨omega.1.1, hregular⟩ ⟨M.nu, M.nu_pos⟩ M.shellPrefix.dimension z hr lam lam.property.le F hF hFD x) := by
  let A := streamWholeSpaceAnalyticData M omega
  let Q := openCube z r
  let hQ := viscousCube_domain z r
  let v := viscousCubeRep hg ⟨omega.1.1, hregular⟩ ⟨M.nu, M.nu_pos⟩ M.shellPrefix.dimension z hr lam lam.property.le F hF hFD
  obtain ⟨hv₀, u, hu, hweak⟩ :=
    viscousCubeRep_spec hg ⟨omega.1.1, hregular⟩ ⟨M.nu, M.nu_pos⟩ M.shellPrefix.dimension z hr lam lam.property.le F hF hFD
  have hgraph : IsAlphaShiftedWeakSolution A.a Q lam (partDatumL2 hQ hF hFD)
      (ZeroTraceSobolev.ofH10Function u) := by
    refine isAlphaShiftedWeakSolution_of_isScalarForcedWeakSolution hQ u
      (abk_scalarWeak M omega hg hregular hweak) _ ?_
    filter_upwards [partDatumL2_ae hQ hF hFD] with y hy
    rwa [sub_add_cancel]
  have hsolution := (existsUnique_isAlphaShiftedWeakSolution A.a lam.property A.hnu
    (partEllipticity A hQ) (partDatumL2 hQ hF hFD)).unique hgraph
    (alphaShiftedSolution_isAlphaShiftedWeakSolution A.a lam.property A.hnu
      (partEllipticity A hQ) (partDatumL2 hQ hF hFD))
  have hrep : ⇑v =ᵐ[volumeMeasureOn Q] ZeroTraceSobolev.toL2
      (alphaShiftedSolution A.a lam.property A.hnu (partEllipticity A hQ)
        (partDatumL2 hQ hF hFD)) := by
    rw [← hsolution, ZeroTraceSobolev.toL2_ofH10Function]
    exact hu.symm.trans u.toH1Function.coeFn_toScalarL2.symm
  let P : WholeSpaceBarrierData A :=
    { V := Q
      hV := hQ
      lam := lam
      f := F
      hf := hF
      hf0 := hF0
      D := D
      hfD := hFD
      hfV := hFQ
      utilde := v
      hutildeCont := v.continuous
      hutildeOff := hv₀
      hutildeRep := hrep }
  exact P.killedResolvent_eq_partResolvent_stream_general (streamWholeSpaceResolvent M omega)
    (streamExhaustionTailInput M omega).toOnePointRegular
    (isConservative_streamKernelSemigroup M omega)
    (kernelResolventIdentifiesAnalyticMinimal_stream M omega) (fun _ _ => rfl) hx

/-- The finite Green occupation at discount zero, in the anchored gauge. -/
theorem abkCompactKilled_zero_eq_rep (z : Vec d) {r : ℝ} (hr : 0 < r)
    {F : Vec d → ℝ} (hF : Measurable F) (hF0 : ∀ y, 0 ≤ F y)
    {D : ℝ} (hFD : ∀ y, |F y| ≤ D) (hFQ : F =ᵐ[volume] (openCube z r).indicator F)
    {x : Vec d} (hx : x ∈ openCube z r) :
    abkCompactKilled M omega z r 0
      (PositiveC0ContractiveResolvent.onePointLiveExtension (fun y => ENNReal.ofReal (F y))) x =
      ENNReal.ofReal (viscousCubeRep hg ⟨omega.1.1, hregular⟩ ⟨M.nu, M.nu_pos⟩ M.shellPrefix.dimension z hr 0 le_rfl F hF hFD x) := by
  let R := streamWholeSpaceResolvent M omega
  let hreg := (streamExhaustionTailInput M omega).toOnePointRegular
  let := hreg.metricSpace
  let := hreg.completeSpace
  let A := viscousAnalyticData hg ⟨omega.1.1, hregular⟩ ⟨M.nu, M.nu_pos⟩ M.shellPrefix.dimension
  let hQ := viscousCube_domain z r
  let G := PositiveC0ContractiveResolvent.onePointLiveExtension (fun y => ENNReal.ofReal (F y))
  have hD := (abs_nonneg (F 0)).trans (hFD 0)
  have hG : Measurable G :=
    PositiveC0ContractiveResolvent.measurable_onePointLiveExtension (ENNReal.measurable_ofReal.comp hF)
  have hpos (n : ℕ) : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  have hident (n : ℕ) : abkCompactKilled M omega z r ((n : ℝ) + 1)⁻¹ G x =
      ENNReal.ofReal (A.partShiftResolvent hQ F hF hFD ((n : ℝ) + 1)⁻¹ x) := by
    rw [A.partShiftResolvent_of_pos hQ hF hFD (hpos n) x,
      ← congrFun (viscousCubeRep_eq_partC0Resolvent hg ⟨omega.1.1, hregular⟩ ⟨M.nu, M.nu_pos⟩ M.shellPrefix.dimension z hr
        ⟨_, hpos n⟩ F hF hFD) x]
    exact abkCompactKilled_pos_eq_rep M omega hg hregular z hr ⟨_, hpos n⟩ hF hF0 hFD hFQ hx
  have hmono : Monotone (fun n : ℕ => abkCompactKilled M omega z r ((n : ℝ) + 1)⁻¹ G x) := by
    intro m n hmn
    exact IsConservative.killedResolvent_antitone R.onePointKernelSemigroup
      R.isConservative_onePointKernelSemigroup (abkCompactCube z r) (isOpen_abkCompactCube z r)
      G x (inv_anti₀ (by positivity) (add_le_add (Nat.cast_le.mpr hmn) le_rfl))
  have htend := ENNReal.tendsto_ofReal
    (TendstoUniformlyOn.tendsto_at (A.tendstoUniformlyOn_partShiftResolvent hQ hF hD hFD) hx)
  have hlim := tendsto_nhds_unique (tendsto_atTop_iSup hmono)
    (htend.congr fun n => (hident n).symm)
  rw [show viscousCubeRep hg ⟨omega.1.1, hregular⟩ ⟨M.nu, M.nu_pos⟩ M.shellPrefix.dimension z hr 0 le_rfl F hF hFD x = _ from
    congrFun (viscousCubeRep_eq_partGreenPotential hg ⟨omega.1.1, hregular⟩ ⟨M.nu, M.nu_pos⟩ M.shellPrefix.dimension z hr F hF hD hFD) x]
  exact (IsConservative.killedResolvent_zero_eq_iSup R.onePointKernelSemigroup
    R.isConservative_onePointKernelSemigroup (abkCompactCube z r) (isOpen_abkCompactCube z r)
    hG (x : OnePoint (Vec d))).trans hlim

end

end SpontaneousStochasticity.ABKLawTransfer
