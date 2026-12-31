module

public import AnomalousScaling.Root.Defs.Canonical
public import AnomalousScaling.Weighted.TransferB.Dilution
public import AnomalousScaling.TwoLevel.Defs.ShellBand
import AnomalousScaling.Frozen.rotCube_isDomain
import AnomalousScaling.Prelim.Perturb.SubcubeBudget
import AnomalousScaling.Prelim.Pullback.Response
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Root.Defs.Stability
import AnomalousScaling.Root.Defs.Measurability
import AnomalousScaling.Weighted.TransferB.BadPrelim
import AnomalousScaling.Weighted.TransferB.Measurability

/-!
# Far errors in the band between two windows

The far term `F_i(z)` of `sections/07-root.tex:381–383` keeps only
the subcubes that do not meet the child's near region.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling.Weighted AnomalousScaling.TwoLevel
open scoped ENNReal

namespace AnomalousScaling.Root

private noncomputable abbrev countA_bandField {d : ℕ} (ν : ℝ) (Q : Set (Vec d)) (i c₀ : ℤ)
    (ω : ℤ → ShellField d) : CoeffField d :=
  fun y ↦ coeffField ν c₀ ω y - volumeAverageMat Q (shellBand ω i c₀)

/-- The path error restricted to subcubes far from the child. -/
@[expose] noncomputable def countA_farError {d : ℕ} (ν σ : ℝ) (T : Finset ℤ) (V₁ : Window d)
    (z : Vec d) (i c₀ : ℤ) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  let y := pathCentre T i z
  let Q := rotCube (V₁.rot : Mat d) y i
  (∑' n : ℕ, transferWeight (1 / 32) n *
    ⨆ Q' ∈ triadicSubcubes (V₁.rot : Mat d) y i (i - n),
      ⨆ _ : Disjoint Q' (V₁.nbhd (rho2 d)),
        ENNReal.ofReal (coarseJ Q' (fun y ↦ coeffField ν c₀ ω y -
          volumeAverageMat Q (shellBand ω i c₀)) σ)) ^ (1 / 2 : ℝ)

/-- The far term is bounded by the full centered path error. -/
theorem countA_farError_le_pathError {d : ℕ} [NeZero d] {ν : ℝ} (hν : 0 < ν)
    {σbar : ℤ → ℝ} (T : Finset ℤ) (V₁ : Window d) (z : Vec d) (i c₀ : ℤ)
    (hσ : 0 < σbar i) (ω : ℤ → ShellField d) :
    countA_farError ν (σbar i) T V₁ z i c₀ ω ≤
      ENNReal.ofReal (pathError ν σbar T (V₁.rot : Mat d) ω z i c₀) := by
  let y := pathCentre T i z
  let Q := rotCube (V₁.rot : Mat d) y i
  let a := countA_bandField ν Q i c₀ ω
  have hQ := rotCube_isDomain V₁.rot.2 y i
  have hc := continuous_symm_subtractedField ν c₀ i hQ.1.measurableSet ω
  have hell : IsUniformlyElliptic Q a := isUniformlyElliptic_rotCube_of_continuousOn
    V₁.rot.2 hν hc.1.continuousOn (fun x _ ↦ hc.2 x)
  have he : (fun x ↦ coeffField ν c₀ ω x - coeffField ν i ω x) = shellBand ω i c₀ := by
    funext x
    rw [coeffField_eq_add_shellBand ν ω i c₀ x, add_sub_cancel_left]
  unfold pathError
  rw [he, ofReal_homogErrorS_eq_tsum V₁.rot.2 hell (by norm_num) hσ]
  unfold countA_farError
  refine ENNReal.rpow_le_rpow (ENNReal.tsum_le_tsum fun n ↦ ?_) (by norm_num)
  exact mul_le_mul_right (iSup₂_le fun U hU ↦ iSup_le fun _ ↦ le_iSup₂
    (f := fun Q' (_ : Q' ∈ triadicSubcubes (V₁.rot : Mat d) y i (i - n)) ↦
      ENNReal.ofReal (coarseJ Q' a (σbar i))) U hU) _

/-- Only the child-outside shells and the parent-local shells are needed
to compute the far term on a parent path in the band. -/
theorem measurable_countA_farError {d : ℕ} [NeZero d] (M : ABKModel d) (σ : ℝ)
    (T : Finset ℤ) {V₀ V₁ : Window d} (hR : V₀.rot = V₁.rot) (z : Vec d)
    (hz : matVecMul (V₀.rot : Mat d) z ∈ V₀.nbhd (rhoC d))
    {i c₀ : ℤ} (hi₁ : V₁.scale ≤ i) (hi₀ : i ≤ V₀.scale) (hc₀ : V₀.scale ≤ c₀) :
    Measurable[outsideSigma M V₁ ⊓ localSigma M V₀ c₀] (countA_farError M.nu σ T V₁ z i c₀) := by
  let m := outsideSigma M V₁ ⊓ localSigma M V₀ c₀
  let : MeasurableSpace (ℤ → ShellField d) := m
  let y := pathCentre T i z
  let Q := rotCube (V₁.rot : Mat d) y i
  let a := countA_bandField M.nu Q i c₀
  have hQ := rotCube_isDomain V₁.rot.2 y i
  have hQloc : closure Q ⊆ V₀.nbhd (rhoC d + 3) := by
    rw [show Q = rotCube (V₀.rot : Mat d) y i by simp only [Q, hR]]
    exact V₀.closure_rotCube_pathCentre_subset hi₀ hz
  have hc := continuous_symm_subtractedField M.nu c₀ i hQ.1.measurableSet
  have hH (j k : Fin d) : Measurable fun ω ↦ volumeAverageMat Q (shellBand ω i c₀) j k := by
    apply transferB_measurable_inf
    · exact measurable_volumeAverage_shellBand_outsideSigma M V₁ hi₁ (hi₀.trans hc₀)
        hQ.1.measurableSet hQ.2.1 j k
    · refine @measurable_volumeAverage_of_continuous _ _ (localSigma M V₀ c₀) Q
        hQ.1.measurableSet hQ.2.1.measure_lt_top.ne (fun ω x ↦ shellBand ω i c₀ x j k)
        (fun ω ↦ (contDiff_shellBand ω i c₀ j k).continuous) fun x hx ↦ ?_
      have he (ω : ℤ → ShellField d) : shellBand ω i c₀ x =
          coeffField M.nu c₀ ω x - coeffField M.nu i ω x := by
        rw [coeffField_eq_add_shellBand M.nu ω i c₀ x, add_sub_cancel_left]
      simp only [he, Matrix.sub_apply]
      exact (measurable_coeffField_sigmaLE M M.nu le_rfl (hQloc (subset_closure hx)) j k).sub
        (measurable_coeffField_sigmaLE M M.nu (hi₀.trans hc₀) (hQloc (subset_closure hx)) j k)
  unfold countA_farError
  refine (Measurable.tsum fun n ↦ measurable_const.mul ?_).pow_const _
  have hn : i - (n : ℤ) ≤ i := by omega
  refine Measurable.biSup _ (finite_triadicSubcubes _ _ hn).countable fun U hU ↦ ?_
  by_cases hdis : Disjoint U (V₁.nbhd (rho2 d))
  · simp only [iSup_pos hdis]
    obtain ⟨p, hp, rfl⟩ := hU
    let x := y + (3 : ℝ) ^ (i - (n : ℤ)) • fun j ↦ (p j : ℝ)
    have hdom := rotCube_isDomain V₁.rot.2 x (i - n)
    have hloc := closure_mono (perturb_subcube_subset (V₁.rot : Mat d) y hn hp)
    refine ENNReal.measurable_ofReal.comp (measurable_coarseJ_of (A := a) M.nu_pos
      (isOpenBoundedConvexDomain_rotCube V₁.rot.2 x _) hdom.2.2
      (fun ω j k ↦ (hc ω).1.matrix_elem j k)
      (fun ω v j k ↦ rootAdd_swap_of_symmPart ((hc ω).2 v) j k) ?_ σ)
    intro v hv j k
    exact (transferB_measurable_inf
      (measurable_coeffField_closure_outsideSigma M M.nu V₁ c₀ hdom.1 hdis hv j k)
      (measurable_coeffField_sigmaLE M M.nu le_rfl (hQloc (hloc hv)) j k)).sub (hH j k)
  · simp only [iSup_neg hdis]
    exact measurable_const

end AnomalousScaling.Root
