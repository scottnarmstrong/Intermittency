module

public import SpontaneousStochasticity.Holderlocal.Prefactors
public import SpontaneousStochasticity.Holderlocal.TileEstimate
public import Homogenization.Deterministic.MultiscaleQuantities
import SpontaneousStochasticity.CoarseObservables.MatrixContinuity
import SpontaneousStochasticity.CoarseObservables.LocalCutoffProperties
import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Finite.OneCubeBounds
import Homogenization.CoarseGraining.CoarseBounds.AeBridge
import Algsuperdiff.Section3.Provider.CoarseEllipticity.DoubledAdjointEllipticity

/-! # The signed local coefficient and its coarse ellipticity -/

public section

namespace SpontaneousStochasticity.Holderlocal

open Homogenization MeasureTheory CoarseObservables
open Algsuperdiff.Section3.Provider.CoarseEllipticity
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ}

private theorem holderlocal_symmPart_smul_add (ν : ℝ) (k : Mat d)
    (hk : matTranspose k = -k) :
    symmPart (ν • (1 : Mat d) + k) = ν • (1 : Mat d) := by
  rw [symmPart_eq_smul_add_transpose]
  have ht : matTranspose (ν • (1 : Mat d) + k) = ν • (1 : Mat d) - k := by
    change Matrix.transpose (ν • (1 : Mat d) + k) = _
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
      show Matrix.transpose k = -k from hk, sub_eq_add_neg]
  rw [ht]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  ring

/-- The signed local cutoff is pointwise bounded and elliptic, with a
constant scalar symmetric part on the entire space. -/
theorem holderlocalSignedCoeff_elliptic (m : ℤ) (z : Vec d) (ν : {v : ℝ // 0 < v})
    (sign : Bool) (ω : ShellSequence d) :
    (∀ x, symmPart (holderlocalSignedCoeff m (m + 2) z ν sign ω x) = ν.1 • (1 : Mat d)) ∧
    ∃ Lam : ℝ,
      IsEllipticFieldOn ν.1 Lam (cubeSet (originCube d (m + 2)))
        (fun x => holderlocalSignedCoeff m (m + 2) z ν sign ω (x + z)) := by
  classical
  let U := openCube z ((3 : ℝ) ^ (m + 2))
  have hcomp := CutoffRegularity.localDepth_isCompact_closure (m + 2) z
  let : CompactSpace (closure U) := isCompact_iff_compactSpace.1 hcomp
  let κ := if sign then localCutoff U m ω else -localCutoff U m ω
  let k (x : Vec d) : Mat d := if hx : x ∈ closure U then κ ⟨x, hx⟩ else 0
  have he (x : Vec d) : holderlocalSignedCoeff m (m + 2) z ν sign ω x = ν.1 • (1 : Mat d) + k x := by
    dsimp only [holderlocalSignedCoeff, k, κ]
    split_ifs <;> rfl
  have hc : ContinuousOn k (closure U) := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply κ.continuous.congr
    intro x
    change κ x = k x
    dsimp only [k]
    rw [dite_eq_left x.2]
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hc
  let K := max B 0
  have hsize (x : Vec d) : ‖k x‖ ≤ K := by
    by_cases hx : x ∈ closure U
    · exact (hB x hx).trans (le_max_left _ _)
    · rw [show k x = 0 from dite_eq_right hx, norm_zero]
      exact le_max_right _ _
  have hskew (x : Vec d) : matTranspose (k x) = -k x := by
    dsimp only [k, κ]
    split_ifs with h
    · exact localCutoff_skew U m ω ⟨x, h⟩
    · have h' := localCutoff_skew U m ω ⟨x, h⟩
      change Matrix.transpose (-(localCutoff U m ω) ⟨x, h⟩) = _
      rw [Matrix.transpose_neg, show Matrix.transpose ((localCutoff U m ω) ⟨x, h⟩) = _ from h',
        ContinuousMap.neg_apply]
    · simp [matTranspose]
  have hm : Measurable k := by
    have hh := hc.measurable_piecewise (g := fun _ => 0) continuous_const.continuousOn
      isClosed_closure.measurableSet
    have hh' : (closure U).piecewise k (fun _ => 0) = k := by
      funext x
      by_cases hx : x ∈ closure U
      · rw [Set.piecewise_eq_of_mem _ _ _ hx]
      · rw [Set.piecewise_eq_of_notMem _ _ _ hx]
        dsimp only [k]
        rw [dite_eq_right hx]
    rwa [hh'] at hh
  refine ⟨fun x => (congrArg symmPart (he x)).trans (holderlocal_symmPart_smul_add ν (k x) (hskew x)),
    ((d : ℝ) * (d : ℝ) * (ν.1 + K) ^ 2 + ν.1 ^ 2) / ν.1, ?_, ?_⟩
  · have hh : Measurable (fun x => holderlocalSignedCoeff m (m + 2) z ν sign ω (x + z)) := by
      simp_rw [he]
      exact measurable_const.add (hm.comp (measurable_id.add measurable_const))
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro j
    exact (measurable_pi_iff.mp (measurable_pi_iff.mp hh i) j).ite
      (measurableSet_cubeSet _) measurable_const
  · intro x _
    change IsEllipticMatrix _ _ (holderlocalSignedCoeff m (m + 2) z ν sign ω (x + z))
    rw [he]
    exact cutoff_ellipticMatrix ν ν.2 K (k (x + z)) (hskew _) (hsize _)

private theorem holderlocal_legacy_lower_congr {Q : Homogenization.TriadicCube d}
    {a b : CoeffField d} (hab : a =ᵐ[volume.restrict (cubeSet Q)] b) :
    Homogenization.lambdaSq Q (1 / 4) (.finite 2) a =
      Homogenization.lambdaSq Q (1 / 4) (.finite 2) b := by
  have hmax (n : ℕ) :
      maxDescendantSigmaStarInvNormAtScale Q (Q.scale - (n : ℤ)) a =
        maxDescendantSigmaStarInvNormAtScale Q (Q.scale - (n : ℤ)) b := by
    unfold maxDescendantSigmaStarInvNormAtScale finsetSsup
    apply congrArg sSup
    apply Set.image_congr
    intro R hR
    have hsub := cubeSet_subset_of_mem_descendantsAtScale
      (sub_le_self Q.scale (Int.natCast_nonneg n)) hR
    have hRae := hab.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
    unfold coarseSigmaStarInvBlockNorm
    rw [coarseBlockMatrix_congr_of_ae_eq hRae]
  unfold Homogenization.lambdaSq Homogenization.lambdaSqFinite
  simp_rw [hmax]

/-- The lower index in the gradient estimate is controlled by the Euclidean index in the prefactor,
for the forward and adjoint coefficients. -/
theorem holderlocal_signed_legacy_lower_le [NeZero d] (m : ℤ) (z : Vec d)
    (ν : {v : ℝ // 0 < v}) (sign : Bool) (ω : ShellSequence d) :
    let Q := originCube d (m + 2)
    let a := fun x => holderlocalSignedCoeff m (m + 2) z ν sign ω (x + z)
    (Homogenization.lambdaSq Q (1 / 4) (.finite 2) a)⁻¹ ≤
      (d : ℝ) * (Book.Ch02.lambdaSq Q (1 / 4) (.finite 2) (holderlocalCoeffFamily ν m z ω))⁻¹ := by
  intro Q a
  let U := openCube z ((3 : ℝ) ^ (m + 2))
  let : CompactSpace (closure U) := isCompact_iff_compactSpace.1
    (CutoffRegularity.localDepth_isCompact_closure (m + 2) z)
  let b := holderlocalCoeffFamily ν m z ω
  let c := if sign then b else adjointFamily b
  let A := Internal.Ch02.BookCh02.pointwiseCoeffField (Book.Ch02.cubeDomain Q) (c.coeffOn Q)
  have he : A =ᵐ[volume.restrict (cubeSet Q)] a := by
    rw [volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
    have h₀ := Internal.Ch02.BookCh02.pointwiseCoeffField_ae_eq (Book.Ch02.cubeDomain Q) (c.coeffOn Q)
    refine h₀.trans ?_
    filter_upwards [holderlocalCoeffFamily_ae_eq ν m z ω Q Set.Subset.rfl] with x hx
    by_cases h : sign = true
    · subst sign
      change ((b.coeffOn Q).toCoeffField x) =
        holderlocalSignedCoeff m (m + 2) z ν true ω (x + z)
      rw [hx]
      simp only [localCutoffCoeff, holderlocalSignedCoeff, ite_true]
    · have h' : sign = false := Bool.eq_false_iff.mpr h
      subst sign
      change matTranspose ((b.coeffOn Q).toCoeffField x) =
        holderlocalSignedCoeff m (m + 2) z ν false ω (x + z)
      rw [hx]
      dsimp only [localCutoffCoeff, holderlocalSignedCoeff]
      simp only [Bool.false_eq_true, ite_false, matTranspose, Matrix.transpose_add,
        Matrix.transpose_smul, Matrix.transpose_one]
      by_cases hx' : x + z ∈ closure U
      · rw [dite_eq_left hx', dite_eq_left hx']
        exact congrArg (fun v => ν.1 • (1 : Mat d) + v) (localCutoff_skew U m ω ⟨x + z, hx'⟩)
      · rw [dite_eq_right hx', dite_eq_right hx', Matrix.transpose_zero]
  have hc : Book.Ch02.lambdaSq Q (1 / 4) (.finite 2) c =
      Book.Ch02.lambdaSq Q (1 / 4) (.finite 2) b := by
    cases sign
    · exact lambdaSq_adjointFamily _ _ _ _
    · rfl
  have h := Book.Ch02.old_lambdaSq_two_inv_le_dim_mul_pointwiseCoeffField Q c
    (s := 1 / 4) (by norm_num)
  change (Homogenization.lambdaSq Q (1 / 4) (.finite 2) A)⁻¹ ≤ _ at h
  rwa [holderlocal_legacy_lower_congr he, hc] at h

end SpontaneousStochasticity.Holderlocal
