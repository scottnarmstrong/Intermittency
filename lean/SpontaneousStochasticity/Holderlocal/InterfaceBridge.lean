module

public import SpontaneousStochasticity.Interfaces.Holderlocal
public import SpontaneousStochasticity.Holderlocal.Prefactors
public import SpontaneousStochasticity.Holderlocal.TileEstimate
import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Public

/-! # Agreement of the quantities in the local Hölder statements with those of the proof -/

public section

namespace SpontaneousStochasticity.Holderlocal

open Homogenization Homogenization.Book.Ch02 MeasureTheory CoarseObservables
open Algsuperdiff.Frozen.Assumptions (ShellField)
open Interfaces.Holderlocal CutoffRegularity
open scoped ENNReal Matrix.Norms.Elementwise

private theorem depth_iSup_eq {β : ℝ} (hβ : 0 < β) (N : ℕ∞) :
    (⨆ k : ℕ, ⨆ _ : (k : ℕ∞) ≤ N, ENNReal.ofReal ((3 : ℝ) ^ (β * (k : ℝ)))) =
      if N = ⊤ then ⊤ else ENNReal.ofReal ((3 : ℝ) ^ (β * (N.toNat : ℝ))) := by
  by_cases hN : N = ⊤
  · rw [ite_eq_left hN]
    apply ENNReal.eq_top_of_forall_nnreal_le
    intro r
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (r : ℝ)
      (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 3) hβ)
    refine le_iSup_of_le k (le_iSup_of_le (hN ▸ le_top) ?_)
    rw [← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_natCast]
    exact hk.le
  · rw [ite_eq_right hN]
    have hn := ENat.natCast_toNat hN
    apply le_antisymm
    · refine iSup_le fun k => iSup_le fun hk => ENNReal.ofReal_le_ofReal ?_
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [← hn] at hk
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.cast_le.mp hk)) hβ.le
    · exact le_iSup_of_le N.toNat (le_iSup_of_le hn.le le_rfl)

/-- The supremum over finite lower bounds of each depth equals the extended
depth power at positive exponent, on every shell sample. -/
theorem localHolderDepthFactor_eq_holderTileDepthFactor {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (ν : {v : ℝ // 0 < v}) {Creg : ℝ} (hβ : 0 < Creg * Real.sqrt γ)
    (m : ℤ) (z : Vec d) (ω : ShellSequence d) :
    localHolderDepthFactor hP ν Creg m z ω = holderTileDepthFactor hP ν Creg m z ω := by
  unfold localHolderDepthFactor holderTileDepthFactor
  dsimp only
  simp only [depth_iSup_eq hβ]
  apply le_antisymm
  · exact iSup_le fun Q => iSup_le fun hQ =>
      le_iSup_of_le (⟨Q, hQ⟩ : HolderTiles d m) le_rfl
  · exact iSup_le fun k =>
      le_iSup_of_le k.1 (le_iSup_of_le k.2 le_rfl)

private theorem holderlocal_centered_coeffOn_aeeq {d : ℕ} [NeZero d]
    (ν : {v : ℝ // 0 < v}) (m : ℤ) (z : Vec d) (ω : ShellSequence d) :
    let Q := originCube d (m + 2)
    letI : CompactSpace (closure (openCubeSet Q)) := isCompact_iff_compactSpace.1
      (cutoff_isCompact_closure_openCubeSet Q)
    letI : IsFiniteMeasure (volumeMeasureOn (openCubeSet Q)) :=
      (isBoundedDomain_openCubeSet Q).isFiniteMeasure_restrict_volume
    let ω' := ShellField.translateSequence z ω
    let κ : Cellprob.CellCompactSkew Q := ⟨localCutoff (openCubeSet Q) m ω',
      localCutoff_skew (openCubeSet Q) m ω'⟩
    ∀ R, openCubeSet R ⊆ openCubeSet Q →
      CoeffOn.AEEq ((Cellprob.cellCompactCoeffFamily Q ν κ).coeffOn R)
        ((holderlocalCoeffFamily ν m z ω).coeffOn R) := by
  classical
  intro Q ω' κ R hR
  let : CompactSpace (closure (openCubeSet Q)) := isCompact_iff_compactSpace.1
    (cutoff_isCompact_closure_openCubeSet Q)
  let : IsFiniteMeasure (volumeMeasureOn (openCubeSet Q)) :=
    (isBoundedDomain_openCubeSet Q).isFiniteMeasure_restrict_volume
  let U := openCube z ((3 : ℝ) ^ (m + 2))
  let : CompactSpace (closure U) := isCompact_iff_compactSpace.1
    (localDepth_isCompact_closure (m + 2) z)
  have hU : (fun x => x + z) '' openCubeSet Q = U := by
    rw [show U = openCube z ((3 : ℝ) ^ (m + 2)) from rfl,
      ZeroTraceNegativeNorm.openCube_eq_translateSet_originCube]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
  let k (x : Vec d) := if hx : x ∈ closure (openCubeSet Q) then κ.1 ⟨x, hx⟩ else 0
  have ha := Cellprob.cellCompactCoeffFamily_ae_eq_descendant Q ν κ k
    (fun x => by simp only [k, dite_eq_left x.2]) hR
  have hb := holderlocalCoeffFamily_ae_eq ν m z ω R hR
  change _ =ᵐ[volumeMeasureOn (openCubeSet R)] _
  refine ha.trans (Filter.EventuallyEq.trans ?_ hb.symm)
  filter_upwards [ae_restrict_mem (measurableSet_openCubeSet R)] with x hx
  have hxU : x + z ∈ U := hU ▸ ⟨x, hR hx, rfl⟩
  dsimp only [k]
  rw [dite_eq_left (subset_closure (hR hx)), localCutoffCoeff,
    dite_eq_left (subset_closure hxU)]
  congr 1
  change localCutoff (openCubeSet Q) m ω' ⟨x, subset_closure (hR hx)⟩ =
    localCutoff U m ω ⟨x + z, subset_closure hxU⟩
  have htransport (V : Set (Vec d)) [CompactSpace (closure V)]
      (hV : (fun y => y + z) '' openCubeSet Q = V) (hy : x + z ∈ closure V) :
      localCutoff V m ω ⟨x + z, hy⟩ =
        localCutoff (openCubeSet Q) m ω' ⟨x, subset_closure (hR hx)⟩ := by
    subst V
    exact localCutoff_translate (openCubeSet Q) z m ω ⟨x, subset_closure (hR hx)⟩
  exact (htransport U hU (subset_closure hxU)).symm

/-- The two centered realizations of the local cutoff give the same lower
ellipticity index on the larger window, for all samples. -/
theorem localHolderEllipticity_eq_holderlocal_lambdaSq {d : ℕ} [NeZero d] {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) (z : Vec d) (ω : ShellSequence d)
    (t : ℝ) (q : Book.Ch02.MultiscaleExponent) :
    localHolderEllipticity hP ν m z ω t q = (effectiveDiffusivity P hP m ν : ℝ) *
      (lambdaSq (originCube d (m + 2)) t q (holderlocalCoeffFamily ν m z ω))⁻¹ := by
  classical
  let Q := originCube d (m + 2)
  let : CompactSpace (closure (openCubeSet Q)) := isCompact_iff_compactSpace.1
    (cutoff_isCompact_closure_openCubeSet Q)
  let : IsFiniteMeasure (volumeMeasureOn (openCubeSet Q)) :=
    (isBoundedDomain_openCubeSet Q).isFiniteMeasure_restrict_volume
  let ω' := ShellField.translateSequence z ω
  let κ : Cellprob.CellCompactSkew Q := ⟨localCutoff (openCubeSet Q) m ω',
    localCutoff_skew (openCubeSet Q) m ω'⟩
  let a := Cellprob.cellCompactCoeffFamily Q ν κ
  let b := holderlocalCoeffFamily ν m z ω
  have hz (R : TriadicCube d) : translateCube (0 : Fin d → ℤ) R = R := by
    cases R
    simp [translateCube]
  have hzs (n : ℕ) : descendantTranslationShift n (0 : Fin d → ℤ) = 0 := by
    ext i
    simp [descendantTranslationShift]
  change (effectiveDiffusivity P hP m ν : ℝ) * (lambdaSq Q t q a)⁻¹ =
    (effectiveDiffusivity P hP m ν : ℝ) * (lambdaSq Q t q b)⁻¹
  apply congrArg (fun ℓ : ℝ => (effectiveDiffusivity P hP m ν : ℝ) * ℓ⁻¹)
  conv_lhs => rw [← hz Q]
  refine lambdaSq_translateCube_of_coarseSigmaStarInvMatrixNorm a b 0 Q t q ?_
  intro n R hR
  rw [hzs, hz]
  unfold coarseSigmaStarInvMatrixNorm
  rw [sigmaStarInvCoarse_eq_ofAEEq (holderlocal_centered_coeffOn_aeeq ν m z ω R
    (openCubeSet_subset_of_mem_descendantsAtScale (sub_le_self _ (Int.natCast_nonneg n)) hR))]

/-- The signed local extension agrees with the interface's transpose convention. -/
theorem holderlocalSignedCoeff_eq_interface {d : ℕ} (m : ℤ) (z : Vec d)
    (ν : {v : ℝ // 0 < v}) (sign : Bool) (ω : ShellSequence d) :
    let U := openCube z ((3 : ℝ) ^ (m + 2))
    letI : CompactSpace (closure U) := isCompact_iff_compactSpace.1
      (localDepth_isCompact_closure (m + 2) z)
    holderlocalSignedCoeff m (m + 2) z ν sign ω =
      fun x => if sign then localCutoffCoeff U ω m ν x else
        (localCutoffCoeff U ω m ν x).transpose := by
  intro U
  let : CompactSpace (closure U) := isCompact_iff_compactSpace.1
    (localDepth_isCompact_closure (m + 2) z)
  classical
  funext x
  cases sign
  · simp only [holderlocalSignedCoeff, localCutoffCoeff, Bool.false_eq_true, ite_false,
      Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one]
    split_ifs with hx
    · exact congrArg (fun k => ν.1 • (1 : Mat d) + k)
        (localCutoff_skew U m ω ⟨x, hx⟩).symm
    · rw [Matrix.transpose_zero]
  · rfl

end SpontaneousStochasticity.Holderlocal
