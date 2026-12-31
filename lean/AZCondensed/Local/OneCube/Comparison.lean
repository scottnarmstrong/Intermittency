module

public import AZCondensed.Local.OneCube.Partition
public import AZCondensed.Frozen.Defs.solutionGrad
public import AZCondensed.Model.Basic.Domains
public import AZCondensed.Prelim.Fractional.Besov
public import AZCondensed.Prelim.Fractional.Norms
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.Section4.Provider.ExcessDecay.SlopeStabilityEndpoints
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.Carrier
public import Homogenization.PDE.Harmonic
public import Homogenization.Sobolev.Fractional.EuclideanWspLocalization
import AZCondensed.Local.OneCube.PartitionComparison
import AZCondensed.Local.OneCube.Caccioppoli
import AZCondensed.Local.OneCube.HarmonicComparison
import AZCondensed.Local.OneCube.CellEnergy

/-! # Comparison on one cube -/

public section

open MeasureTheory Homogenization AZCondensed.Prelim
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

namespace AZCondensed

/-- Lemma 3.6. A single dimensional constant controls the Caccioppoli estimate and both Laplace
comparisons. The affine cell-energy estimate retains its explicit coefficient. -/
theorem comparison_on_one_cube_of_inputs (d : ℕ) [NeZero d]
    (e_J_var : ∀ (z : Vec d) (n : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (cube z n) a →
      ∀ ν σ : ℝ, 0 < ν → 0 < σ →
      (∀ᵐ x ∂volume.restrict (cube z n), symmPart (a x) = ν • (1 : Mat d)) →
      ∀ (b : CoeffField d), (b = a ∨ b = fun x ↦ matTranspose (a x)) →
      ∀ f : AHarmonicFunction b (cube z n),
      vecNormSq (volumeAverageVec (cube z n) (fun x ↦
        matVecMul (b x - σ • (1 : Mat d)) (f.toH1.grad x))) ≤
        2 * σ * ν * homogenizationAtom (cube z n) a σ *
          volumeAverage (cube z n) (fun x ↦ vecNormSq (f.toH1.grad x)))
    (e_app_error : ∀ (y : Vec d) (n : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (cube y n) a →
      ∀ ν σ t : ℝ, 0 < ν → 0 < σ → 0 < t →
      (∀ᵐ x ∂volume.restrict (cube y n), symmPart (a x) = ν • (1 : Mat d)) →
      HasSum (fun j : ℕ ↦ (1 - (3 : ℝ) ^ (-2 * t)) *
        (3 : ℝ) ^ (-2 * t * (j : ℝ)) *
          ⨆ i : {i // i ∈ cellIndex d (n - (j : ℤ)) n},
            homogenizationAtom
              (cube (y + (3 : ℝ) ^ (n - (j : ℤ)) • fun k ↦ (i.1 k : ℝ))
                (n - (j : ℤ))) a σ)
        (homogenizationError y n t a σ ^ 2))
    (e_full_pair : ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (k L : ℤ), L ≤ k →
      ∀ (F φ : Vec d → Vec d) (v : H10Function (cube z k)),
        MemVectorL2 (cube z k) F → MemVectorL2 (cube z k) φ →
        fracSeminorm (1 / 4) (cube z k) φ ≠ ∞ →
        (∀ w : H10Function (cube z k),
          (∫ x in cube z k, vecDot (v.grad x) (w.grad x)) =
            ∫ x in cube z k, vecDot (F x) (w.grad x)) →
        ENNReal.ofReal |volumeAverage (cube z k) (fun x ↦ vecDot (v.grad x) (φ x))| ≤
          ENNReal.ofReal C * fracFullNorm L (cube z k) (fun x ↦ φ x - volumeAverageVec (cube z k) φ) *
            (descendantsENNAverage (originCube d k) (k - L).toNat (fun R ↦
              (ENNReal.ofReal ((3 : ℝ) ^ (-(L : ℝ) / 4)) *
                besovNegNorm (1 / 4) (triadicCubeShift R + z) L F) ^ 2)) ^ (1 / 2 : ℝ))
    (e_atom_partition : ∀ (z : Vec d) (n : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (cube z n) a → ∀ ν σ : ℝ, 0 < ν → 0 < σ →
      (∀ᵐ x ∂volume.restrict (cube z n), symmPart (a x) = ν • (1 : Mat d)) →
      ∀ (I : Type) [Countable I] (P : I → Set (Vec d)),
        (∀ i, ∃ (R : Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d) (r : ℝ),
          0 < r ∧ P i = matVecMul R.1 '' axisCube x r) →
        Pairwise (fun i j ↦ Disjoint (P i) (P j)) →
        (⋃ i, P i) =ᵐ[volume] cube z n →
        homogenizationAtom (cube z n) a σ ≤ ∑' i,
          (volume (P i)).toReal / (volume (cube z n)).toReal * homogenizationAtom (P i) a σ)
    (e_local_inherit : ∀ (z : Vec d) (m l : ℤ) (_hlm : l ≤ m)
      (i : Fin d → ℤ) (_hi : i ∈ cellIndex d l m)
      (a : CoeffField d) (_ha : IsUniformlyElliptic (cube z m) a)
      (ν σ s t : ℝ) (_hν : 0 < ν) (_hσ : 0 < σ)
      (_hs : 0 < s) (_hst : s ≤ t)
      (_haSym : ∀ᵐ x ∂volume.restrict (cube z m), symmPart (a x) = ν • (1 : Mat d)),
      let y := z + (3 : ℝ) ^ l • fun j ↦ (i j : ℝ)
      Real.sqrt (homogenizationAtom (cube y l) a σ) ≤ homogenizationError y l t a σ ∧
        homogenizationError y l t a σ ≤ homogenizationError y l s a σ ∧
        homogenizationError y l s a σ ≤
          (3 : ℝ) ^ (s * ((m - l : ℤ) : ℝ)) * homogenizationError z m s a σ)
    (e_dual_osc : ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (k : ℤ)
      (F : Vec d → Vec d) (v : H10Function (cube z k)),
        MemVectorL2 (cube z k) F →
        (∀ w : H10Function (cube z k),
          (∫ x in cube z k, vecDot (v.grad x) (w.grad x)) =
            ∫ x in cube z k, vecDot (F x) (w.grad x)) →
        ENNReal.ofReal ((3 : ℝ)^(-k) * normalizedL2On (cube z k) v.toFun) ≤
          ENNReal.ofReal C * ENNReal.ofReal ((3 : ℝ)^(-(k : ℝ) / 4)) *
            Prelim.besovNegNorm (1 / 4) z k F) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : Vec d) (n : ℤ) (ν σ : ℝ), 0 < ν → 0 < σ →
    ∀ a : CoeffField d,
    (∀ i j : Fin d, MemLp (fun x ↦ a x i j) ⊤ (volume.restrict (cube y n))) →
    (∀ᵐ x ∂volume.restrict (cube y n), a x + matTranspose (a x) = (2 * ν) • (1 : Mat d)) →
    (∀ (w : H1Function (cube y n)) (g : VectorL2 (cube y n)),
      Prelim.fracSeminorm (1 / 4) (cube y n) g < ⊤ →
      IsDivFormWeakSolutionOn a (cube y n) w g →
      Real.sqrt (ν / σ) * vectorNormalizedL2On (cube y (n - 2)) w.grad ≤
        C * (1 + homogenizationError y n (1 / 16) a σ) ^ 4 *
          (oscillationScaled n (cube y n) w.toFun +
            (3 : ℝ) ^ ((n : ℝ) / 4) / σ * (Prelim.fracSeminorm (1 / 4) (cube y n) g).toReal)) ∧
    (∀ (u v : H1Function (cube y n)),
      IsDivFormWeakSolutionOn a (cube y n) u 0 →
      IsWeaklyHarmonicOn (cube y n) v →
      HasZeroTraceDifferenceOn (cube y n) u v →
      (3 : ℝ) ^ (-n) * normalizedL2On (cube y n) (fun x ↦ u x - v x) ≤
        C * homogenizationError y n (1 / 16) a σ *
          Real.sqrt (ν / σ) * vectorNormalizedL2On (cube y n) u.grad) ∧
    (∀ ξ : Vec d,
      ∃ ha : IsUniformlyElliptic (cube y n) a,
      Real.sqrt (ν / σ) * vectorNormalizedL2On (cube y n)
        (solutionGrad (cube y n) ⟨(Model.cube_isDomain y n).1, (Model.cube_isDomain y n).2.1⟩ a ha ξ 0) ≤
        (1 + Real.sqrt (2 * homogenizationAtom (cube y n) a σ)) * Book.Ch02.vecNorm ξ) ∧
    (∀ (u v : H1Function (cube y n)) (g g' : VectorL2 (cube y n)) (c : ℤ) (hc : c ≤ n),
      Prelim.fracSeminorm (1 / 4) (cube y n) g < ⊤ →
      IsDivFormWeakSolutionOn a (cube y n) u g →
      IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (cube y n) v g' →
      HasZeroTraceDifferenceOn (cube y n) u v →
      let B := partitionErrorMax y n c hc a σ
      (3 : ℝ) ^ (-n) * normalizedL2On (cube y n) (fun x ↦ u x - v x) ≤
        C * homogenizationError y n (1 / 16) a σ *
          Real.sqrt (ν / σ) * vectorNormalizedL2On (cube y n) u.grad +
        C * σ⁻¹ * (B * (1 + B) *
          (Prelim.fracFullNorm c (cube y n) (fun x ↦ g x - volumeAverageVec (cube y n) g)).toReal +
          vectorNormalizedL2On (cube y n) (fun x ↦ g x - g' x))) := by
  obtain ⟨A, hA, h₁⟩ := forced_caccioppoli_on_cube d
  obtain ⟨B, hB, h₂⟩ := harmonic_replacement_comparison_of_inputs d e_J_var e_app_error e_dual_osc
  obtain ⟨D, hD, h₄⟩ := forced_partition_comparison_of_inputs (d := d)
    e_J_var e_app_error e_full_pair e_atom_partition e_local_inherit e_dual_osc
  let C := max A (max B D)
  refine ⟨C, hA.trans_le (le_max_left _ _), ?_⟩
  intro y n ν σ hν hσ a hb hs
  have hAC : A ≤ C := le_max_left _ _
  have hBC : B ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hDC : D ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨?_, ?_, affine_dirichlet_cell_energy_of_inputs e_J_var y n ν σ hν hσ a hb hs, ?_⟩
  · intro w g hg hw
    refine (h₁ y n ν σ hν hσ a hb hs w g hg hw).trans ?_
    have hM := oscillationScaled_nonneg n (cube y n) w.toFun
    have hG := ENNReal.toReal_nonneg (a := fracSeminorm (1 / 4) (cube y n) g)
    gcongr
  · intro u v hu hv ht
    refine (h₂ y n ν σ hν hσ a hb hs u v hu hv ht).trans ?_
    have hE : 0 ≤ homogenizationError y n (1 / 16) a σ := Real.sqrt_nonneg _
    have hG := normalizedL2On_nonneg (cube y n) (fun x ↦ euclideanNorm (u.grad x))
    gcongr
  · intro u v g g' c hc hg hu hv ht P
    refine (h₄ y n ν σ hν hσ a hb hs u v g g' c hc hg hu hv ht).trans ?_
    have hE : 0 ≤ homogenizationError y n (1 / 16) a σ := Real.sqrt_nonneg _
    have hU := normalizedL2On_nonneg (cube y n) (fun x ↦ euclideanNorm (u.grad x))
    have hG := normalizedL2On_nonneg (cube y n) (fun x ↦ euclideanNorm (g x - g' x))
    have hN := ENNReal.toReal_nonneg (a := fracFullNorm c (cube y n)
      (fun x ↦ g x - volumeAverageVec (cube y n) g))
    have hcard : (cellIndex d c n).ncard ≠ 0 := by rw [ncard_cellIndex hc]; positivity
    obtain ⟨i, hi⟩ := Set.nonempty_of_ncard_ne_zero hcard
    have hP : 0 ≤ P := (Real.sqrt_nonneg _).trans (Local.OneCube.partitionError_ge hc y a σ i hi)
    change _ ≤ C * _ * _ * _ + C * σ⁻¹ * (P * (1 + P) * _ + _)
    gcongr

end AZCondensed
