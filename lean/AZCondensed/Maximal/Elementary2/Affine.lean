module

public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.harmonicCubeFun
public import AZCondensed.Frozen.Defs.normalizedSize
public import AZCondensed.Frozen.Defs.homogenizationError
import AZCondensed.Maximal.Elementary.Affine
import AZCondensed.Maximal.Elementary.Maximum
import AZCondensed.Maximal.Elementary2.AffineInputs
import AZCondensed.Local.OneCube.HarmonicComparison
import AZCondensed.Local.OneCube.CellEnergy
import AZCondensed.Prelim.Necas3.DualOsc
import AZCondensed.Slopes.SecondRemainder.PairAlgebra

/-! # Affine data in the spatial moment estimates

The harmonic comparison and cell energy estimates give the small-error
bound. The maximum principle supplies the unconditional bound.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Provider.ExcessDecay Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed

section

variable (d : ℕ)

variable (e_local_inherit : ∀ (z : Vec d) (m l : ℤ) (_hlm : l ≤ m)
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

include e_local_inherit

/-- Lemma 6.1 (comparison). For error at most one, the affine defect is bounded by the error times
the slope, with one constant for all cubes and cutoff fields. -/
theorem affine_solution_small_error_defect_of_inputs [NeZero d]
    (_dirichlet_map_linear_measurable : ∀ [NeZero d]
    (U : Set (Vec d)) (hU : IsOpen U ∧ Bornology.IsBounded U),
    (∀ (a : CoeffField d) (ha : IsUniformlyElliptic U a),
      IsLinearMap ℝ (fun t : Vec d × VectorL2 U ↦ solutionZeroTrace U hU a ha t.1 t.2)) ∧
    (let A := {a : Lp (Mat d) 2 (volume.restrict U) // IsUniformlyElliptic U a}
     @Measurable (Vec d × VectorL2 U × A) (ZeroTraceSobolev U) (borel _) (borel _)
       (fun t ↦ solutionZeroTrace U hU t.2.2.1 t.2.2.2 t.1 t.2.1)) ∧
    ∀ (a : CoeffField d) (_ha : IsUniformlyElliptic U a) (ξ : Vec d) (g : VectorL2 U),
      ∃! w : ZeroTraceSobolev U, IsWeakSolution U a ξ g w) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (y : Vec d) (j : ℤ)
      (ξ : Vec d),
      let a := coeffField M.nu j ω
      let σ := sigmaBar M j
      let F := harmonicCubeFun M y j ω ξ
      homogenizationError y j (1 / 16) a σ ≤ 1 →
      oscillationScaled j (cube y j) (fun x ↦ F x - vecDot ξ x) ≤
        C * Book.Ch02.vecNorm ξ * homogenizationError y j (1 / 16) a σ := by
  let Q (z : Vec d) (n : ℤ) : Book.Ch02.Domain d :=
    ⟨cube z n, Maximal.affine_cube_domain z n, (Model.cube_isDomain z n).2.2⟩
  let flux := fun (z : Vec d) (n : ℤ) ↦ Maximal.affine_flux_response_bound (Q z n)
  exact Maximal.affine_solution_defect_of_inputs
    (harmonic_replacement_comparison_of_inputs d flux Maximal.affine_homogenization_error_hasSum
      (Necas.exists_poisson_l2_le_besov d))
    (affine_dirichlet_cell_energy_of_inputs flux) e_local_inherit

/-- Lemma 6.1. Also equation (6.7). The two bounds for affine harmonic data; the forcing in the
first normalization is zero. -/
theorem affine_data_bounds_of_inputs (cstar : ℝ)
    (_dirichlet_map_linear_measurable : ∀ [NeZero d]
    (U : Set (Vec d)) (hU : IsOpen U ∧ Bornology.IsBounded U),
    (∀ (a : CoeffField d) (ha : IsUniformlyElliptic U a),
      IsLinearMap ℝ (fun t : Vec d × VectorL2 U ↦ solutionZeroTrace U hU a ha t.1 t.2)) ∧
    (let A := {a : Lp (Mat d) 2 (volume.restrict U) // IsUniformlyElliptic U a}
     @Measurable (Vec d × VectorL2 U × A) (ZeroTraceSobolev U) (borel _) (borel _)
       (fun t ↦ solutionZeroTrace U hU t.2.2.1 t.2.2.2 t.1 t.2.1)) ∧
    ∀ (a : CoeffField d) (_ha : IsUniformlyElliptic U a) (ξ : Vec d) (g : VectorL2 U),
      ∃! w : ZeroTraceSobolev U, IsWeakSolution U a ξ g w) :
    ∃ C > 0, ∃ γ₀ > 0, ∀ (γ : ℝ) (M : ABKModel d),
      IsShellModel M γ cstar → IsRotationInvariant M → 0 < γ → γ ≤ γ₀ →
      ∀ (y : Vec d) (j : ℤ) (ξ : Vec d) (ω : ℤ → ShellField d),
      let W := cube y j
      let F := harmonicCubeFun M y j ω ξ
      ENNReal.ofReal (oscillationScaled j W F) + sizeDelta M j W 0 ≤
        ENNReal.ofReal (Real.sqrt d * Book.Ch02.vecNorm ξ) ∧
      oscillationScaled j W (fun x ↦ F x - vecDot ξ x) ≤
        C * Book.Ch02.vecNorm ξ *
          min 1 (homogenizationError y j (1 / 16) (coeffField M.nu j ω) (sigmaBar M j)) := by
  by_cases hd : d = 0
  · refine ⟨1, one_pos, 1, one_pos, fun _ M ↦ ?_⟩
    exact (False.elim ((neZero_of_model M).out hd))
  let : NeZero d := ⟨hd⟩
  obtain ⟨C, hC, hcomp⟩ := affine_solution_small_error_defect_of_inputs d
    e_local_inherit _dirichlet_map_linear_measurable
  refine ⟨max C (Real.sqrt d), hC.trans_le (le_max_left _ _), 1, one_pos, ?_⟩
  intro γ M _ _ _ _ y j ξ ω W F
  let hU := Maximal.affine_cube_domain y j
  let hD : IsOpen W ∧ Bornology.IsBounded W := ⟨hU.1, hU.isBoundedDomain.isBounded⟩
  let a := coeffField M.nu j ω
  let ha : IsUniformlyElliptic W a := coeffField_isUniformlyElliptic M.nu_pos j ω hD.2
  let : IsFiniteMeasure (volumeMeasureOn W) := hU.isFiniteMeasure_restrict_volume
  obtain ⟨w, hw, _, _⟩ := Maximal.affine_solution_rep hU hD a ha ξ
  let u := H1Function.affineOnIsSobolevRegularDomain hU.isSobolevRegularDomain ξ + w.toH1Function
  have hu : u.toFun =ᵐ[volume.restrict W] F := hw
  obtain ⟨hb, hmax⟩ := Maximal.affine_solution_maximum M ω y j ξ
  have h := max_le_iff.1 ((hmax u hu).trans (ENNReal.ofReal_le_ofReal hb))
  refine ⟨?_, ?_⟩
  · have hg := Slopes.pair_sizeDelta_congr M j (Lp.coeFn_zero (Vec d) 2 (volume.restrict W))
    rw [← Slopes.pair_oscillationScaled_congr j hu, ← hg]
    exact h.1
  · let E := homogenizationError y j (1 / 16) a (sigmaBar M j)
    by_cases he : E ≤ 1
    · change _ ≤ _ * _ * min 1 E
      rw [min_eq_right he]
      exact (hcomp M ω y j ξ he).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Book.Ch02.vecNorm_nonneg _))
          (Real.sqrt_nonneg _))
    · change _ ≤ _ * _ * min 1 E
      rw [min_eq_left (le_of_not_ge he), mul_one]
      have hdef := Slopes.pair_oscillationScaled_congr j
        (hu.mono fun x hx ↦ congrArg (· - vecDot ξ x) hx)
      rw [← hdef]
      exact ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.sqrt_nonneg _)
        (Book.Ch02.vecNorm_nonneg _))).1 h.2).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Book.Ch02.vecNorm_nonneg _))

end

end AZCondensed
