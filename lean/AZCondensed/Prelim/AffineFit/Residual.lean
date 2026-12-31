module

public import AZCondensed.Prelim.AffineFit.Formula
public import AZCondensed.Frozen.Defs.solutionFun
public import AZCondensed.Frozen.Defs.solutionGrad
public import AZCondensed.Frozen.coeffField_isUniformlyElliptic
public import AZCondensed.Frozen.neZero_of_model
public import AZCondensed.Model.Basic.Domains
public import Algsuperdiff.Section3.Annealed.RunningDiffusivity.Definition
public import Algsuperdiff.Section3.Cutoff.Finite
import Algsuperdiff.Section3.Provider.Stream.IncrementLaw
import Algsuperdiff.Section4.Provider.ExcessDecay.SandwichNondegeneracyAttainment

/-! # The two-level residual identity

The forcing uses the finite increment version prescribed in the paper in Section 2.1.
Adapted from `AnomalousScaling/Model/BlockTyping/Basic.lean` (constant coefficient ellipticity). -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.Schauder
open Algsuperdiff.Section4.Provider.ExcessDecay
open DivergenceFormProcess.Form
open scoped ENNReal

namespace AZCondensed.Prelim

variable {d : ℕ}

theorem scalarIdentity_isUniformlyElliptic {σ : ℝ} (hσ : 0 < σ) (U : Set (Vec d)) :
    IsUniformlyElliptic U (fun _ ↦ σ • (1 : Mat d)) := by
  refine ⟨fun i j ↦ memLp_top_const ((σ • (1 : Mat d)) i j),
    σ, hσ, ae_of_all _ fun _ ζ ↦ le_of_eq ?_⟩
  have h : matVecMul (1 : Mat d) ζ = ζ := Matrix.one_mulVec ζ
  rw [smul_matVecMul, h, vecDot_smul_right, vecNormSq]

theorem memLp_finiteShellForcing_cube (z : Vec d) (m L : ℤ)
    (ω : ℤ → ShellField d) (ξ : Vec d) :
    MemLp (fun x ↦ matVecMul (Cutoff.finiteShellIncrement ω L m x) ξ) 2
      (volume.restrict (cube z m)) := by
  have hb : Bornology.IsBounded (cube z m) := (Model.cube_isDomain z m).2.1
  have hm : MeasurableSet (cube z m) := (Model.cube_isDomain z m).1.measurableSet
  have : IsFiniteMeasure (volume.restrict (cube z m)) := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hc : Continuous (fun x ↦ matVecMul (Cutoff.finiteShellIncrement ω L m x) ξ) := by
    apply continuous_pi
    intro i
    change Continuous (fun x ↦ ∑ j, Cutoff.finiteShellIncrement ω L m x i j * ξ j)
    exact continuous_finsetSum _ fun j _ ↦
      (Provider.Stream.continuous_finiteShellIncrement_entry ω L m i j).mul continuous_const
  obtain ⟨B, hB⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
  exact MemLp.of_bound hc.aestronglyMeasurable B
    (ae_restrict_of_forall_mem hm fun x hx ↦ hB x (subset_closure hx))

/-- The forcing `(k_m-k_L) ξ` in the fresh response on `z + □_m`. -/
@[expose] noncomputable def finiteShellForcingL2 (z : Vec d) (m L : ℤ)
    (ω : ℤ → ShellField d) (ξ : Vec d) : VectorL2 (cube z m) :=
  (memLp_finiteShellForcing_cube z m L ω ξ).toLp _

/-- The fresh response `v_{Q,g,ξ}` in Section 4, indexed by its cutoff `L = m-g` with `L ≤ m`. -/
@[expose] noncomputable def freshResponseFun (M : ABKModel d) (z : Vec d)
    (m L : ℤ) (_h : L ≤ m) (ω : ℤ → ShellField d) (ξ : Vec d) : Vec d → ℝ :=
  haveI := neZero_of_model M
  solutionFun (cube z m) ⟨(Model.cube_isDomain z m).1, (Model.cube_isDomain z m).2.1⟩
    (fun _ ↦ (Annealed.sigmaBar M L).1 • (1 : Mat d))
    (scalarIdentity_isUniformlyElliptic (Annealed.sigmaBar M L).2 _) ξ
    (finiteShellForcingL2 z m L ω ξ)

/-- The weak gradient of the fresh response in Section 4. -/
@[expose] noncomputable def freshResponseGrad (M : ABKModel d) (z : Vec d)
    (m L : ℤ) (_h : L ≤ m) (ω : ℤ → ShellField d) (ξ : Vec d) : Vec d → Vec d :=
  haveI := neZero_of_model M
  solutionGrad (cube z m) ⟨(Model.cube_isDomain z m).1, (Model.cube_isDomain z m).2.1⟩
    (fun _ ↦ (Annealed.sigmaBar M L).1 • (1 : Mat d))
    (scalarIdentity_isUniformlyElliptic (Annealed.sigmaBar M L).2 _) ξ
    (finiteShellForcingL2 z m L ω ξ)

private theorem memLp_solutionFun_cube [NeZero d] (z : Vec d) (m : ℤ)
    (a : CoeffField d) (ha : IsUniformlyElliptic (cube z m) a)
    (ξ : Vec d) (g : VectorL2 (cube z m)) :
    MemLp (solutionFun (cube z m) ⟨(Model.cube_isDomain z m).1, (Model.cube_isDomain z m).2.1⟩
      a ha ξ g) 2 (volume.restrict (cube z m)) := by
  have hU := cube_eq_axisCube z m
  have hlin : MemLp (vecDot ξ) 2 (volume.restrict (cube z m)) := by
    have hh := memLp_affineEval_of_sandwich (by positivity : 0 < (3 : ℝ) ^ m)
      ((Model.cube_isDomain z m).1.measurableSet) (le_of_eq hU) 0 ξ
    have he : affineEval 0 ξ = vecDot ξ := funext fun x ↦ by rw [affineEval, zero_add]
    rw [he] at hh
    exact hh
  exact hlin.add (Lp.memLp _)

/-- Proposition 7.3 (residual identification). For the two nested comparisons the difference of the
residuals equals `w_pc - Xi`, and its affine slope is the difference of the two slopes.
The identity is pathwise for all boundary directions, so only the nesting
and order of the three scales are needed. -/
theorem twoLevel_residual_slope_eq (M : ABKModel d) (m L₁ c : ℤ)
    (hc : c ≤ L₁) (hL : L₁ ≤ m) (z z' : Vec d)
    (hmid : cube z L₁ ⊆ cube (0 : Vec d) m) (hsmall : cube z' c ⊆ cube z L₁)
    (ω : ℤ → ShellField d) (ξ : Vec d) :
    haveI := neZero_of_model M
    let Pfrξ := volumeAverageVec (cube z (L₁ - 2))
      (freshResponseGrad M 0 m L₁ hL ω ξ)
    let u := solutionFun (cube 0 m) ⟨(Model.cube_isDomain 0 m).1, (Model.cube_isDomain 0 m).2.1⟩
      (coeffField M.nu m ω) (coeffField_isUniformlyElliptic M.nu_pos m ω (Model.cube_isDomain 0 m).2.1) ξ 0
    let v := solutionFun (cube z L₁) ⟨(Model.cube_isDomain z L₁).1, (Model.cube_isDomain z L₁).2.1⟩
      (coeffField M.nu L₁ ω) (coeffField_isUniformlyElliptic M.nu_pos L₁ ω (Model.cube_isDomain z L₁).2.1) Pfrξ 0
    let vTop := freshResponseFun M 0 m c (hc.trans hL) ω ξ
    let vMid := freshResponseFun M z L₁ c hc ω ξ
    let Xi := fun x ↦ vTop x - vMid x - vecDot (Pfrξ - ξ) x
    let wpc := fun x ↦ u x - v x
    let Sigmaξ := (affineMinimizerPair (cube z' c) wpc).2
    let SigmaLinξ := (affineMinimizerPair (cube z' c) Xi).2
    let wu := fun x ↦ u x - vTop x
    let wv := fun x ↦ v x - vMid x - vecDot (Pfrξ - ξ) x
    (fun x ↦ wu x - wv x) = (fun x ↦ wpc x - Xi x) ∧
      Sigmaξ - SigmaLinξ = (affineMinimizerPair (cube z' c) (fun x ↦ wu x - wv x)).2 := by
  intro Pfrξ u v vTop vMid Xi wpc Sigmaξ SigmaLinξ wu wv
  let _ := neZero_of_model M
  have he : (fun x ↦ wu x - wv x) = (fun x ↦ wpc x - Xi x) := by
    funext x
    dsimp [wu, wv, wpc, Xi]
    ring
  refine ⟨he, ?_⟩
  rw [he]
  have hu : MemLp u 2 (volume.restrict (cube (0 : Vec d) m)) := memLp_solutionFun_cube _ _ _ _ _ _
  have hv : MemLp v 2 (volume.restrict (cube z L₁)) := memLp_solutionFun_cube _ _ _ _ _ _
  have htop : MemLp vTop 2 (volume.restrict (cube (0 : Vec d) m)) := memLp_solutionFun_cube _ _ _ _ _ _
  have hmid' : MemLp vMid 2 (volume.restrict (cube z L₁)) := memLp_solutionFun_cube _ _ _ _ _ _
  let U := cube z' c
  have hsub := Measure.restrict_mono_set volume (hsmall.trans hmid)
  have hsub' := Measure.restrict_mono_set volume hsmall
  have hlin : MemLp (vecDot (Pfrξ - ξ)) 2 (volume.restrict U) := by
    have hh := memLp_affineEval_of_sandwich (by positivity : 0 < (3 : ℝ) ^ c)
      ((Model.cube_isDomain z' c).1.measurableSet) (le_of_eq (cube_eq_axisCube z' c)) 0 (Pfrξ - ξ)
    have he : affineEval 0 (Pfrξ - ξ) = vecDot (Pfrξ - ξ) :=
      funext fun x ↦ by rw [affineEval, zero_add]
    rw [he] at hh
    exact hh
  have hXi : MemLp Xi 2 (volume.restrict U) :=
    ((htop.mono_measure hsub).sub (hmid'.mono_measure hsub')).sub hlin
  have hpc : MemLp wpc 2 (volume.restrict U) :=
    (hu.mono_measure hsub).sub (hv.mono_measure hsub')
  have hlinFit := (affineMinimizerPair_cube_formula z' c Xi hXi).2.2.2 (-1) wpc hpc
  have hfun : (fun x ↦ -1 * Xi x + wpc x) = fun x ↦ wpc x - Xi x := by
    funext x
    ring
  rw [hfun] at hlinFit
  have hg := congrArg Prod.snd hlinFit
  change _ = (-1 : ℝ) • SigmaLinξ + Sigmaξ at hg
  rw [neg_one_smul, neg_add_eq_sub] at hg
  exact hg.symm

end AZCondensed.Prelim
