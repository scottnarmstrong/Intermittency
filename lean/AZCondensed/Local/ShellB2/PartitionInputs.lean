module

public import AZCondensed.Local.ShellB.Correction
public import AZCondensed.Prelim.Fractional.Norms
public import Algsuperdiff.Section4.Support.Dirichlet
import AZCondensed.Local.ShellB.FullForcing
import AZCondensed.Local.ShellB2.CorrectionRegularity
import AZCondensed.Local.ShellB.ComparisonEquations
import AZCondensed.Model.Series.ShellSeries
import AZCondensed.Prelim.Cubes.Geometry
import AZCondensed.Prelim.Grid.Partition
import AZCondensed.Prelim.Necas32.DescendantError
import Algsuperdiff.Section4.Provider.ExcessDecay.EdFinalInputs
import Algsuperdiff.Section5.Support.SolutionScaling
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.Ring

/-! Admissibility of the weak comparison pair and its fractional forcing. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open Algsuperdiff.Section4.Provider.ExcessDecay Algsuperdiff.Section5.Support
open scoped ENNReal NNReal

namespace AZCondensed.Local

section
variable (d J : ℕ)

variable (e_local_fresh_b_split :
  ∃ C : ℝ≥0, ∀ (M : ABKModel d) (z x : Vec d) (m i L : ℤ),
    L < i → i ≤ m → ∀ hx : x ∈ cube z (m - 2), cube x i ⊆ cube z m →
    ∀ (ω : ℤ → ShellField d), Cutoff.LowerTailGood ω →
    ∀ (η ξ : Vec d), euclideanNorm ξ = 1 →
    let q := freshComparisonWindow z x m i
    let Q := cube q.1 q.2
    let φ := freshComparisonCorrection M z x m i L hx ω η
    let κ := ENNReal.ofReal (freshShellDerivativeNorm M z L m ω)
    let Z := ENNReal.ofReal (freshComparisonError M J z x m i L hx ω η ξ)
    let σ := ENNReal.ofReal (sigmaBar M L)
    let g := freshComparisonForcing M z x m i L hx ω η
    let K := ShellField.sum (Finset.Ioc L m) ω
    σ⁻¹ * Prelim.fracFullNorm L (cube x i) (fun y ↦ g y - matVecMul (K y) ξ) ≤
      (C : ℝ≥0∞) * κ * Z + C * (σ⁻¹ * Prelim.fracFullNorm L Q
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ))))

private theorem partition_error_max_le_fresh_error (hJ : 64 ≤ J)
    (M : ABKModel d) (z x : Vec d) (m i L : ℤ) (hLi : L ≤ i)
    (hx : x ∈ cube z (m - 2)) (ω : ℤ → ShellField d) (η ξ : Vec d) :
    let a : CoeffField d := fun y ↦ coeffField M.nu L ω y
    let B := ⨆ j : {j // j ∈ cellIndex d L i},
      homogenizationError (x + (3 : ℝ) ^ L • fun k ↦ (j.1 k : ℝ)) L (1 / 16) a (sigmaBar M L)
    B ≤ freshComparisonError M J z x m i L hx ω η ξ := by
  intro a B
  have hσ : 0 < sigmaBar M L := (Annealed.sigmaBar M L).2
  have hJ' : (64 : ℝ) ≤ J := by exact_mod_cast hJ
  have hJpos : (0 : ℝ) < J := by linarith
  have hJs : (1 / (J : ℝ)) ≤ 1 / 16 := by
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h0 (k : ℤ) : (0 : Fin d → ℤ) ∈ cellIndex d L k := by
    simp only [cellIndex, Set.mem_ofPred_eq, Pi.zero_apply, Int.cast_zero]
    rw [show (fun _ : Fin d ↦ (0 : ℝ)) = 0 from rfl, smul_zero, mem_openCubeSet_originCube_iff]
    intro a
    simp only [Pi.zero_apply]
    have h := zpow_pos (by norm_num : (0 : ℝ) < 3) k
    constructor <;> linarith
  have hfin : (cellIndex d L i).Finite := by
    have H := AZCondensed.Prelim.ncard_cellIndex (d := d) hLi
    exact Set.finite_of_ncard_ne_zero (by rw [H]; positivity)
  let : Fintype {j // j ∈ cellIndex d L i} := hfin.fintype
  let j₀ : {j // j ∈ cellIndex d L i} := ⟨0, h0 i⟩
  let E (s : ℝ) (j : {j // j ∈ cellIndex d L i}) :=
    homogenizationError (x + (3 : ℝ) ^ L • fun k ↦ (j.1 k : ℝ)) L s a (sigmaBar M L)
  have hmono (j : {j // j ∈ cellIndex d L i}) : E (1 / 16) j ≤ E (1 / (J : ℝ)) j := by
    let y := x + (3 : ℝ) ^ L • fun k ↦ (j.1 k : ℝ)
    have ha : IsUniformlyElliptic (cube y L) a :=
      coeffField_isUniformlyElliptic M.nu_pos L ω (Model.cube_isDomain y L).2.1
    have hs : ∀ᵐ x ∂volume.restrict (cube y L), symmPart (a x) = M.nu • (1 : Mat d) :=
      ae_of_all _ ((Model.shell_series_ae M).2 ω L).2
    have H := (homogenizationError_subcube_bounds y L L le_rfl 0 (h0 L) a ha M.nu (sigmaBar M L)
      (1 / (J : ℝ)) (1 / 16) M.nu_pos hσ (by positivity) hJs hs).2.1
    simpa only [y, Pi.zero_apply, Int.cast_zero, show (fun _ : Fin d ↦ (0 : ℝ)) = 0 from rfl,
      smul_zero, add_zero, E] using H
  have hB : B ≤ ⨆ j, E (1 / (J : ℝ)) j := by
    have : Nonempty {j // j ∈ cellIndex d L i} := ⟨j₀⟩
    exact ciSup_le fun j ↦ (hmono j).trans (le_ciSup (Set.finite_range _).bddAbove j)
  refine hB.trans ?_
  unfold freshComparisonError
  have hK : 0 ≤ freshShellDerivativeNorm M z L m ω := by
    unfold freshShellDerivativeNorm
    exact mul_nonneg (inv_nonneg.mpr hσ.le)
      (add_nonneg (add_nonneg (Cutoff.localCubeControl_nonneg _ _) (mul_nonneg (by positivity)
        (Provider.Stream.localCubeDerivNorm_nonneg _ _))) (mul_nonneg (by positivity)
          (Provider.Stream.localCubeSecondDerivNorm_nonneg _ _)))
  exact le_add_of_nonneg_right (euclideanNorm_nonneg (η - ξ)) |>.trans
    (by
      push_cast
      dsimp only [E]
      have h := le_max_right (⨆ j : {j // j ∈ cellIndex d L (freshComparisonWindow z x m i).2},
        homogenizationError ((freshComparisonWindow z x m i).1 +
          (3 : ℝ) ^ L • fun a ↦ (j.1 a : ℝ)) L (1 / (J : ℝ)) a (sigmaBar M L))
        (⨆ j : {j // j ∈ cellIndex d L i},
          homogenizationError (x + (3 : ℝ) ^ L • fun a ↦ (j.1 a : ℝ)) L (1 / (J : ℝ)) a (sigmaBar M L))
      have hosc := Algsuperdiff.Section4.Provider.ExcessDecay.oscillationScaled_nonneg
        (freshComparisonWindow z x m i).2
        (cube (freshComparisonWindow z x m i).1 (freshComparisonWindow z x m i).2)
        (fun y ↦ harmonicCubeFun M z m ω η y - vecDot η y)
      have hr := normalizedL2On_nonneg
        (cube (freshComparisonWindow z x m i).1 (freshComparisonWindow z x m i).2)
        (ZeroTraceSobolev.toL2 (freshComparisonHarmonicDefect M z x m i hx ω η))
      have hr' := mul_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 3)
        (-(freshComparisonWindow z x m i).2)) hr
      linarith only [h, hosc, hr', hK])

private theorem add_harmonic_to_fresh_comparison {S : Set (Vec d)} (σ : ℝ)
    {u v : H1Function S} {g : Vec d → Vec d}
    (hu : IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) S u g)
    (hv : IsWeaklyHarmonicOn S v) :
    IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) S (u + v) g := by
  intro ϕ
  have he (ξ : Vec d) : matVecMul (σ • (1 : Mat d)) ξ = σ • ξ := by
    rw [smul_matVecMul, show matVecMul (1 : Mat d) ξ = ξ from Matrix.one_mulVec ξ]
  have h := hu ϕ
  simp only [he, vecDot_smul_left, integral_const_mul] at h
  simp only [H1Function.add_grad, he, vecDot_smul_left, vecDot_add_left, integral_const_mul]
  rw [integral_add
    (integrableOn_vecDot_of_memVectorL2 u.grad_memVectorL2 ϕ.toH1Function.grad_memVectorL2)
    (integrableOn_vecDot_of_memVectorL2 v.grad_memVectorL2 ϕ.toH1Function.grad_memVectorL2),
    hv ϕ, add_zero, h]

include e_local_fresh_b_split in
/-- Lemma 7.1 (partition input). The specified comparison pair has the two weak equations and
matching traces, with the required forcing regularity and a partition error bounded by `Z`. -/
theorem fresh_partition_pair_admissible_of_inputs (hJ : 64 ≤ J)
    (M : ABKModel d) (z x : Vec d) (m i L : ℤ) (hLi : L < i) (him : i ≤ m)
    (hx : x ∈ cube z (m - 2)) (hsub : cube x i ⊆ cube z m)
    (ω : ℤ → ShellField d) (hω : Cutoff.LowerTailGood ω) (η ξ : Vec d) (hξ : euclideanNorm ξ = 1)
    (u w : H1Function (cube x i))
    (hu : u.toFun =ᵐ[volume.restrict (cube x i)] harmonicCubeFun M z m ω η)
    (hw : w.toFun =ᵐ[volume.restrict (cube x i)]
      shellComparisonRemainder M z m (m - L).toNat ω η ξ) :
    let S := cube x i
    let a : CoeffField d := fun y ↦ coeffField M.nu L ω y
    let B := ⨆ j : {j // j ∈ cellIndex d L i},
      homogenizationError (x + (3 : ℝ) ^ L • fun k ↦ (j.1 k : ℝ)) L (1 / 16) a (sigmaBar M L)
    let K := ShellField.sum (Finset.Ioc L m) ω
    let g := freshComparisonForcing M z x m i L hx ω η
    ∃ (H : H1Function S) (G G' : VectorL2 S),
      let v := u - w + H
      IsWeaklyHarmonicOn S H ∧ HasZeroTraceDifferenceOn S w H ∧
      HasZeroTraceDifferenceOn S u v ∧
      (G : Vec d → Vec d) =ᵐ[volume.restrict S] g ∧
      (G' : Vec d → Vec d) =ᵐ[volume.restrict S] (fun y ↦ matVecMul (K y) ξ) ∧
      Prelim.fracSeminorm (1 / 4) S G < ⊤ ∧
      IsDivFormWeakSolutionOn a S u G ∧
      IsDivFormWeakSolutionOn (fun _ ↦ sigmaBar M L • (1 : Mat d)) S v G' ∧
      B ≤ freshComparisonError M J z x m i L hx ω η ξ := by
  intro S a B K g
  let : NeZero d := neZero_of_model M
  have hS : IsOpenBoundedConvexDomain S := isOpenBoundedConvexDomain_cubeSetAt x i
  obtain ⟨H, r, hH, hval, hgrad⟩ := exists_harmonicReplacementPair hS (Model.cube_isDomain x i).2.2 w
  have hG := memVectorL2_freshComparisonForcing_on_cube M z x m i L hx hsub ω η
  have hG' := memVectorL2_freshSlopeForce x i L m ω ξ
  let G := hG.toLp g
  let G' := hG'.toLp (fun y ↦ matVecMul (K y) ξ)
  have heq := freshComparison_equations M z x m i L hLi him hx hsub ω hω η ξ u w hu hw
  obtain ⟨Cb, Hb⟩ := e_local_fresh_b_split
  have hφ := fresh_correction_fracFullNorm_lt_top M z x m i L hLi.le him hx ω η
  obtain ⟨Cg, hCg, Hg⟩ := fresh_full_forcing_norm_le d
  let σ := ENNReal.ofReal (sigmaBar M L)
  have hdiff : σ⁻¹ * Prelim.fracFullNorm L S (fun y ↦ g y - matVecMul (K y) ξ) < ⊤ :=
    (Hb M z x m i L hLi him hx hsub ω hω η ξ hξ).trans_lt <| by
      have hσ : σ⁻¹ < ⊤ := ENNReal.inv_lt_top.mpr
        (ENNReal.ofReal_pos.mpr (Annealed.sigmaBar M L).2)
      exact ENNReal.add_lt_top.mpr ⟨by finiteness, ENNReal.mul_lt_top (by finiteness)
        (ENNReal.mul_lt_top hσ hφ)⟩
  have hfull : σ⁻¹ * Prelim.fracFullNorm L S g < ⊤ :=
    (Hg M z x m i L hLi.le hsub ω ξ hξ g hG).trans_lt
      (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hdiff⟩)
  have hF : Prelim.fracSeminorm (1 / 4) S G < ⊤ := by
    rw [Prelim.fracSeminorm_congr_ae (1 / 4) S hG.coeFn_toLp, lt_top_iff_ne_top]
    intro ht
    have hs : Prelim.fracFullNorm L S g = ⊤ := by
      unfold Prelim.fracFullNorm
      rw [ht, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.2 (by positivity))), add_top]
    rw [hs, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)] at hfull
    exact (lt_irrefl _ hfull)
  refine ⟨H, G, G', hH, ⟨r, ?_, ?_⟩, ⟨r, ?_, ?_⟩, hG.coeFn_toLp,
    hG'.coeFn_toLp, hF, (isDivFormWeakSolutionOn_congr_ae hG.coeFn_toLp).2 heq.2.1,
    (isDivFormWeakSolutionOn_congr_ae hG'.coeFn_toLp).2 (add_harmonic_to_fresh_comparison d (sigmaBar M L) heq.2.2 hH),
    partition_error_max_le_fresh_error d J hJ M z x m i L hLi.le hx ω η ξ⟩
  · intro y
    rw [hval y]
    ring
  · intro y
    rw [hgrad y, sub_add_cancel]
  · intro y
    simp only [H1Function.add_toFun, H1Function.sub_toFun, hval y]
    ring
  · intro y
    simp only [H1Function.add_grad, H1Function.sub_grad, hgrad y]
    abel

end

end AZCondensed.Local
