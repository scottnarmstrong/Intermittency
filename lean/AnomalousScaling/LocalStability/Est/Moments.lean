module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.TwoLevel.Defs.Error
import AnomalousScaling.LocalStability.Est.Shell
import AnomalousScaling.LocalStability.Defs.Quantities
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogModel.ErrorBounds
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Prelim.Pullback.Response
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Prelim.Shared.CubePerturb
import AnomalousScaling.Root.Defs.Shell
import AnomalousScaling.Root.Defs.Sigma
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Moments of the errors at a cutoff: `(e.loc.moments)`

AZ `sections/12-local-stability.tex:307-311`: for a cube `Q` of scale `l`, `L'' ≥ l` and
`1 ≤ q ≤ (Cγ)^{-1}`, `‖ℰ_{1/64}(Q; L'')‖_{L^q} ≤ C √(qγ)`. As in the source:
`a_{L''} - (k_{L''} - k_l)_Q = a_l + K - (K)_Q` with `K = k_{L''} - k_l`, whose size at the
scale `l` is at most `C √γ ∑_{k > l} 3^{-(1-γ)(k-l)} M_k(Q)`; then Lemma `l.pre.perturb`(b.1),
Lemma `l.pre.homog`(b), `(e.root.shell)` and Hölder's inequality.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

/-- `∑_{l < k ≤ n} 3^{-(1-γ)(k-l)} ≤ 1` for `γ ≤ 1/4`. -/
private theorem locEst_sum_discount_le {γ : ℝ} (hγ : γ ≤ 1 / 4) (l n : ℤ) :
    ∑ k ∈ Finset.Ioc l n, (3 : ℝ) ^ (-(1 - γ) * ((k : ℝ) - l)) ≤ 1 := by
  have hhalf : (3 : ℝ) ^ (-(3 / 4) : ℝ) ≤ 1 / 2 := by
    refine (pow_le_pow_iff_left₀ (Real.rpow_nonneg zero_le_three _) (by norm_num)
      four_ne_zero).1 ?_
    rw [← Real.rpow_mul_natCast zero_le_three,
      show (-(3 / 4) : ℝ) * (4 : ℕ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    norm_num
  have hterm : ∀ k ∈ Finset.Ioc l n, (3 : ℝ) ^ (-(1 - γ) * ((k : ℝ) - l)) ≤
      1 / 2 * (1 / 2) ^ (k - l - 1).toNat := by
    intro k hk
    have hk' := (Finset.mem_Ioc.1 hk).1
    set j := (k - l - 1).toNat with hj
    have hkj : (k : ℝ) - l = ((j + 1 : ℕ) : ℝ) := by
      have h : k - l = ((j + 1 : ℕ) : ℤ) := by omega
      exact_mod_cast h
    rw [hkj, Real.rpow_mul_natCast zero_le_three, ← pow_succ']
    refine pow_le_pow_left₀ (Real.rpow_nonneg zero_le_three _) (le_trans ?_ hhalf) _
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hγ])
  have hinj : Set.InjOn (fun k : ℤ ↦ (k - l - 1).toNat) (Finset.Ioc l n) := by
    intro a ha b hb h
    simp only [Finset.coe_Ioc, Set.mem_Ioc] at ha hb h
    omega
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum,
    ← Finset.sum_image (f := fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) hinj]
  have h := summable_geometric_two.sum_le_tsum
    ((Finset.Ioc l n).image fun k ↦ (k - l - 1).toNat) fun _ _ ↦ by positivity
  rw [tsum_geometric_two] at h
  linarith only [h]

/-- `ℰ_{1/64}(Q; L'')` is measurable. -/
private theorem locEst_measurable_cubeError (M : ABKModel d) (x : Vec d) {l L : ℤ}
    (hl : l ≤ L) : Measurable (TwoLevel.cubeError M (1 / 64) x l L) := by
  have : NeZero d := neZero_of_model M
  have hR : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  set U := cube x l with hU
  set H : (ℤ → ShellField d) → Mat d := fun ω ↦
    volumeAverageMat U (TwoLevel.shellBand ω l L) with hH
  have hUb : Bornology.IsBounded U := by
    rw [hU, ← compare_rotCube_one]
    exact (rotCube_isDomain hR x l).2.1
  have hUm : MeasurableSet U := by
    rw [hU, ← compare_rotCube_one]
    exact (rotCube_isDomain hR x l).1.measurableSet
  have hentry : ∀ (n : ℤ) (y : Vec d) (i j : Fin d),
      Measurable fun ω : ℤ → ShellField d ↦ coeffField M.nu n ω y i j := fun n y i j ↦
    (measurable_apply_entry y i j).comp (measurable_coeffField M.nu n)
  have hband : ∀ (ω : ℤ → ShellField d) (y : Vec d), TwoLevel.shellBand ω l L y =
      coeffField M.nu L ω y - coeffField M.nu l ω y := fun ω y ↦ by
    rw [TwoLevel.coeffField_eq_add_shellBand M.nu ω l L y, add_sub_cancel_left]
  have hHm : ∀ i j, Measurable fun ω ↦ H ω i j := by
    intro i j
    have hjoint : StronglyMeasurable (Function.uncurry fun (y : Vec d)
        (ω : ℤ → ShellField d) ↦ TwoLevel.shellBand ω l L y i j) := by
      refine stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
        (fun ω ↦ (TwoLevel.contDiff_shellBand ω l L i j).continuous) fun y ↦ ?_
      simp only [hband, Matrix.sub_apply]
      exact ((hentry L y i j).sub (hentry l y i j)).stronglyMeasurable
    exact (hjoint.integral_prod_left' (μ := volume.restrict U)).measurable.const_mul _
  have hHskew : ∀ ω, matTranspose (-H ω) = - -H ω := by
    intro ω
    funext i j
    change -(H ω j i) = - -(H ω i j)
    have h : ∀ y, TwoLevel.shellBand ω l L y j i = -TwoLevel.shellBand ω l L y i j := fun y ↦
      congrFun (congrFun (TwoLevel.matTranspose_shellBand ω l L y) i) j
    simp only [hH, volumeAverageMat, volumeAverage, h, integral_neg, mul_neg]
  have heq : TwoLevel.cubeError M (1 / 64) x l L = fun ω ↦
      homogErrorS (1 / 64) 1 x l (fun y ↦ coeffField M.nu L ω y + -H ω) (sigmaBar M l) := by
    funext ω
    simp only [TwoLevel.cubeError, ite_eq_left hl, min_eq_left hl, sub_eq_add_neg, hH, hU]
  rw [heq]
  refine measurable_homogErrorS_of M.nu_pos hR x l (fun ω i j ↦ ?_) (fun ω y i j ↦ ?_)
    (fun _ _ _ y _ i j ↦ ?_) (fun ω ↦ ?_) (by norm_num) (Annealed.sigmaBar M l).2
  · exact ((continuous_coeffField M.nu L ω).matrix_elem i j).add continuous_const
  · have h1 := coeffField_add_swap M.nu L ω y i j
    have h2 : -H ω j i = - -H ω i j := congrFun (congrFun (hHskew ω) i) j
    change (coeffField M.nu L ω y i j + -H ω i j) +
      (coeffField M.nu L ω y j i + -H ω j i) = _
    rw [← h1, h2]
    ring
  · exact (hentry L y i j).add (hHm i j).neg
  · rw [compare_rotCube_one]
    have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hUb.measure_lt_top.ne
    exact IsUniformlyElliptic.add_constant_skew
      (coeffField_isUniformlyElliptic M.nu_pos L ω hUb) (hHskew ω)

private theorem locEst_cubic_mono {C E B B' : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E) (hB : 0 ≤ B)
    (h : B ≤ B') : C * (1 + E + B) ^ 2 * (E + B) ≤ C * (1 + E + B') ^ 2 * (E + B') := by
  have := hB.trans h
  gcongr

/-- The pointwise bound: the perturbation lemma for `a_{L''} - (K)_Q = a_l + K - (K)_Q` and
the bound for the size of `K = k_{L''} - k_l` by the shells. -/
private theorem locEst_cubeError_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hc : 0 < cstar) :
    ∃ C γ₀ : ℝ, 0 ≤ C ∧ 0 < γ₀ ∧
      ∀ M : ABKModel d, Disorder.cstar M = cstar → M.gamma ≤ γ₀ →
        ∀ (x : Vec d) (l L : ℤ), l ≤ L → ∀ ω : ℤ → ShellField d,
          let E := homogErrorS (1 / 64) 1 x l (coeffField M.nu l ω).toFun (sigmaBar M l)
          let B := 4 * (Real.sqrt cstar)⁻¹ * Real.sqrt M.gamma * shellSum M.gamma
            (fun k ↦ (Root.shellSize M.gamma k (cube x l) (ω k)).toReal) l L
          TwoLevel.cubeError M (1 / 64) x l L ω ≤ C * (1 + E + B) ^ 2 * (E + B) := by
  obtain ⟨Cp, hCp, hpert⟩ := exists_homogErrorS_add_smooth_skew_le d hd
  obtain ⟨Cr, γr, hCr, hγr, hroot⟩ := Root.sigmaBar_root_bounds d hc
  refine ⟨Cp * 64, γr, by positivity, hγr, fun M hcs hγ x l L hl ω ↦ ?_⟩
  intro E B
  have hR : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hσ : 0 < sigmaBar M l := (Annealed.sigmaBar M l).2
  set U := cube x l with hU
  have hUb : Bornology.IsBounded U := by
    rw [hU, ← compare_rotCube_one]
    exact (rotCube_isDomain hR x l).2.1
  have hUconv : Convex ℝ U := by
    rw [hU, ← compare_rotCube_one]
    exact (isOpenBoundedConvexDomain_rotCube hR x l).2.2
  set K := TwoLevel.shellBand ω l L with hK
  set H : ℤ → ℝ := fun k ↦ (3 : ℝ) ^ (M.gamma * k) *
    (Root.shellSize M.gamma k U (ω k)).toReal with hH
  have hH0 : ∀ k, 0 ≤ H k := fun k ↦
    mul_nonneg (Real.rpow_nonneg zero_le_three _) ENNReal.toReal_nonneg
  obtain ⟨s, hs, hKs⟩ : ∃ s ⊆ Finset.Ioc l L, K = fun y ↦ ∑ k ∈ s, ω k y := by
    rcases TwoLevel.shellBand_eq_sum ω hl with ⟨-, h⟩ | h
    · exact ⟨_, subset_rfl, funext h⟩
    · exact ⟨∅, Finset.empty_subset _, funext fun y ↦ by rw [hK, h, Finset.sum_empty]⟩
  have hreg := locEst_isSkewW2Infty_sum ω s hUconv hUb
  rw [← hKs] at hreg
  -- the size of `K`
  set D₁ := ∑ k ∈ Finset.Ioc l L, (3 : ℝ) ^ (-k) * H k with hD₁
  set D₂ := ∑ k ∈ Finset.Ioc l L, (3 : ℝ) ^ (-(2 * k)) * H k with hD₂
  have hD₁0 : 0 ≤ D₁ := Finset.sum_nonneg fun k _ ↦
    mul_nonneg (zpow_nonneg zero_le_three _) (hH0 k)
  have hD₂0 : 0 ≤ D₂ := Finset.sum_nonneg fun k _ ↦
    mul_nonneg (zpow_nonneg zero_le_three _) (hH0 k)
  have hder : ∀ y ∈ U,
      Algsuperdiff.Frozen.Section24.matrixDerivativeNorm (fderiv ℝ K y) ≤ D₁ ∧
        Algsuperdiff.Frozen.Section24.matrixSecondDerivativeNorm
          (fderiv ℝ (fderiv ℝ K) y) ≤ D₂ := by
    intro y hy
    have hb := fun k ↦ locEst_shell_bounds M.gamma k (ω k) hUb hy
    exact ⟨(hreg.2 y).1.trans ((Finset.sum_le_sum fun k _ ↦ (hb k).2.1).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hs fun k _ _ ↦
          mul_nonneg (zpow_nonneg zero_le_three _) (hH0 k))),
      (hreg.2 y).2.trans ((Finset.sum_le_sum fun k _ ↦ (hb k).2.2).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hs fun k _ _ ↦
          mul_nonneg (zpow_nonneg zero_le_three _) (hH0 k)))⟩
  set T := (sigmaBar M l)⁻¹ * ((3 : ℝ) ^ l * D₁ + (3 : ℝ) ^ (2 * l) * D₂) with hT
  have h3 : ∀ m : ℤ, (0 : ℝ) ≤ (3 : ℝ) ^ m := fun m ↦ zpow_nonneg zero_le_three _
  have hT0 : 0 ≤ T := mul_nonneg (inv_nonneg.2 hσ.le)
    (add_nonneg (mul_nonneg (h3 _) hD₁0) (mul_nonneg (h3 _) hD₂0))
  have hsize : skewSize (sigmaBar M l) l U K ≤ ENNReal.ofReal T := by
    have hUm : MeasurableSet U := by
      rw [hU, ← compare_rotCube_one]
      exact (rotCube_isDomain hR x l).1.measurableSet
    rw [hT, ENNReal.ofReal_mul (inv_nonneg.2 hσ.le),
      ENNReal.ofReal_add (mul_nonneg (h3 _) hD₁0) (mul_nonneg (h3 _) hD₂0),
      ENNReal.ofReal_mul (h3 _), ENNReal.ofReal_mul (h3 _), skewSize]
    refine mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl ?_) (mul_le_mul' le_rfl ?_))
    · exact essSup_le_of_ae_le _ (ae_restrict_of_forall_mem hUm fun y hy ↦
        ENNReal.ofReal_le_ofReal (hder y hy).1)
    · exact essSup_le_of_ae_le _ (ae_restrict_of_forall_mem hUm fun y hy ↦
        ENNReal.ofReal_le_ofReal (hder y hy).2)
  have hTB : T ≤ B := by
    set Msh : ℤ → ℝ := fun k ↦ (Root.shellSize M.gamma k U (ω k)).toReal with hMsh
    have hshell0 : 0 ≤ shellSum M.gamma Msh l L := Finset.sum_nonneg fun k _ ↦
      mul_nonneg (Real.rpow_nonneg zero_le_three _) ENNReal.toReal_nonneg
    have hsum : (3 : ℝ) ^ l * D₁ + (3 : ℝ) ^ (2 * l) * D₂ ≤
        2 * ((3 : ℝ) ^ (M.gamma * l) * shellSum M.gamma Msh l L) := by
      rw [hD₁, hD₂, shellSum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hlk := (Finset.mem_Ioc.1 hk).1
      have h1 : (3 : ℝ) ^ l * (3 : ℝ) ^ (-k) = (3 : ℝ) ^ (-(k - l)) := by
        rw [← zpow_add₀ (three_ne_zero' ℝ)]
        congr 1
        ring
      have h2 : (3 : ℝ) ^ (2 * l) * (3 : ℝ) ^ (-(2 * k)) ≤ (3 : ℝ) ^ (-(k - l)) := by
        rw [← zpow_add₀ (three_ne_zero' ℝ)]
        exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h4 : (3 : ℝ) ^ (-(k - l)) * H k =
          (3 : ℝ) ^ (M.gamma * l) * ((3 : ℝ) ^ (-(1 - M.gamma) * ((k : ℝ) - l)) * Msh k) := by
        simp only [hH, hMsh]
        rw [← Real.rpow_intCast, ← mul_assoc, ← mul_assoc, ← Real.rpow_add three_pos,
          ← Real.rpow_add three_pos]
        congr 2
        push_cast
        ring
      rw [← h4, two_mul ((3 : ℝ) ^ (-(k - l)) * H k)]
      refine add_le_add (le_of_eq ?_) ?_
      · rw [← mul_assoc, h1]
      · rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h2 (hH0 k)
    have h1 := (hroot M hcs hγ l l le_rfl).1
    change (sigmaBar M l)⁻¹ * _ ≤ _ at h1
    refine (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hσ.le)).trans ?_
    refine le_trans (le_of_eq (show _ = 2 * ((sigmaBar M l)⁻¹ * (3 : ℝ) ^ (M.gamma * l)) *
      shellSum M.gamma Msh l L by ring)) ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 zero_le_two)
      hshell0).trans_eq ?_
    change _ = 4 * (Real.sqrt cstar)⁻¹ * Real.sqrt M.gamma * shellSum M.gamma Msh l L
    ring
  have hB' : (skewSize (sigmaBar M l) l U K).toReal ≤ B :=
    (ENNReal.toReal_le_of_le_ofReal hT0 hsize).trans hTB
  -- the perturbation lemma
  have hfield : (fun y ↦ coeffField M.nu L ω y - volumeAverageMat U K) =
      fun y ↦ coeffField M.nu l ω y + (K y - volumeAverageMat U K) := by
    funext y
    rw [TwoLevel.coeffField_eq_add_shellBand M.nu ω l L y, add_sub_assoc]
  have hEa := coeffField_isUniformlyElliptic M.nu_pos l ω hUb
  have hHskew : matTranspose (-volumeAverageMat U K) = - -volumeAverageMat U K := by
    funext i j
    change -(volumeAverageMat U K j i) = - -(volumeAverageMat U K i j)
    have h : ∀ y, K y j i = -K y i j := fun y ↦
      congrFun (congrFun (TwoLevel.matTranspose_shellBand ω l L y) i) j
    simp only [volumeAverageMat, volumeAverage, h, integral_neg, mul_neg]
  have hEb : IsUniformlyElliptic U
      (fun y ↦ coeffField M.nu l ω y + (K y - volumeAverageMat U K)) := by
    have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hUb.measure_lt_top.ne
    rw [← hfield]
    simpa only [sub_eq_add_neg] using IsUniformlyElliptic.add_constant_skew
      (coeffField_isUniformlyElliptic M.nu_pos L ω hUb) hHskew
  have h := hpert x l (1 / 64) (sigmaBar M l) (by norm_num) (by norm_num) hσ
    (coeffField M.nu l ω).toFun K hEa hreg.1 hEb
  have heq : TwoLevel.cubeError M (1 / 64) x l L ω = homogErrorS (1 / 64) 1 x l
      (fun y ↦ coeffField M.nu l ω y + (K y - volumeAverageMat U K)) (sigmaBar M l) := by
    rw [← hfield]
    simp only [TwoLevel.cubeError, ite_eq_left hl, min_eq_left hl, hK, hU]
  rw [heq]
  refine h.trans ?_
  have hE0 : 0 ≤ E := homogErrorS_nonneg (by norm_num) ..
  have hB0 : 0 ≤ (skewSize (sigmaBar M l) l U K).toReal := ENNReal.toReal_nonneg
  rw [show Cp * (1 / 64 : ℝ)⁻¹ = Cp * 64 by norm_num]
  change Cp * 64 * (1 + E + (skewSize (sigmaBar M l) l U K).toReal) ^ 2 *
    (E + (skewSize (sigmaBar M l) l U K).toReal) ≤ _
  exact locEst_cubic_mono (mul_nonneg hCp.le (by norm_num)) hE0 hB0 hB'

/-- Hölder's inequality for `(1 + E + B)² (E + B)` on a probability space. -/
private theorem locEst_eLpNorm_cubic_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E B : Ω → ℝ} (hE : AEStronglyMeasurable E μ)
    (hB : AEStronglyMeasurable B μ) {q a : ℝ} (hq : 1 ≤ q) (ha1 : a ≤ 1)
    {A : ℝ} (hA : 0 ≤ A)
    (hsum : eLpNorm E (ENNReal.ofReal (4 * q)) μ + eLpNorm B (ENNReal.ofReal (4 * q)) μ ≤
      ENNReal.ofReal (A * a)) :
    eLpNorm (fun ω ↦ (1 + E ω + B ω) ^ 2 * (E ω + B ω)) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal ((1 + A) ^ 2 * A * a) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have h4 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (4 * q) := by
    rw [ENNReal.one_le_ofReal]
    linarith only [hq]
  have htriple : ∀ r : ℝ, 0 < r →
      ENNReal.HolderTriple (ENNReal.ofReal (2 * r)) (ENNReal.ofReal (2 * r))
        (ENNReal.ofReal r) := fun r hr ↦ ⟨by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← add_mul,
      ENNReal.inv_two_add_inv_two, one_mul]⟩
  set g : Ω → ℝ := fun ω ↦ E ω + B ω with hg
  set h : Ω → ℝ := fun ω ↦ 1 + E ω + B ω with hh
  have hgm : AEStronglyMeasurable g μ := hE.add hB
  have hhm : AEStronglyMeasurable h μ := (aestronglyMeasurable_const.add hE).add hB
  have hg4 : eLpNorm g (ENNReal.ofReal (4 * q)) μ ≤ ENNReal.ofReal (A * a) :=
    (eLpNorm_add_le h4).trans hsum
  have hh4 : eLpNorm h (ENNReal.ofReal (4 * q)) μ ≤ ENNReal.ofReal (1 + A) := by
    have he : h = (fun _ ↦ (1 : ℝ)) + g := funext fun ω ↦ add_assoc 1 (E ω) (B ω)
    rw [he]
    refine (eLpNorm_add_le h4).trans ?_
    rw [eLpNorm_const _ (zero_lt_one.trans_le h4).ne' (IsProbabilityMeasure.ne_zero μ),
      measure_univ, ENNReal.one_rpow, mul_one, enorm_one, ENNReal.ofReal_add zero_le_one hA,
      ENNReal.ofReal_one]
    exact add_le_add le_rfl (hg4.trans (ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_right hA ha1)))
  have hg2 : eLpNorm g (ENNReal.ofReal (2 * q)) μ ≤ ENNReal.ofReal (A * a) :=
    (eLpNorm_le_eLpNorm_of_exponent_le
      (ENNReal.ofReal_le_ofReal (by linarith only [hq0]))).trans hg4
  have hhh : eLpNorm (h • h) (ENNReal.ofReal (2 * q)) μ ≤ ENNReal.ofReal ((1 + A) ^ 2) := by
    have := htriple (2 * q) (by positivity)
    rw [show 2 * (2 * q) = 4 * q by ring] at this
    refine (eLpNorm_smul_le_mul_eLpNorm (p := ENNReal.ofReal (4 * q))
      (q := ENNReal.ofReal (4 * q)) hhm hhm).trans ?_
    rw [sq, ENNReal.ofReal_mul (show 0 ≤ 1 + A by positivity)]
    exact mul_le_mul' hh4 hh4
  have := htriple q hq0
  have heq : (fun ω ↦ (1 + E ω + B ω) ^ 2 * (E ω + B ω)) = (h • h) • g := by
    funext ω
    exact congrArg (· * g ω) (sq (h ω))
  rw [heq]
  refine (eLpNorm_smul_le_mul_eLpNorm (p := ENNReal.ofReal (2 * q))
    (q := ENNReal.ofReal (2 * q)) (hhm.smul hhm) hgm).trans ?_
  rw [mul_assoc, ENNReal.ofReal_mul (sq_nonneg _)]
  exact mul_le_mul' hhh hg2

/-- **`(e.loc.moments)`** (`12:309-311`): for a cube `Q = x + □_l`, `L'' ≥ l` and
`1 ≤ q ≤ (Cγ)^{-1}`, `‖ℰ_{1/64}(Q; L'')‖_{L^q} ≤ C √(qγ)`. -/
theorem exists_eLpNorm_cubeError_le (d : ℕ) [NeZero d] {cstar : ℝ} (hc : 0 < cstar) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
        ∀ (x : Vec d) (l L'' : ℤ), l ≤ L'' → ∀ q : ℝ, 1 ≤ q → q ≤ (C * γ)⁻¹ →
          eLpNorm (TwoLevel.cubeError M (1 / 64) x l L'') (ENNReal.ofReal q) M.P.toMeasure ≤
            ENNReal.ofReal (C * Real.sqrt (q * γ)) := by
  by_cases hd : 2 ≤ d
  swap
  · exact ⟨1, 1, le_rfl, one_pos, fun _ M ↦ absurd M.shellPrefix.dimension hd⟩
  obtain ⟨Cp, γp, hCp, hγp, hpoint⟩ := locEst_cubeError_le d hd hc
  obtain ⟨Ch, γh, hCh, hγh, hhom⟩ := Prelim.homogErrorS_tail_and_moment d cstar hc
  obtain ⟨Cs, hCs, hshell⟩ := Root.eLpNorm_shellSize_le
  set A : ℝ := 128 * Ch + 12 * (Real.sqrt cstar)⁻¹ * Cs with hA
  have hA0 : 0 ≤ A := by positivity
  set C : ℝ := max (max 1 (4 * Ch)) (Cp * ((1 + A) ^ 2 * A)) with hCdef
  have hC1 : 1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨C, min (min γp γh) (1 / 512), hC1,
    lt_min (lt_min hγp hγh.1) (by norm_num), fun γ M hM hrot hγ x l L hl q hq hqC ↦ ?_⟩
  have hhom' := hhom γ M hM hrot (hγ.trans ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨rfl, hcs, -⟩ := hM
  have hγ0 : 0 < M.gamma := M.shellPrefix.gamma_pos
  have hγ512 : M.gamma ≤ 1 / 512 := hγ.trans (min_le_right _ _)
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have h4q : (1 : ℝ) ≤ 4 * q := by linarith only [hq]
  set a := Real.sqrt (q * M.gamma) with ha
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha1 : a ≤ 1 := by
    rw [ha, Real.sqrt_le_one]
    have h := mul_le_mul_of_nonneg_right hqC (mul_nonneg (zero_le_one.trans hC1) hγ0.le)
    rw [inv_mul_cancel₀ (mul_pos (zero_lt_one.trans_le hC1) hγ0).ne'] at h
    exact (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hγ0.le hC1) hq0.le).trans h
  have hR : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  set E : (ℤ → ShellField d) → ℝ := fun ω ↦
    homogErrorS (1 / 64) 1 x l (coeffField M.nu l ω).toFun (sigmaBar M l) with hE
  set Msh : ℤ → (ℤ → ShellField d) → ℝ := fun k ω ↦
    (Root.shellSize M.gamma k (cube x l) (ω k)).toReal with hMsh
  set b : ℝ := 4 * (Real.sqrt cstar)⁻¹ * Real.sqrt M.gamma with hb
  have hb0 : 0 ≤ b := by positivity
  set B : (ℤ → ShellField d) → ℝ := fun ω ↦ b * shellSum M.gamma (fun k ↦ Msh k ω) l L with hB
  have hEm : Measurable E := by
    refine measurable_homogErrorS_of M.nu_pos hR x l
      (fun ω i j ↦ (continuous_coeffField M.nu l ω).matrix_elem i j)
      (coeffField_add_swap M.nu l) (fun _ _ _ y _ i j ↦ ?_)
      (fun ω ↦ coeffField_isUniformlyElliptic M.nu_pos l ω (rotCube_isDomain hR x l).2.1)
      (by norm_num) (Annealed.sigmaBar M l).2
    exact (measurable_apply_entry y i j).comp (measurable_coeffField M.nu l)
  have hMm : ∀ k, Measurable (Msh k) := fun k ↦
    ((Root.measurable_shellSize _ _ _).comp (measurable_pi_apply k)).ennreal_toReal
  -- the moment of the error at the matching cutoff
  have hEq : eLpNorm E (ENNReal.ofReal (4 * q)) M.P.toMeasure ≤
      ENNReal.ofReal (128 * Ch * a) := by
    have hrange : 4 * q ≤ (Ch * M.gamma)⁻¹ := by
      have hCh0 : 0 < Ch := zero_lt_one.trans_le hCh
      have h4C : 4 * Ch ≤ C := (le_max_right _ _).trans (le_max_left _ _)
      have h := hqC.trans (inv_anti₀ (mul_pos (mul_pos four_pos hCh0) hγ0)
        (mul_le_mul_of_nonneg_right h4C hγ0.le))
      rw [mul_assoc, mul_inv] at h
      linarith only [h]
    have hs : (1 / 64 : ℝ) ∈ Set.Icc (8 * M.gamma) 1 :=
      ⟨by linarith only [hγ512], by norm_num⟩
    have h := (hhom' l (1 / 64) hs 1 hR x).2 (4 * q) h4q hrange
    have hbound : Ch * (1 / 64 : ℝ)⁻¹ * Real.sqrt (4 * q * M.gamma) = 128 * Ch * a := by
      rw [mul_assoc 4, Real.sqrt_mul zero_le_four, show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two], ← ha]
      ring
    rw [hbound] at h
    have h40 : (0 : ℝ) < 4 * q := by positivity
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 h40).ne'
      ENNReal.ofReal_ne_top hEm.aestronglyMeasurable, ENNReal.toReal_ofReal h40.le, one_div,
      ENNReal.rpow_inv_le_iff h40]
    refine le_trans (le_of_eq (lintegral_congr fun ω ↦ ?_)) h
    rw [Real.enorm_of_nonneg (show 0 ≤ E ω from homogErrorS_nonneg (by norm_num) ..)]
    rfl
  -- the moment of the size of `K`
  have hBq : eLpNorm B (ENNReal.ofReal (4 * q)) M.P.toMeasure ≤
      ENNReal.ofReal (12 * (Real.sqrt cstar)⁻¹ * Cs * a) := by
    have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (4 * q) := ENNReal.one_le_ofReal.2 h4q
    set c : ℤ → ℝ := fun k ↦ (3 : ℝ) ^ (-(1 - M.gamma) * ((k : ℝ) - l)) with hcdef
    have hc0 : ∀ k, 0 ≤ c k := fun k ↦ Real.rpow_nonneg zero_le_three _
    have hM : ∀ k ∈ Finset.Ioc l L, eLpNorm (Msh k) (ENNReal.ofReal (4 * q)) M.P.toMeasure ≤
        ENNReal.ofReal (Cs * (3 * Real.sqrt q)) := by
      intro k hk
      have hcover : cube x l ⊆ ⋃ _i : Fin 1, closure (cube x k) := by
        refine Set.Subset.trans ?_ (Set.subset_iUnion _ (0 : Fin 1))
        refine Set.Subset.trans ?_ subset_closure
        refine Set.vadd_set_mono fun y hy ↦ ?_
        rw [mem_openCubeSet_originCube_iff] at hy ⊢
        intro i
        have h3 : (3 : ℝ) ^ l ≤ 3 ^ k :=
          zpow_le_zpow_right₀ (by norm_num) (Finset.mem_Ioc.1 hk).1.le
        constructor <;> linarith only [(hy i).1, (hy i).2, h3]
      have h := hshell d M k (cube x l) 1 (fun _ ↦ x) hcover (4 * q) h4q
      refine (eLpNorm_mono_enorm (hMm k).aestronglyMeasurable fun ω ↦ ?_).trans
        (h.trans (ENNReal.ofReal_le_ofReal ?_))
      · rw [Real.enorm_of_nonneg (show 0 ≤ Msh k ω from ENNReal.toReal_nonneg), enorm_eq_self]
        exact ENNReal.ofReal_toReal_le
      · refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hCs)
        have h1 : Real.sqrt (4 * q) = 2 * Real.sqrt q := by
          rw [Real.sqrt_mul zero_le_four, show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
        have h2 : Real.sqrt (Real.log (1 + ((1 : ℕ) : ℝ))) ≤ Real.sqrt q := by
          refine Real.sqrt_le_sqrt (le_trans ?_ hq)
          rw [Nat.cast_one]
          exact (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
        linarith only [h1, h2]
    have hBsum : B = b • ∑ k ∈ Finset.Ioc l L, c k • Msh k := by
      funext ω
      simp only [hB, shellSum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hcdef]
    rw [hBsum, eLpNorm_const_smul, Real.enorm_of_nonneg hb0]
    have hsum : eLpNorm (∑ k ∈ Finset.Ioc l L, c k • Msh k) (ENNReal.ofReal (4 * q))
        M.P.toMeasure ≤ ENNReal.ofReal (Cs * (3 * Real.sqrt q)) := by
      refine (eLpNorm_sum_le hp1).trans ?_
      have hterm : ∀ k ∈ Finset.Ioc l L,
          eLpNorm (c k • Msh k) (ENNReal.ofReal (4 * q)) M.P.toMeasure ≤
            ENNReal.ofReal (c k) * ENNReal.ofReal (Cs * (3 * Real.sqrt q)) := fun k hk ↦ by
        rw [eLpNorm_const_smul, Real.enorm_of_nonneg (hc0 k)]
        exact mul_le_mul' le_rfl (hM k hk)
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hc0 k]
      refine (mul_le_mul' (ENNReal.ofReal_le_ofReal
        (locEst_sum_discount_le (hγ512.trans (by norm_num)) l L)) le_rfl).trans_eq ?_
      rw [ENNReal.ofReal_one, one_mul]
    refine (mul_le_mul' le_rfl hsum).trans_eq ?_
    rw [← ENNReal.ofReal_mul hb0]
    congr 1
    rw [hb, ha, Real.sqrt_mul hq0.le]
    ring
  have hBm : Measurable B :=
    (Finset.measurable_sum _ fun k _ ↦ (hMm k).const_mul _).const_mul _
  have hcubic := locEst_eLpNorm_cubic_le (μ := M.P.toMeasure) hEm.aestronglyMeasurable
    hBm.aestronglyMeasurable hq ha1 hA0 (by
      refine (add_le_add hEq hBq).trans_eq ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), hA, add_mul])
  have hpt : ∀ ω, ‖TwoLevel.cubeError M (1 / 64) x l L ω‖ ≤
      Cp * ‖(1 + E ω + B ω) ^ 2 * (E ω + B ω)‖ := by
    intro ω
    have h := hpoint M hcs (hγ.trans ((min_le_left _ _).trans (min_le_left _ _))) x l L hl ω
    have h0 : 0 ≤ TwoLevel.cubeError M (1 / 64) x l L ω := homogErrorS_nonneg (by norm_num) ..
    rw [Real.norm_of_nonneg h0, Real.norm_eq_abs]
    exact h.trans ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hCp))
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (locEst_measurable_cubeError M x hl).aestronglyMeasurable (Filter.Eventually.of_forall hpt)
    _).trans ((mul_le_mul' le_rfl hcubic).trans ?_)
  rw [← ENNReal.ofReal_mul hCp]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) ha0

end AnomalousScaling.LocalStability
