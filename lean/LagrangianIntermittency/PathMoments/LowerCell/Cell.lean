module

public import LagrangianIntermittency.PathMoments.LowerCell.Theta
public import IntermittentField.Frozen.Defs.cubeError
public import IntermittentField.Frozen.Defs.cubeMatrix
public import LagrangianIntermittency.Frozen.Defs.dissipation
public import AnomalousScaling.Frozen.Defs.latticePt

import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.Defs.Box
import IntermittentField.Inviscid.Cell.Cover
import IntermittentField.Inviscid.Cells.Structure
import IntermittentField.Exponents.Dimension.Cells
import LagrangianIntermittency.Cubes.Equipartition.Local
import LagrangianIntermittency.Frozen.sigmaBar_mul_mean_grad_sq_le
import LagrangianIntermittency.Peclet.Lower.Moment
import LagrangianIntermittency.Process.Duality.Occupation
import SpontaneousStochasticity.Tight.DiscountedExit

/-! # The lower bound, Step 2: one cell (`sections/09:58-65`)

For a cell `Q = y + □_n` and `Q_{n+1} = y + □_{n+1}`, the occupation duality bounds the average of
`𝒜` over `Q_{n+1}` from below by `3^{−d} t D_Q[ξ]`, as soon as the particle of the reversed field
started in `Q` stays in `Q_{n+1}` up to the time `t` with probability at least `1/2`. With the exit
bound at `t_Q = τ_n/(C̄ Ξ)` and Lemma 4.1(a) this is (e.mp.cell). -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal

namespace LagrangianIntermittency.PathMoments

variable {d : ℕ}

/-- The weight `W_Q = Ξ (1 + √2 ℰ(Q) + 2 ℰ(Q)²)` of (e.mp.cell), `Q = y + □_n`, with `Ξ` standing for
`Ξ_{n+1}(y)`. -/
@[expose] noncomputable def ljlowA_weight (M : ABKModel d) (m n : ℤ) (y : Fin d → ℤ) (Ξ : ℝ)
    (ω : ℤ → ShellField d) : ℝ :=
  Ξ * (1 + Real.sqrt 2 * cubeError M m (latticePt n y) n (1 / 8) ω +
    2 * cubeError M m (latticePt n y) n (1 / 8) ω ^ 2)

/-- `Q_{n+1} = y + □_{n+1}` lies in `□_m` for a cell `Q = y + □_n` of `□_{m−2}`. -/
theorem ljlowA_cube_succ_subset {n m : ℤ} (hnm : n + 2 ≤ m) {y : Fin d → ℤ}
    (hy : y ∈ cellIndex d n (m - 2)) :
    cube (latticePt n y) (n + 1) ⊆ cube (0 : Vec d) m := by
  rw [ivcells_mem_cellIndex, Dimension.cube_eq_ball, mem_ball_zero_iff] at hy
  rw [Dimension.cube_eq_ball, Dimension.cube_eq_ball]
  refine Metric.ball_subset_ball' ?_
  rw [dist_zero_right]
  have h1 : (3 : ℝ) ^ (n + 1) ≤ 3 ^ (m - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h2 : (3 : ℝ) ^ (m - 1) = 3 * 3 ^ (m - 2) := by
    rw [show m - 1 = (m - 2) + 1 by ring, zpow_add_one₀ (by norm_num)]
    ring
  have h3 : (3 : ℝ) ^ m = 9 * 3 ^ (m - 2) := by
    rw [show m = (m - 2) + 2 by ring, zpow_add₀ (by norm_num)]
    norm_num
    ring
  have h4 : (0 : ℝ) < 3 ^ (m - 2) := by positivity
  linarith

/-- Lemma 4.1(a) on a cell: `σ̄_n |𝔹_Q ξ|² ≤ (1 + √2 ℰ(Q) + 2 ℰ(Q)²) D_Q[ξ]`. -/
private theorem ljlowA_sigmaBar_mul_le (M : ABKModel d) (hd : 2 ≤ d) {γ cstar : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hM : IsShellModel M γ cstar)
    (hRot : IsRotationInvariant M) {n m : ℤ} (hnm : n + 2 ≤ m) {y : Fin d → ℤ}
    (hy : y ∈ cellIndex d n (m - 2)) (ω : ℤ → ShellField d) (ξ : Vec d) :
    haveI := neZero_of_model M
    sigmaBar M n * Book.Ch02.vecNorm
        (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) ξ) ^ 2 ≤
      ljlowA_weight M m n y 1 ω * dissipation M m (cube (latticePt n y) n) ξ ω := by
  have := neZero_of_model M
  have hsub : cube (latticePt n y) n ⊆ cube (0 : Vec d) m :=
    (compare_cube_mono _ (by omega : n ≤ n + 1)).trans (ljlowA_cube_succ_subset hnm hy)
  obtain ⟨u, hu, hug⟩ := liequi_localSolution M.nu_pos m n (latticePt n y) hsub ω ξ
  have h := sigmaBar_mul_mean_grad_sq_le d hd cstar hcstar γ M hM hRot m (latticePt n y) n
    (by omega) ω u hu
  have hvec : volumeAverageVec (cube (latticePt n y) n) u.grad =
      matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) ξ := by
    rw [Peclet.lipec_cubeMatrix_mulVec M.nu_pos hnm y hy ω ξ]
    funext i
    exact congrArg _ (integral_congr_ae (hug.mono fun x hx ↦ by rw [hx]))
  have hdis : M.nu * volumeAverage (cube (latticePt n y) n) (fun x ↦ vecNormSq (u.grad x)) =
      dissipation M m (cube (latticePt n y) n) ξ ω := by
    have : (fun x ↦ vecNormSq (u.grad x)) =ᵐ[volume.restrict (cube (latticePt n y) n)]
        fun x ↦ vecNormSq (solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
          (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0 x) :=
      hug.mono fun x hx ↦ congrArg vecNormSq hx
    unfold dissipation volumeAverage
    rw [integral_congr_ae this, integral_const_mul]
    ring
  rw [hvec, hdis] at h
  rw [Homogenization.Book.Ch02.vecNorm_sq_eq_vecNormSq]
  unfold ljlowA_weight
  rw [one_mul]
  exact h

/-- **The occupation bound** behind (e.mp.cell) (`sections/09:63`): if the particle of the reversed
field `−ω` started in `Q = y + □_n` leaves `Q_{n+1}` before `t ≤ τ_n` with probability at most
`1/2`, then `3^{−d} t D_Q[ξ] ≤ ⨍_{Q_{n+1}} 𝒜`. -/
theorem ljlowA_cell_of_exit (M : ABKModel d) (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    {n m : ℤ} (hnm : n + 2 ≤ m) {y : Fin d → ℤ} (hy : y ∈ cellIndex d n (m - 2))
    {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ) (ξ : Vec d) {t : ℝ} (ht : 0 < t)
    (htn : t ≤ diffusiveTime M n)
    (hexit : ∀ x ∈ cube (latticePt n y) n,
      (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m (ShellField.negateSequence ω) x).toMeasure
          {p | ContinuousPath.exitTime (cube (latticePt n y) (n + 1)) p ≤ ENNReal.ofReal t} ≤
        ENNReal.ofReal (1 / 2)) :
    ENNReal.ofReal (t * dissipation M m (cube (latticePt n y) n) ξ ω / 3 ^ d) ≤
      (volume (cube (latticePt n y) (n + 1)))⁻¹ *
        ∫⁻ x in cube (latticePt n y) (n + 1), ljlowA_meanDissipation M hd hγ m n ξ ω x := by
  have : NeZero d := ⟨by omega⟩
  set U : Set (Vec d) := cube 0 m with hU
  set Q : Set (Vec d) := cube (latticePt n y) n with hQdef
  set Q' : Set (Vec d) := cube (latticePt n y) (n + 1) with hQ'def
  set g : Vec d → Vec d := solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
    (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0 with hg
  have hQ'U : Q' ⊆ U := ljlowA_cube_succ_subset hnm hy
  have hQQ' : Q ⊆ Q' := compare_cube_mono _ (by omega)
  have hQU : Q ⊆ U := hQQ'.trans hQ'U
  have hQ'o : IsOpen Q' := (cube_isDomain (latticePt n y) (n + 1)).1
  have hQ'm : MeasurableSet Q' := hQ'o.measurableSet
  have hQm : MeasurableSet Q := (cube_isDomain (latticePt n y) n).1.measurableSet
  have hgm : Measurable g := measurable_const.add (Lp.stronglyMeasurable _).measurable
  set φ : Vec d → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (2 * M.nu * vecNormSq (g x)) with hφ
  have hφm : Measurable φ := by
    refine (measurable_const.mul ?_).ennreal_ofReal
    unfold vecNormSq vecDot
    exact Finset.measurable_sum _ fun i _ ↦
      ((measurable_pi_apply i).comp hgm).mul ((measurable_pi_apply i).comp hgm)
  have hψm : Measurable (Q'.indicator (1 : Vec d → ℝ≥0∞)) := measurable_const.indicator hQ'm
  have hdual := Process.ljdual_occupation hd hγ M m hω 0 (show (0 : ℝ) < 3 ^ m by positivity)
    φ (Q'.indicator 1) hφm hψm (diffusiveTime M n).toNNReal
  simp only [← IntermittentField.ivcell_cube_eq_openCube, ← hU] at hdual
  have hlhs : ∫⁻ x in Q', ljlowA_meanDissipation M hd hγ m n ξ ω x =
      ∫⁻ x in U, φ x * ∫⁻ p, (∫⁻ s in Set.Ico (0 : ℝ)
          (stoppedTime U (diffusiveTime M n).toNNReal p), Q'.indicator 1 (p s.toNNReal))
        ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m (ShellField.negateSequence ω) x).toMeasure := by
    rw [← hdual]
    have e : ∀ x, Q'.indicator (1 : Vec d → ℝ≥0∞) x * (∫⁻ p, (∫⁻ s in Set.Ico (0 : ℝ)
          (stoppedTime U (diffusiveTime M n).toNNReal p), φ (p s.toNNReal))
          ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure) =
        Q'.indicator (ljlowA_meanDissipation M hd hγ m n ξ ω) x := fun x ↦ by
      by_cases hx : x ∈ Q'
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Pi.one_apply, one_mul]
        rfl
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]
    simp only [e]
    rw [setLIntegral_indicator hQ'm, Set.inter_eq_left.2 hQ'U]
  -- the occupation time of `Q_{n+1}` from a point of `Q`
  have hocc : ∀ x ∈ Q, ENNReal.ofReal (t / 2) ≤ ∫⁻ p, (∫⁻ s in Set.Ico (0 : ℝ)
        (stoppedTime U (diffusiveTime M n).toNNReal p), Q'.indicator 1 (p s.toNNReal))
      ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m (ShellField.negateSequence ω) x).toMeasure := by
    intro x hx
    set μ := (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m (ShellField.negateSequence ω) x).toMeasure
      with hμ
    set E : Set (ContinuousPath (Vec d)) :=
      {p | ContinuousPath.exitTime Q' p ≤ ENNReal.ofReal t} with hE
    have hEm : MeasurableSet E :=
      measurableSet_le (ContinuousPath.measurable_exitTime Q' hQ'o) measurable_const
    have hEc : ENNReal.ofReal (1 / 2) ≤ μ Eᶜ := by
      rw [prob_compl_eq_one_sub hEm]
      refine ENNReal.le_sub_of_add_le_left (measure_ne_top μ E)
        ((add_le_add (hexit x hx) le_rfl).trans_eq ?_)
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), add_halves, ENNReal.ofReal_one]
    have hpath : ∀ p ∈ Eᶜ, ENNReal.ofReal t ≤ ∫⁻ s in Set.Ico (0 : ℝ)
        (stoppedTime U (diffusiveTime M n).toNNReal p), Q'.indicator 1 (p s.toNNReal) := by
      intro p hp
      have hT : ENNReal.ofReal t < ContinuousPath.exitTime Q' p := not_le.1 hp
      have hTU : ContinuousPath.exitTime Q' p ≤ ContinuousPath.exitTime U p :=
        le_sInf fun _ ⟨u, hu, hmem⟩ ↦ hu ▸ ContinuousPath.exitTime_le_of_notMem Q' p u
          fun h ↦ hmem (hQ'U h)
      have hin : ∀ s ∈ Set.Ico (0 : ℝ) t,
          s < stoppedTime U (diffusiveTime M n).toNNReal p ∧
            Q'.indicator (1 : Vec d → ℝ≥0∞) (p s.toNNReal) = 1 := by
        intro s hs
        have hsT : (s.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime Q' p :=
          lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs.2.le) hT
        refine ⟨(Real.toNNReal_lt_iff_lt_coe hs.1).1 ?_, ?_⟩
        · rw [← ENNReal.coe_lt_coe]
          unfold stoppedTime
          rw [ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))]
          exact lt_min (ENNReal.coe_lt_coe.2 ((Real.toNNReal_lt_toNNReal_iff
            (ht.trans_le htn)).2 (hs.2.trans_le htn))) (hsT.trans_le hTU)
        · rw [Set.indicator_of_mem (ContinuousPath.mem_of_lt_exitTime Q' p _ hsT), Pi.one_apply]
      calc ENNReal.ofReal t = ∫⁻ _ in Set.Ico (0 : ℝ) t, 1 := by
            rw [setLIntegral_one, Real.volume_Ico, sub_zero]
        _ = ∫⁻ s in Set.Ico (0 : ℝ) t, Q'.indicator 1 (p s.toNNReal) :=
            setLIntegral_congr_fun measurableSet_Ico fun s hs ↦ (hin s hs).2.symm
        _ ≤ _ := lintegral_mono_set (show Set.Ico (0 : ℝ) t ⊆
              Set.Ico (0 : ℝ) (stoppedTime U (diffusiveTime M n).toNNReal p : ℝ) from
            fun s hs ↦ ⟨hs.1, (hin s hs).1⟩)
    calc ENNReal.ofReal (t / 2) = ENNReal.ofReal t * ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_mul ht.le, mul_one_div]
      _ ≤ ENNReal.ofReal t * μ Eᶜ := mul_le_mul_right hEc _
      _ = ∫⁻ _ in Eᶜ, ENNReal.ofReal t ∂μ := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ p in Eᶜ, _ ∂μ := setLIntegral_mono' hEm.compl hpath
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have hmain : (∫⁻ x in Q, φ x) * ENNReal.ofReal (t / 2) ≤
      ∫⁻ x in Q', ljlowA_meanDissipation M hd hγ m n ξ ω x := by
    rw [hlhs, ← lintegral_mul_const _ hφm]
    exact (setLIntegral_mono' hQm fun x hx ↦ mul_le_mul_right (hocc x hx) _).trans
      (lintegral_mono_set hQU)
  -- the integral of `2ν|∇u|²` over `Q`
  have hint : IntegrableOn (fun x ↦ vecNormSq (g x)) Q := by
    have : IsFiniteMeasure (volume.restrict U) :=
      isFiniteMeasure_restrict.2 (cube_isDomain 0 m).2.1.measure_lt_top.ne
    have h2 : MemLp g 2 (volume.restrict U) := (memLp_const ξ).add (Lp.memLp _)
    refine IntegrableOn.mono_set ?_ hQU
    unfold vecNormSq vecDot
    refine integrable_finsetSum _ fun i _ ↦ ?_
    simpa only [sq] using ((memLp_pi_iff.1 h2) i).integrable_sq
  have hQvol : (volume Q).toReal = ((3 : ℝ) ^ n) ^ d := TwoLevel.chain_volume_cube _ _
  have hQ'vol : (volume Q').toReal = ((3 : ℝ) ^ n) ^ d * 3 ^ d := by
    rw [TwoLevel.chain_volume_cube, zpow_add_one₀ (by norm_num), mul_pow]
  have hv : (0 : ℝ) < ((3 : ℝ) ^ n) ^ d := by positivity
  have hD : (volume Q).toReal * dissipation M m Q ξ ω = M.nu * ∫ x in Q, vecNormSq (g x) := by
    unfold dissipation volumeAverage
    rw [integral_const_mul, ← mul_assoc, mul_inv_cancel₀ (hQvol ▸ hv.ne'), one_mul]
  have hφQ : ∫⁻ x in Q, φ x = ENNReal.ofReal (2 * ((volume Q).toReal * dissipation M m Q ξ ω)) := by
    rw [hD, ← mul_assoc, ← integral_const_mul]
    exact (ofReal_integral_eq_lintegral_ofReal (hint.const_mul _) (ae_of_all _ fun x ↦
      mul_nonneg (mul_nonneg two_pos.le M.nu_pos.le) (vecNormSq_nonneg _))).symm
  have hQ'top : volume Q' ≠ ⊤ := (cube_isDomain (latticePt n y) (n + 1)).2.1.measure_lt_top.ne
  have hDnn : 0 ≤ dissipation M m Q ξ ω := by
    unfold dissipation volumeAverage
    exact mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
      (integral_nonneg fun x ↦ mul_nonneg M.nu_pos.le (vecNormSq_nonneg _))
  rw [hφQ, ← ENNReal.ofReal_mul (mul_nonneg two_pos.le
    (mul_nonneg ENNReal.toReal_nonneg hDnn))] at hmain
  rw [← ENNReal.ofReal_toReal hQ'top, hQ'vol,
    ← ENNReal.ofReal_inv_of_pos (mul_pos hv (by positivity))]
  refine le_trans ?_ (mul_le_mul_right hmain _)
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 (mul_nonneg hv.le (by positivity))), hQvol]
  refine le_of_eq (congrArg _ ?_)
  field_simp

/-- **(e.mp.cell)** (`sections/09:60-65`): for `ω ∈ Ω_♮`, a cell `Q = y + □_n` of `□_{m−2}` and a
number `Ξ ≥ 1` for which the exit bound of Proposition 4.5(b) holds for `−ω` at `i = n + 1`,
`z = y`, `3^{2n} |𝔹_Q ξ|² / (3^d C̄ W_Q) ≤ ⨍_{Q_{n+1}} 𝒜` with `C̄ = max(C_ex, c_ex^{−1})`. -/
theorem ljlowA_cell (M : ABKModel d) (hd : 2 ≤ d) {γ cstar : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hM : IsShellModel M γ cstar)
    (hRot : IsRotationInvariant M) {n m : ℤ} (hnm : n + 2 ≤ m) {y : Fin d → ℤ}
    (hy : y ∈ cellIndex d n (m - 2)) {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ) (ξ : Vec d)
    {Cex cex Ξ : ℝ} (hCex : 1 ≤ Cex) (hcex : 0 < cex) (hΞ : 1 ≤ Ξ)
    (hexit : ∀ t : ℝ, 0 < t → t ≤ diffusiveTime M n → Cex * Ξ * t ≤ 9 * diffusiveTime M n →
      ∀ x ∈ cube (latticePt n y) n,
        (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m (ShellField.negateSequence ω) x).toMeasure
            {p | ContinuousPath.exitTime (cube (latticePt n y) (n + 1)) p ≤ ENNReal.ofReal t} ≤
          ENNReal.ofReal (Real.exp (-(cex * (9 * diffusiveTime M n / t))))) :
    haveI := neZero_of_model M
    ENNReal.ofReal ((3 : ℝ) ^ (2 * n) / (3 ^ d * max Cex cex⁻¹) *
        (Book.Ch02.vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) ξ) ^ 2 /
          ljlowA_weight M m n y Ξ ω)) ≤
      (volume (cube (latticePt n y) (n + 1)))⁻¹ *
        ∫⁻ x in cube (latticePt n y) (n + 1), ljlowA_meanDissipation M hd hγ m n ξ ω x := by
  have := neZero_of_model M
  set τ := diffusiveTime M n with hτdef
  set C := max Cex cex⁻¹ with hCdef
  have hC1 : 1 ≤ C := hCex.trans (le_max_left _ _)
  have hC0 : 0 < C := one_pos.trans_le hC1
  have hΞ0 : 0 < Ξ := one_pos.trans_le hΞ
  have hσ : 0 < sigmaBar M n := (Annealed.sigmaBar M n).2
  have hτ : 0 < τ := div_pos (by positivity) hσ
  have hCΞ : 1 ≤ C * Ξ := one_le_mul_of_one_le_of_one_le hC1 hΞ
  set t := τ / (C * Ξ) with htdef
  have ht : 0 < t := div_pos hτ (mul_pos hC0 hΞ0)
  have htτ : t ≤ τ := div_le_self hτ.le hCΞ
  have h9 : Cex * Ξ * t ≤ 9 * τ := by
    have h1 : Cex * Ξ * t ≤ C * Ξ * t := by
      gcongr
      exact le_max_left _ _
    have h2 : C * Ξ * t = τ := by
      rw [htdef]
      field_simp
    linarith
  have hhalf : Real.exp (-(cex * (9 * τ / t))) ≤ 1 / 2 := by
    have h1 : 1 ≤ cex * C := by
      have := mul_le_mul_of_nonneg_left (le_max_right Cex cex⁻¹) hcex.le
      rwa [mul_inv_cancel₀ hcex.ne'] at this
    have h2 : cex * (9 * τ / t) = 9 * (cex * C * Ξ) := by
      rw [htdef]
      field_simp
    have h3 : 1 ≤ cex * C * Ξ := one_le_mul_of_one_le_of_one_le h1 hΞ
    refine (Real.exp_le_exp.2 (show -(cex * (9 * τ / t)) ≤ -1 by linarith)).trans ?_
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ljlowA_cell_of_exit M hd hγ hnm hy hω ξ ht htτ
    fun x hx ↦ (hexit t ht htτ h9 x hx).trans (ENNReal.ofReal_le_ofReal hhalf))
  have h := ljlowA_sigmaBar_mul_le M hd hcstar hM hRot hnm hy ω ξ
  set B := Book.Ch02.vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) ξ)
  set D := dissipation M m (cube (latticePt n y) n) ξ ω
  have hF : 1 ≤ ljlowA_weight M m n y 1 ω := by
    have : 0 ≤ cubeError M m (latticePt n y) n (1 / 8) ω := homogErrorS_nonneg (by norm_num) ..
    unfold ljlowA_weight
    rw [one_mul]
    have h2 := Real.sqrt_nonneg 2
    have h3 : 0 ≤ Real.sqrt 2 * cubeError M m (latticePt n y) n (1 / 8) ω := mul_nonneg h2 this
    nlinarith [sq_nonneg (cubeError M m (latticePt n y) n (1 / 8) ω)]
  have hW : ljlowA_weight M m n y Ξ ω = Ξ * ljlowA_weight M m n y 1 ω := by
    unfold ljlowA_weight
    ring
  have hF0 : 0 < ljlowA_weight M m n y 1 ω := one_pos.trans_le hF
  have h32 : (3 : ℝ) ^ (2 * n) = τ * sigmaBar M n := by
    rw [hτdef, diffusiveTime, div_mul_cancel₀ _ hσ.ne']
  have key : sigmaBar M n * B ^ 2 / ljlowA_weight M m n y 1 ω ≤ D := by
    rw [div_le_iff₀ hF0, mul_comm D]
    exact h
  rw [hW, h32]
  calc τ * sigmaBar M n / (3 ^ d * C) * (B ^ 2 / (Ξ * ljlowA_weight M m n y 1 ω))
      = t * (sigmaBar M n * B ^ 2 / ljlowA_weight M m n y 1 ω) / 3 ^ d := by
        rw [htdef]
        field_simp
    _ ≤ t * D / 3 ^ d := by gcongr

end LagrangianIntermittency.PathMoments
