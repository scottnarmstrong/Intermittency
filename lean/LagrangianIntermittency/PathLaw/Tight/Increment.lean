module

public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
public import LagrangianIntermittency.Frozen.Defs.continuousSolution
public import LagrangianIntermittency.Frozen.Defs.pathDissipation
public import LagrangianIntermittency.Frozen.Defs.pathMaxIncrement
public import LagrangianIntermittency.Frozen.Defs.startAverage
public import AnomalousScaling.Frozen.Defs.solutionGrad
import LagrangianIntermittency.Frozen.pathIncrement_martingale
import LagrangianIntermittency.Process.Markov.Restart
import LagrangianIntermittency.Process.Markov.Killed
import LagrangianIntermittency.Process.Duality.Occupation
import LagrangianIntermittency.Paths.Measurable.Path
import SpontaneousStochasticity.Viscous.Stopped.RestartIntegral
import LagrangianIntermittency.PathLaw.Moments.Compare
import IntermittentField.Inviscid.Cell.Cover
import AnomalousScaling.Model.Core.Facts

/-! # Lemma 14.1(b), the estimate for one sample of the shells

`sections/11-law.tex:51-55`. Let `U = □_{m−2}`, `r_i = i h`. For an event `E` of paths on which,
when the path stays in `U` until the times `r_i`, `i < K`, one of the increments `A_h ∘ θ_{r_i}` of
the dissipation is large (`1 ≤ ∑_{i<K} c (A_h ∘ θ_{r_i})²`), the Markov property at `r_i`, the
subinvariance of the killed semigroup on `U` and (e.process.gn) at `q = 2` give
`⨍_U ℙ^x(E) ≤ ⨍_U ℙ^x(T(U) ≤ H) + 64 c K ⨍_U 𝔼^x[(𝖬*_h)⁴]`, where `r_i ≤ H`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal

namespace LagrangianIntermittency.PathLaw

variable {d : ℕ}

/-- The estimate of `sections/11-law.tex:51-55` for one sample `ω ∈ Ω_♮`: see the module docstring.
`A` is the dissipation of `u_m[ξ]` with AZ's representative `solutionGrad` of `∇u`, and the
hypothesis `hE` may use that `A_t < ∞` for every `t` (which holds almost surely). -/
theorem lllaw2_startAverage_le (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (M : ABKModel d)
    (m : ℤ) {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ) (ξ : Vec d)
    (hξ : Book.Ch02.vecNorm ξ = 1) (h : ℝ≥0) (K : ℕ) (H c : ℝ≥0∞) (hc : c ≠ ⊤)
    (hH : ∀ i < K, (((i : ℝ≥0) * h : ℝ≥0) : ℝ≥0∞) ≤ H) (E : Set (ContinuousPath (Vec d)))
    (hE : haveI : NeZero d := ⟨by omega⟩
      let g : Vec d → Vec d := solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0
      ∀ w : ContinuousPath (Vec d), (∀ t, pathDissipation (cube 0 m) M.nu g t w < ⊤) →
        (∀ i < K, (((i : ℝ≥0) * h : ℝ≥0) : ℝ≥0∞) <
          ContinuousPath.exitTime (cube 0 (m - 2)) w) → w ∈ E →
        1 ≤ ∑ i ∈ Finset.range K,
          c * pathDissipation (cube 0 m) M.nu g h (ContinuousPath.shift ((i : ℝ≥0) * h) w) ^ 2) :
    haveI : NeZero d := ⟨by omega⟩
    let L : Vec d → PathLaw d := cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω
    startAverage L (cube 0 (m - 2)) (E.indicator 1) ≤
      startAverage L (cube 0 (m - 2))
          ({w | ContinuousPath.exitTime (cube 0 (m - 2)) w ≤ H}.indicator 1) +
        c * K * 64 * startAverage L (cube 0 (m - 2)) (fun w ↦
          pathMaxIncrement (cube 0 m) (continuousSolution M m ξ ω) h w ^ (4 : ℝ)) := by
  have : NeZero d := ⟨by omega⟩
  intro L
  dsimp only at hE
  obtain ⟨g, hg⟩ : ∃ g : Vec d → Vec d, g = solutionGrad (cube 0 m) (cube_isDomain 0 m)
      (coeffField M.nu m ω) (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1)
      ξ 0 := ⟨_, rfl⟩
  have hgm : Measurable g := hg ▸ measurable_const.add (Lp.stronglyMeasurable _).measurable
  rw [← hg] at hE
  obtain ⟨U, hU⟩ : ∃ U : Set (Vec d), U = cube 0 (m - 2) := ⟨_, rfl⟩
  rw [← hU] at hE ⊢
  have hUo : IsOpen U := hU ▸ (cube_isDomain (0 : Vec d) (m - 2)).1
  have hUV : U ⊆ cube 0 m := hU ▸ cube_sub_two_subset 0 m
  have hAm (t : ℝ≥0) : Measurable fun w : ContinuousPath (Vec d) ↦
      pathDissipation (cube 0 m) M.nu g t w := by
    have h1 := Paths.measurable_pathDissipation (S := Unit) (cube_isDomain (0 : Vec d) m).1 M.nu
      (g := fun _ ↦ g) (hgm.comp measurable_snd) t
    have h2 : Measurable fun w : ContinuousPath (Vec d) ↦ ((), w) := measurable_prodMk_left
    have h3 := h1.comp h2
    simp only [Function.comp_def] at h3
    exact h3
  obtain ⟨F, hF⟩ : ∃ F : ContinuousPath (Vec d) → ℝ≥0∞,
      F = fun w ↦ pathDissipation (cube 0 m) M.nu g h w ^ 2 := ⟨_, rfl⟩
  have hFm : Measurable F := hF ▸ (hAm h).pow_const 2
  obtain ⟨φ, hφ⟩ : ∃ φ : Vec d → ℝ≥0∞, φ = fun y ↦ ∫⁻ w, F w ∂(L y).toMeasure := ⟨_, rfl⟩
  have hk := Process.llmarkov_measurable_kernel hd hγ ⟨M.nu, M.nu_pos⟩ m ω
  have hkm {G : ContinuousPath (Vec d) → ℝ≥0∞} (hG : Measurable G) :
      Measurable fun y ↦ ∫⁻ w, G w ∂(L y).toMeasure :=
    Measurable.lintegral_kernel (κ := (⟨_, hk⟩ : Kernel (Vec d) (ContinuousPath (Vec d)))) hG
  have hφm : Measurable φ := hφ ▸ hkm hFm
  obtain ⟨S, hS⟩ : ∃ S : Set (ContinuousPath (Vec d)),
      S = {w | ContinuousPath.exitTime U w ≤ H} := ⟨_, rfl⟩
  rw [← hS]
  have hSm : MeasurableSet S := hS ▸
    measurableSet_le (ContinuousPath.measurable_exitTime U hUo) measurable_const
  have hS1 : Measurable (S.indicator (1 : ContinuousPath (Vec d) → ℝ≥0∞)) :=
    measurable_one.indicator hSm
  have hgn : ∀ᵐ x ∂volume.restrict U,
      (∀ t, ∫⁻ p, pathDissipation (cube 0 m) M.nu g t p ∂(L x).toMeasure < ⊤) ∧
      φ x ≤ 64 * ∫⁻ w, pathMaxIncrement (cube 0 m) (continuousSolution M m ξ ω) h w ^ (4 : ℝ)
        ∂(L x).toMeasure := by
    have h3 := (pathIncrement_martingale hd hγ M m hω ξ hξ).2.2.1
    dsimp only at h3
    rw [← hg] at h3
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hUV h3] with x hx
    refine ⟨hx.1, ?_⟩
    have h2 := (hx.2.2 h 2 (by norm_num)).2
    rw [show ENNReal.ofReal ((4 * (2 : ℝ)) ^ (2 : ℝ)) = 64 by norm_num,
      show (2 : ℝ) * 2 = 4 by norm_num] at h2
    simpa only [hφ, hF, ENNReal.rpow_two] using h2
  have hx : ∀ᵐ x ∂volume.restrict U, ∫⁻ w, E.indicator 1 w ∂(L x).toMeasure ≤
      ∫⁻ w, S.indicator 1 w ∂(L x).toMeasure +
        c * ∑ i ∈ Finset.range K, Process.killedLintegral hd hγ ⟨M.nu, M.nu_pos⟩ m ω U
          ((i : ℝ≥0) * h) φ x := by
    filter_upwards [hgn] with x hx
    have hfin : ∀ᵐ w ∂(L x).toMeasure, ∀ t, pathDissipation (cube 0 m) M.nu g t w < ⊤ := by
      have h1 : ∀ᵐ w ∂(L x).toMeasure, ∀ k : ℕ,
          pathDissipation (cube 0 m) M.nu g k w < ⊤ :=
        ae_all_iff.2 fun k ↦ ae_lt_top (hAm k) (hx.1 k).ne
      filter_upwards [h1] with w hw t
      exact (lllaw1_pathDissipation_mono _ _ _ (Nat.le_ceil t) w).trans_lt (hw _)
    obtain ⟨G, hG⟩ : ∃ G : ℕ → ContinuousPath (Vec d) → ℝ≥0∞, G = fun (i : ℕ) w ↦
        {w | (((i : ℝ≥0) * h : ℝ≥0) : ℝ≥0∞) < ContinuousPath.exitTime U w}.indicator
          (fun w ↦ F (ContinuousPath.shift ((i : ℝ≥0) * h) w)) w := ⟨_, rfl⟩
    have hGm (i : ℕ) : Measurable (G i) := hG ▸
      (hFm.comp (ContinuousPath.measurable_shift_fixed _)).indicator
        (Process.llmarkov_measurableSet_alive hUo _)
    have hpt : ∀ᵐ w ∂(L x).toMeasure,
        E.indicator 1 w ≤ S.indicator 1 w + c * ∑ i ∈ Finset.range K, G i w := by
      filter_upwards [hfin] with w hw
      have hle : E.indicator (1 : ContinuousPath (Vec d) → ℝ≥0∞) w ≤ 1 :=
        Set.indicator_le_self' (fun _ _ ↦ zero_le) w
      by_cases hwS : w ∈ S
      · rw [Set.indicator_of_mem hwS, Pi.one_apply]
        exact hle.trans le_self_add
      by_cases hwE : w ∈ E
      swap
      · rw [Set.indicator_of_notMem hwE]
        exact zero_le
      have halive : ∀ i < K, (((i : ℝ≥0) * h : ℝ≥0) : ℝ≥0∞) < ContinuousPath.exitTime U w :=
        fun i hi ↦ (hH i hi).trans_lt (not_le.1 (by rw [hS] at hwS; exact hwS))
      refine hle.trans (le_trans ?_ le_add_self)
      refine (hE w hw halive hwE).trans_eq ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [hG, hF]
      rw [Set.indicator_of_mem (show w ∈ {w | (((i : ℝ≥0) * h : ℝ≥0) : ℝ≥0∞) <
        ContinuousPath.exitTime U w} from halive i (Finset.mem_range.1 hi))]
    refine (lintegral_mono_ae hpt).trans_eq ?_
    rw [lintegral_add_left hS1, lintegral_const_mul' _ _ hc, lintegral_finsetSum _ fun i _ ↦ hGm i]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hG, hφ]
    have h1 := Process.llmarkov_restart hd hγ ⟨M.nu, M.nu_pos⟩ m ω hUo x ((i : ℝ≥0) * h)
      (G := fun _ ↦ 1) measurable_const hFm
    simp only [one_mul] at h1
    exact h1
  have hsub (i : ℕ) : ∫⁻ x in U, Process.killedLintegral hd hγ ⟨M.nu, M.nu_pos⟩ m ω U
      ((i : ℝ≥0) * h) φ x ≤ ∫⁻ x in U, φ x := by
    have hc3 : U = openCube 0 ((3 : ℝ) ^ (m - 2)) := hU.trans (ivcell_cube_eq_openCube 0 (m - 2))
    rw [hc3]
    exact (Process.ljdual_subinvariance hd hγ M m hω 0 (zpow_pos (by norm_num) _) φ hφm
      ((i : ℝ≥0) * h)).1
  have hφM : ∫⁻ x in U, φ x ≤ 64 * ∫⁻ x in U,
      ∫⁻ w, pathMaxIncrement (cube 0 m) (continuousSolution M m ξ ω) h w ^ (4 : ℝ)
        ∂(L x).toMeasure := by
    rw [← lintegral_const_mul' _ _ (by norm_num)]
    exact lintegral_mono_ae (hgn.mono fun x hx ↦ hx.2)
  have hint : ∫⁻ x in U, ∫⁻ w, E.indicator 1 w ∂(L x).toMeasure ≤
      (∫⁻ x in U, ∫⁻ w, S.indicator 1 w ∂(L x).toMeasure) + c * K * 64 * ∫⁻ x in U,
        ∫⁻ w, pathMaxIncrement (cube 0 m) (continuousSolution M m ξ ω) h w ^ (4 : ℝ)
          ∂(L x).toMeasure := by
    refine (lintegral_mono_ae hx).trans ?_
    rw [lintegral_add_left (hkm hS1), lintegral_const_mul' _ _ hc,
      lintegral_finsetSum _ fun i _ ↦
        Process.llmarkov_killedLintegral_measurable hd hγ ⟨M.nu, M.nu_pos⟩ m ω hUo _ hφm]
    refine add_le_add_right ?_ _
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_right ?_ _
    refine (Finset.sum_le_sum fun i _ ↦ (hsub i).trans hφM).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  unfold startAverage
  refine (mul_le_mul_right hint _).trans_eq ?_
  ring

end LagrangianIntermittency.PathLaw
