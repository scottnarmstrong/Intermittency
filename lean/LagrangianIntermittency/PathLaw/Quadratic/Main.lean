module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.solutionGrad
public import IntermittentField.Frozen.Defs.cellOf
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.continuousSolution
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import LagrangianIntermittency.Frozen.Defs.lagExpect
public import LagrangianIntermittency.Frozen.Defs.pathDissipation
public import MatrixChaos.Frozen.Defs.brownianSL
import LagrangianIntermittency.PathLaw.Quadratic.Sample
import LagrangianIntermittency.PathLaw.Quadratic.Law
import LagrangianIntermittency.PathLaw.Quadratic.Inputs
import LagrangianIntermittency.PathLaw.Quadratic.Fixed
import LagrangianIntermittency.PathLaw.Quadratic.Limit
import LagrangianIntermittency.PathLaw.Moments.Compare
import LagrangianIntermittency.PathLaw.Moments.Parts
import LagrangianIntermittency.Process.Quadratic.Dissipation

/-!
# The dissipation along the path (Theorem 3.18, Step 3, 11:69–71)

`Ã_s = 3^{-2n} A_{sτ_n}` is almost surely continuous on `[0, t₀]`, and
`sup_{s ≤ t₀} |Ã_s − 2s|𝔹_Qξ|²| → 0` in probability: the first and fourth conjuncts of
`tendsto_law_path`.

The convergence at a fixed time is `llpath2_fixed_time`; its inputs are the limit of the start and
the path (`llpath2_tendsto_start`) and the three estimates of `PathLaw.Quadratic.Inputs`. The
supremum over `s` follows from the monotonicity of `Ã` and of `2s|𝔹_Qξ|²`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Finset
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal Topology Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency.PathLaw

open Laws.QuadVar

variable {d : ℕ}

open scoped Classical in
/-- **The window of `Ã` is continuous a.s.** (the first conjunct of `tendsto_law_path`):
`s ↦ 3^{-2n} A_{sτ_n}` is continuous on `[0, t₀]` with probability one, for every `N`. -/
theorem llpath2_continuous_window (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32)
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar) (m n : ℕ → ℤ)
    (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1) (t₀ : ℝ) :
    haveI : NeZero d := ⟨by omega⟩
    let E : ℕ → ((ℤ → ShellField d) → ContinuousPath (Vec d) → ℝ≥0∞) → ℝ≥0∞ := fun N G ↦
      lagExpect (M N) hd (hγ N) (m N) G
    let τ : ℕ → ℝ := fun N ↦ diffusiveTime (M N) (n N)
    let U : ℕ → Set (Vec d) := fun N ↦ cube 0 (m N)
    let g : ℕ → (ℤ → ShellField d) → Vec d → Vec d := fun N ω ↦
      solutionGrad (cube 0 (m N)) (cube_isDomain 0 (m N)) (coeffField (M N).nu (m N) ω)
        (coeffField_isUniformlyElliptic (M N).nu_pos (m N) ω (cube_isDomain 0 (m N)).2.1) ξ 0
    let Af : ℕ → (ℤ → ShellField d) → ContinuousPath (Vec d) → ℝ≥0 → ℝ := fun N ω w t ↦
      (3 : ℝ) ^ (-(2 * n N)) * (pathDissipation (U N) (M N).nu (g N ω) t w).toReal
    ∀ N, E N (fun ω w ↦ if Continuous (fun s : Set.Icc (0 : ℝ) t₀ ↦
          Af N ω w ((s : ℝ) * τ N).toNNReal) then 1 else 0) = 1 := by
  have : NeZero d := ⟨by omega⟩
  intro E τ U g Af N
  obtain ⟨G, hG, hGae⟩ := llpath2_exists_grad (M N) (m N) ξ
  have h1 : lagExpect (M N) hd (hγ N) (m N) (fun _ _ ↦ 1) = 1 := by
    rw [Laws.lljoint_lagExpect_eq (M N) (hM N) hcstar.1 hd (hγ N) (m N) (G := fun _ _ ↦ 1)
      measurable_const]
    have := Laws.lljoint_isProbabilityMeasure (M N) (hM N) hcstar.1 hd (hγ N) (m N)
    rw [lintegral_one, measure_univ]
  have hae : ∀ᵐ ω ∂(M N).P.toMeasure, ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) (m N - 2)),
      ∀ᵐ w ∂(cutoffDiffusion hd (hγ N) ⟨(M N).nu, (M N).nu_pos⟩ (m N) ω x).toMeasure,
        Continuous (fun s : Set.Icc (0 : ℝ) t₀ ↦ Af N ω w ((s : ℝ) * τ N).toNNReal) := by
    filter_upwards [llpath2_sample (M N) (hM N) hcstar.1 hd (hγ N) (m N) ξ hξ hG hGae 1]
      with ω hω
    filter_upwards [hω] with x hx
    filter_upwards [hx.1] with w hw
    have hfin : ∀ t, pathDissipation (U N) (M N).nu (g N ω) t w < ⊤ := fun t ↦
      (hw t).2.symm.trans_lt (hw t).1
    have hg : Measurable (g N ω) := measurable_const.add (Lp.stronglyMeasurable _).measurable
    have hcont := (Process.ljmartB_adapted_A (cube_isDomain (0 : Vec d) (m N)).1 (M N).nu
      hg).2.2 w hfin
    have h2 : Continuous fun t : ℝ≥0 ↦ Af N ω w t :=
      continuous_const.mul (ENNReal.continuousOn_toReal.comp_continuous hcont
        fun t ↦ (hfin t).ne)
    exact h2.comp (continuous_real_toNNReal.comp (continuous_subtype_val.mul continuous_const))
  refine le_antisymm (le_trans ?_ h1.le) (le_trans h1.ge ?_)
  · refine llpath2_lagExpect_mono_ae (M N) hd (hγ N) (m N) (Eventually.of_forall fun ω ↦
      Eventually.of_forall fun x ↦ Eventually.of_forall fun w ↦ ?_)
    split_ifs
    exacts [le_rfl, zero_le]
  · refine llpath2_lagExpect_mono_ae (M N) hd (hγ N) (m N) ?_
    filter_upwards [hae] with ω hω
    filter_upwards [hω] with x hx
    filter_upwards [hx] with w hw
    rw [ite_eq_left hw]

/-- A nondecreasing `F` within `ε/2` of `2sq` on a grid of mesh `h` with `4hq ≤ ε` is within `ε`
of `2sq` on all of `[0, t₀]`. -/
private theorem llpath2_grid {F : ℝ → ℝ} {t₀ q ε : ℝ} (ht₀ : 0 < t₀) (hq : 0 ≤ q) (J : ℕ)
    (hF : ∀ s t, s ≤ t → F s ≤ F t) (hJ : 2 * (t₀ / (J + 1 : ℕ)) * q ≤ ε / 4)
    (hgr : ∀ j ≤ J + 1, |F ((j : ℝ) * (t₀ / (J + 1 : ℕ))) -
      2 * ((j : ℝ) * (t₀ / (J + 1 : ℕ))) * q| ≤ ε / 2) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) t₀) :
    |F s - 2 * s * q| ≤ ε := by
  set h : ℝ := t₀ / (J + 1 : ℕ) with hh
  have hJ0 : (0 : ℝ) < (J + 1 : ℕ) := by positivity
  have hstep : 0 < h := div_pos ht₀ hJ0
  have hlast : ((J + 1 : ℕ) : ℝ) * h = t₀ := mul_div_cancel₀ _ hJ0.ne'
  obtain ⟨j, hj, hj1, hj2⟩ : ∃ j : ℕ, j < J + 1 ∧ (j : ℝ) * h ≤ s ∧ s ≤ (j + 1 : ℕ) * h := by
    rcases lt_or_ge s t₀ with hst | hst
    · refine ⟨⌊s / h⌋₊, ?_, ?_, ?_⟩
      · refine (Nat.floor_lt (div_nonneg hs.1 hstep.le)).2 ?_
        rw [div_lt_iff₀ hstep, hlast]
        exact hst
      · exact (le_div_iff₀ hstep).1 (Nat.floor_le (div_nonneg hs.1 hstep.le))
      · have h1 := (div_lt_iff₀ hstep).1 (Nat.lt_floor_add_one (s / h))
        rw [Nat.cast_succ]
        exact h1.le
    · refine ⟨J, by omega, ?_, hs.2.trans hlast.ge⟩
      refine le_trans ?_ hst
      rw [← hlast]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ J) hstep.le
  have g1 := abs_le.1 (hgr j hj.le)
  have g2 := abs_le.1 (hgr (j + 1) hj)
  have e : ((j + 1 : ℕ) : ℝ) * h = (j : ℝ) * h + h := by
    rw [Nat.cast_succ]
    ring
  have hu1 : ((j + 1 : ℕ) : ℝ) * h * q - s * q ≤ h * q := by
    rw [← sub_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) hq
  have hu2 : s * q - (j : ℝ) * h * q ≤ h * q := by
    rw [← sub_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) hq
  rw [abs_le]
  constructor <;> nlinarith [g1.1, g1.2, g2.1, g2.2, hF _ _ hj1, hF _ _ hj2]

open scoped Classical in
/-- **The second limit of `e.L.affine`** (`01-statements.tex:378`), the fourth conjunct of
`tendsto_law_path`: `sup_{s ≤ t₀} |Ã_s − 2s|𝔹_Qξ|²| → 0` in probability. -/
theorem llpath2_tendsto_dissipation (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (R : ℝ) (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ)
    (hmn : Tendsto (fun N ↦ m N - n N) atTop atTop)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1) (t₀ : ℝ) (ht₀ : 0 < t₀) :
    haveI : NeZero d := ⟨by omega⟩
    let E : ℕ → ((ℤ → ShellField d) → ContinuousPath (Vec d) → ℝ≥0∞) → ℝ≥0∞ := fun N G ↦
      lagExpect (M N) hd (hγ N) (m N) G
    let τ : ℕ → ℝ := fun N ↦ diffusiveTime (M N) (n N)
    let U : ℕ → Set (Vec d) := fun N ↦ cube 0 (m N)
    let g : ℕ → (ℤ → ShellField d) → Vec d → Vec d := fun N ω ↦
      solutionGrad (cube 0 (m N)) (cube_isDomain 0 (m N)) (coeffField (M N).nu (m N) ω)
        (coeffField_isUniformlyElliptic (M N).nu_pos (m N) ω (cube_isDomain 0 (m N)).2.1) ξ 0
    let Q : ℕ → ContinuousPath (Vec d) → Set (Vec d) := fun N w ↦
      cube (latticePt (n N) (cellOf (n N) (w 0))) (n N)
    let B : ℕ → (ℤ → ShellField d) → ContinuousPath (Vec d) → Mat d := fun N ω w ↦
      cubeMatrix (M N).nu_pos (m N) 0 (Q N w) ω
    let Af : ℕ → (ℤ → ShellField d) → ContinuousPath (Vec d) → ℝ≥0 → ℝ := fun N ω w t ↦
      (3 : ℝ) ^ (-(2 * n N)) * (pathDissipation (U N) (M N).nu (g N ω) t w).toReal
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (_hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)),
      ∀ ε : ℝ, 0 < ε → Tendsto (fun N ↦ E N fun ω w ↦
          if ENNReal.ofReal ε < ⨆ s ∈ Set.Icc (0 : ℝ) t₀, ENNReal.ofReal
              |Af N ω w (s * τ N).toNNReal - 2 * s * vecNormSq (matVecMul (B N ω w) ξ)|
          then 1 else 0) atTop (𝓝 0) := by
  have : NeZero d := ⟨by omega⟩
  intro E τ U g Q B Af Ω₀ _ P₀ _ G₀ hG₀ ε hε
  have hc := hcstar.1
  have ht0 := ht₀.le
  have hτ0 (N : ℕ) : 0 ≤ τ N := lllaw1_diffusiveTime_nonneg _ _
  set μ : ℕ → Measure ((ℤ → ShellField d) × ContinuousPath (Vec d)) := fun N ↦
    Laws.lljoint_law (M N) hd (hγ N) (m N) with hμ
  have : ∀ N, IsProbabilityMeasure (μ N) := fun N ↦
    Laws.lljoint_isProbabilityMeasure _ (hM N) hc hd (hγ N) _
  choose G hG hGae using fun N ↦ llpath2_exists_grad (M N) (m N) ξ
  set a : ℕ → ℝ := fun N ↦ (3 : ℝ) ^ (-n N) with ha
  set X : ℕ → ℝ≥0 → (ℤ → ShellField d) × ContinuousPath (Vec d) → ℝ := fun N ↦
    llpath2_X (M N) (m N) ξ (a N) with hX
  set A : ℕ → ℝ≥0 → (ℤ → ShellField d) × ContinuousPath (Vec d) → ℝ := fun N ↦
    llpath2_A (M N) (m N) (G N) (a N) with hA
  have hXm (N : ℕ) (t : ℝ≥0) : Measurable (X N t) := llpath2_measurable_X _ _ _ _ _
  have hAm (N : ℕ) (t : ℝ≥0) : Measurable (A N t) := llpath2_measurable_A _ _ (hG N) _ _
  have hmono (N : ℕ) : ∀ᵐ p ∂μ N, Monotone (fun t ↦ A N t p) ∧ A N 0 p = 0 :=
    llpath2_ae_monotone (M N) (hM N) hc hd (hγ N) (m N) ξ hξ (hG N) (hGae N) (a N)
  obtain ⟨V, hVm, hVae⟩ := llpath2_exists_start d hd cstar hc γ hγ M hM m n hmn ξ
  set Z : ℕ → (ℤ → ShellField d) × ContinuousPath (Vec d) → Vec d × C(Set.Icc (0 : ℝ) t₀, Vec d) :=
    fun N p ↦ (V N p, llpath2_window (M N) (m N) (n N) t₀ p.2) with hZ
  have hZm (N : ℕ) : Measurable (Z N) :=
    (hVm N).prodMk ((llpath2_measurable_window _ _ _ _).comp measurable_snd)
  obtain ⟨ν, W, hν, hW, hWv, hlaw⟩ := llpath2_tendsto_start d hd cstar hcstar R γ hγ hγ0 M hM hRot
    m n hmn hϱ lam hlam hlim ξ t₀ ht₀ V hVm hVae Ω₀ P₀ G₀ hG₀
  obtain ⟨C, hC0, hmom⟩ := llpath2_moments_input d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hmn
    hϱ lam hlam hlim ξ hξ t₀ G hG hGae
  have hmodA := llpath2_modulus_input d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hmn hϱ lam
    hlam hlim ξ hξ t₀ G hG hGae
  have haff := llpath2_affine_input d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hmn hϱ lam hlim
    ξ hξ t₀ ht₀ V hVm hVae
  -- the fixed times
  have hfix : ∀ s ∈ Set.Icc (0 : ℝ) t₀, ∀ ε' : ℝ, 0 < ε' → ∀ η : ℝ≥0∞, 0 < η →
      ∀ᶠ N in atTop, μ N {p | 3 * ε' < |A N (s * τ N).toNNReal p -
        2 * s * vecNormSq (V N p)|} ≤ η := fun s hs ε' hε' η hη ↦
    llpath2_fixed_time μ ht0 Z hZm ν hW hWv hlaw X A hXm hAm hmono τ hs
      (fun N k ε hε ↦ llpath2_joint_error (M N) (hM N) hc hd (hγ N) (m N) ξ hξ (hG N)
        (hGae N) (a N) _ k hε)
      hC0 (hmom s hs) (hmodA s hs) (haff s hs) hε' hη
  -- the supremum over the times
  refine ENNReal.tendsto_nhds_zero.2 fun η hη ↦ ?_
  have hη2 : 0 < η / 2 := ENNReal.div_pos hη.ne' (by norm_num)
  obtain ⟨Λ, hΛ⟩ := (llpath2_eventually_measure_le hZm hlaw
    (S := fun k ↦ {z : Vec d × C(Set.Icc (0 : ℝ) t₀, Vec d) | (k : ℝ) ≤ ‖z‖})
    (fun _ ↦ isClosed_le continuous_const continuous_norm) (llpath2_tendsto_tail _) hη2).exists
  obtain ⟨J, hJ⟩ := exists_nat_gt (8 * t₀ * (d * ((Λ : ℝ) * Λ)) / ε)
  set J' : ℕ := J + 1 with hJ'
  have hJ0 : (0 : ℝ) < J' := by positivity
  have hJε : 2 * (t₀ / J') * (d * ((Λ : ℝ) * Λ)) ≤ ε / 4 := by
    have h1 : 8 * t₀ * (d * ((Λ : ℝ) * Λ)) < J * ε := (div_lt_iff₀ hε).1 hJ
    have h2 : (J : ℝ) * ε ≤ J' * ε := by
      refine mul_le_mul_of_nonneg_right ?_ hε.le
      rw [hJ']
      push_cast
      linarith
    rw [show 2 * (t₀ / J') * (d * ((Λ : ℝ) * Λ)) = 2 * t₀ * (d * ((Λ : ℝ) * Λ)) / J' by ring,
      div_le_iff₀ hJ0]
    nlinarith
  set sj : ℕ → ℝ := fun j ↦ (j : ℝ) * (t₀ / J') with hsj
  have hsjm (j : ℕ) (hj : j ≤ J') : sj j ∈ Set.Icc (0 : ℝ) t₀ := by
    refine ⟨by positivity, ?_⟩
    have : (j : ℝ) ≤ J' := by exact_mod_cast hj
    calc sj j ≤ J' * (t₀ / J') := mul_le_mul_of_nonneg_right this (by positivity)
      _ = t₀ := mul_div_cancel₀ _ hJ0.ne'
  set η' : ℝ≥0∞ := η / 2 / (J' + 1 : ℕ) with hη'
  have hη'0 : 0 < η' := ENNReal.div_pos hη2.ne' (ENNReal.natCast_ne_top _)
  have hgrid : ∀ᶠ N in atTop, ∀ j ∈ range (J' + 1),
      μ N {p | 3 * (ε / 6) < |A N (sj j * τ N).toNNReal p -
        2 * sj j * vecNormSq (V N p)|} ≤ η' :=
    (Finset.eventually_all _).2 fun j hj ↦
      hfix _ (hsjm j (Nat.lt_succ_iff.1 (mem_range.1 hj))) _ (by positivity) _ hη'0
  filter_upwards [hΛ, hgrid, hVae] with N h1 h2 h3
  set S : Set ((ℤ → ShellField d) × ContinuousPath (Vec d)) :=
    (⋃ j ∈ range (J' + 1), {p | 3 * (ε / 6) < |A N (sj j * τ N).toNNReal p -
      2 * sj j * vecNormSq (V N p)|}) ∪ Z N ⁻¹' {z | (Λ : ℝ) ≤ ‖z‖} with hS
  have hVsq : Measurable fun p ↦ vecNormSq (V N p) := by
    unfold vecNormSq vecDot
    exact Finset.measurable_sum _ fun i _ ↦
      ((measurable_pi_apply i).comp (hVm N)).mul ((measurable_pi_apply i).comp (hVm N))
  have hSm : MeasurableSet S := by
    refine MeasurableSet.union (Finset.measurableSet_biUnion _ fun j _ ↦ ?_)
      (hZm N (isClosed_le continuous_const continuous_norm).measurableSet)
    exact measurableSet_lt measurable_const
      (continuous_abs.measurable.comp ((hAm N _).sub (hVsq.const_mul _)))
  have hSle : μ N S ≤ η := by
    refine (measure_union_le _ _).trans ?_
    refine (add_le_add ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum h2)) h1).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hη',
      ENNReal.mul_div_cancel (by simp) (ENNReal.natCast_ne_top _), ENNReal.add_halves]
  refine le_trans ?_ hSle
  rw [← llpath2_lagExpect_indicator (M N) (hM N) hc hd (hγ N) (m N) hSm]
  change lagExpect (M N) hd (hγ N) (m N) (fun ω w ↦
    (fun D : ℝ≥0 → ℝ≥0∞ ↦ if ENNReal.ofReal ε < ⨆ s ∈ Set.Icc (0 : ℝ) t₀, ENNReal.ofReal
        |(3 : ℝ) ^ (-(2 * n N)) * (D (s * τ N).toNNReal).toReal -
          2 * s * vecNormSq (matVecMul (B N ω w) ξ)| then (1 : ℝ≥0∞) else 0)
      (fun t ↦ pathDissipation (U N) (M N).nu (g N ω) t w)) ≤ _
  rw [llpath2_lagExpect_grad (M N) (hM N) hc hd (hγ N) (m N) ξ hξ (hG N) (hGae N)
    (fun ω w D ↦ if ENNReal.ofReal ε < ⨆ s ∈ Set.Icc (0 : ℝ) t₀, ENNReal.ofReal
        |(3 : ℝ) ^ (-(2 * n N)) * (D (s * τ N).toNNReal).toReal -
          2 * s * vecNormSq (matVecMul (B N ω w) ξ)| then (1 : ℝ≥0∞) else 0)]
  refine Laws.lljoint_lagExpect_le_of_ae (M N) (hM N) hc hd (hγ N) (m N) ?_
  filter_upwards [h3, hmono N] with p hp ⟨hpm, hp0⟩
  split_ifs with hbig
  swap
  · exact zero_le
  have hmem : p ∈ S := by
    by_contra hpS
    rw [hS, Set.mem_union, not_or] at hpS
    obtain ⟨hA1, hA2⟩ := hpS
    have hnorm : ‖Z N p‖ < Λ := not_le.1 hA2
    have hq : vecNormSq (V N p) ≤ d * ((Λ : ℝ) * Λ) := by
      have hv : ‖V N p‖ ≤ Λ := (norm_fst_le (Z N p)).trans hnorm.le
      unfold vecNormSq vecDot
      refine (Finset.sum_le_card_nsmul _ _ ((Λ : ℝ) * Λ) fun i _ ↦ ?_).trans_eq
        (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      have hi : |V N p i| ≤ Λ := (norm_le_pi_norm (V N p) i).trans hv
      exact (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul hi hi (abs_nonneg _) (Nat.cast_nonneg _))
    have hq0 : 0 ≤ vecNormSq (V N p) := by
      unfold vecNormSq vecDot
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    have hgr (j : ℕ) (hj : j ≤ J + 1) : |A N (sj j * τ N).toNNReal p -
        2 * sj j * vecNormSq (V N p)| ≤ ε / 2 := by
      rw [show ε / 2 = 3 * (ε / 6) by ring]
      exact not_lt.1 fun h ↦ hA1 (Set.mem_biUnion (mem_range.2 (Nat.lt_succ_of_le hj)) h)
    refine not_le.2 hbig (iSup₂_le fun s hs ↦ ENNReal.ofReal_le_ofReal ?_)
    have hAv : (3 : ℝ) ^ (-(2 * n N)) * (pathDissipation (U N) (M N).nu (G N p.1)
        (s * τ N).toNNReal p.2).toReal = A N (s * τ N).toNNReal p := by
      rw [← llpath2_scale_sq (n N)]
      rfl
    have hpv : matVecMul (B N p.1 p.2) ξ = V N p := hp
    rw [hAv, hpv]
    refine llpath2_grid (F := fun s ↦ A N (s * τ N).toNNReal p) ht₀ hq0 J (fun s t h ↦ ?_)
      ?_ hgr hs
    · exact hpm (Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_right h (hτ0 N)))
    · exact (mul_le_mul_of_nonneg_left hq (by positivity)).trans hJε
  exact (Set.indicator_of_mem (show (p.1, p.2) ∈ S from hmem)
    (1 : (ℤ → ShellField d) × ContinuousPath (Vec d) → ℝ≥0∞)).ge

end LagrangianIntermittency.PathLaw
