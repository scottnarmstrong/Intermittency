module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.neZero_of_model
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import ScalarMultifractal.Typical.Fluctuations.TestNorm
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Exponents.Joining.Main.Limit
import IntermittentField.Frozen.tendsto_cubeMatrix_inviscidCellMatrix
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Genealogy.Split.Main.Scales
import IntermittentField.Inviscid.Cells.Structure
import IntermittentField.Inviscid.Limit.Dict
import IntermittentField.Propagation.Law.Semi
import IntermittentField.Variance.Main.Cells
import ScalarMultifractal.OrderOne.Inviscid.Transfer
import ScalarMultifractal.Thin.Trees.Viscosity
import ScalarMultifractal.Typical.Fluctuations.Mean
import ScalarMultifractal.Typical.Fluctuations.Restart
import ScalarMultifractal.Typical.Fluctuations.Semigroup
import ScalarMultifractal.Typical.Fluctuations.Startup
import ScalarMultifractal.Typical.Height.Gradient

/-! # Single-cell averages against Brownian means (Lemma 10.9)

Source: `sections/10b-heights.tex:88-103`. The mean and the deviation from the mean are combined at
positive viscosity, and the bound passes to `ν = 0`, as the matrices of the finitely many cells
converge almost surely. -/

public section

open Filter MeasureTheory ProbabilityTheory Topology Homogenization Homogenization.Book.Ch02
  AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace ScalarMultifractal.Typical.Fluctuations

variable {d : ℕ}

private theorem mean_eq_semigroup {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀]
    {G₀ : ℝ≥0 → Ω₀ → Mat d} (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)) (u : ℝ≥0)
    (f : Mat d → ℝ) :
    pgsemiP hG₀ u (fun W : Fin 1 → Fin 1 → Mat d ↦ f (W 0 0)) (fun _ _ ↦ 1) =
      ∫ ω₀, f (MatrixChaos.brownianSL hG₀ u ω₀) ∂P₀ := by
  have := pglaw_semi_one hG₀ u (fun U : Fin 1 → Mat d ↦ f (U 0)) fun _ ↦ 1
  simpa only [one_mul] using this

/-- The Brownian mean is continuous in the time. -/
theorem continuous_brownian_mean (hd : 2 ≤ d) {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀]
    {G₀ : ℝ≥0 → Ω₀ → Mat d} (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)) {f : Mat d → ℝ}
    (hf : ContDiff ℝ 4 f)
    (hn : testNorm f ≠ ∞) : Continuous fun u : ℝ≥0 ↦
      ∫ ω₀, f (MatrixChaos.brownianSL hG₀ u ω₀) ∂P₀ := by
  obtain ⟨C, hC, S⟩ := semigroup_time_le d hd
  have key {u v : ℝ≥0} (huv : u ≤ v) (h1 : v ≤ u + 1) :
      |∫ ω₀, f (MatrixChaos.brownianSL hG₀ v ω₀) ∂P₀ -
        ∫ ω₀, f (MatrixChaos.brownianSL hG₀ u ω₀) ∂P₀| ≤
        C * Real.exp (C * u) * (testNorm f).toReal * dist v u := by
    have h := S (N := 1) (r := 1) (by norm_num) hG₀ u (v - u) (by rw [tsub_le_iff_left]; exact h1)
      (contDiff_lift hf) hn fun _ _ ↦ 1
    rw [tsub_add_cancel_of_le huv, mean_eq_semigroup, mean_eq_semigroup, NNReal.coe_sub huv] at h
    have e : dist v u = (v : ℝ) - u := by
      rw [NNReal.dist_eq]; exact abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast huv))
    rwa [e]
  refine continuous_iff_continuousAt.2 fun u ↦ ?_
  set K : ℝ := C * Real.exp (C * u) * (testNorm f).toReal
  have hK : 0 ≤ K := mul_nonneg (by positivity) ENNReal.toReal_nonneg
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' (a := fun v ↦ K * dist v u) ?_ ?_)
  · filter_upwards [Metric.ball_mem_nhds u one_pos] with v hv
    rw [Metric.mem_ball, NNReal.dist_eq, abs_lt] at hv
    rw [Real.norm_eq_abs]
    rcases le_total u v with h | h
    · exact key h (by rw [← NNReal.coe_le_coe]; push_cast; linarith)
    · rw [abs_sub_comm, dist_comm]
      refine (key h (by rw [← NNReal.coe_le_coe]; push_cast; linarith)).trans ?_
      have : Real.exp (C * v) ≤ Real.exp (C * u) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by exact_mod_cast h) hC.le)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hC.le) ENNReal.toReal_nonneg)
        dist_nonneg
  · have : Tendsto (fun v : ℝ≥0 ↦ K * dist v u) (𝓝 u) (𝓝 (K * dist u u)) :=
      (continuous_const.mul (continuous_id.dist continuous_const)).tendsto u
    simpa using this

/-- Lemma 10.9 at positive viscosity. -/
theorem exists_viscous_tests (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j₀ j₁ : ℕ, J₁ ≤ J → 1 ≤ J → 2 * J + 2 ≤ j₀ → j₁ = j₀ + J + 1 →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ n m : ℤ, n + 2 + j₁ * blockLength κ γ ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ 1 →
      ∀ {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
        {G₀ : ℝ≥0 → Ω₀ → Mat d}
        (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)),
      ∀ f : Mat d → ℝ, ContDiff ℝ 4 f → testNorm f ≠ ∞ →
        haveI := neZero_of_model M
        let H := height M.nu γ cstar m n
        ∫ ω, |cellAvg (cellIndex d n (m - 2))
          (fun y ↦ f (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω)) -
            ∫ ω₀, f (MatrixChaos.brownianSL hG₀ H.toNNReal ω₀) ∂P₀| ∂M.P.toMeasure ≤
          C * (testNorm f).toReal * Real.exp (C * H) *
            ((1 + H) * (blockLength κ γ : ℝ)⁻¹ + Real.sqrt (γ * blockLength κ γ) +
              (3 : ℝ) ^ (-(d * blockLength κ γ / 2 : ℝ))) := by
  obtain ⟨J₁, H1⟩ := exists_viscous_test_mean d hd cstar hcstar κ hκ
  obtain ⟨J₂, H2⟩ := exists_viscous_test_deviation d hd cstar hcstar κ hκ
  refine ⟨max J₁ J₂, fun J j₀ j₁ hJ hJ1 hj₀ hj₁ ↦ ?_⟩
  obtain ⟨C₁, γ₁, hC₁, hγ₁, H1⟩ := H1 J j₀ j₁ ((le_max_left _ _).trans hJ) hJ1 hj₀ hj₁
  obtain ⟨C₂, γ₂, hC₂, hγ₂, H2⟩ := H2 J j₀ j₁ ((le_max_right _ _).trans hJ) hJ1 hj₀ hj₁
  obtain ⟨γ₃, hγ₃, hγ₃', H3⟩ := Height.exists_threshold hκ.1 1 1 one_pos
  refine ⟨C₁ + C₂, min γ₁ (min γ₂ γ₃), by positivity, by positivity,
    fun γ hγ hle M hM hrot n m hnm hρ Ω₀ _ P₀ _ G₀ hG₀ f hf hfn ↦ ?_⟩
  simp only [le_min_iff] at hle
  have := neZero_of_model M
  have h1 := H1 γ hγ hle.1 M hM hrot n m hnm hρ hG₀ f hf hfn
  have h2 := H2 γ hγ hle.2.1 M hM hrot n m hnm hρ f hf hfn
  have hh1 := (H3 γ hγ hle.2.2).1
  have hhZ : 1 ≤ blockLength κ γ := by exact_mod_cast hh1
  have hj : 0 ≤ j₁ * blockLength κ γ := by positivity
  have hH : 0 ≤ height M.nu γ cstar m n := gnsplit_height_nonneg hγ hcstar.1 (by omega)
  clear H1 H2 H3
  intro H
  change 0 ≤ H at hH
  simp only at h1
  set m₀ := ∫ ω₀, f (MatrixChaos.brownianSL hG₀ H.toNNReal ω₀) ∂P₀
  set Q := (testNorm f).toReal
  have hQ : 0 ≤ Q := ENNReal.toReal_nonneg
  let A (ω : ℤ → ShellField d) : ℝ := cellAvg (cellIndex d n (m - 2)) fun y ↦
    f (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω)
  have hfin := finite_cellIndex d n (m - 2)
  have iA : Integrable A M.P.toMeasure :=
    Integrable.of_bound (gndesc_aemeasurable_cellAvg hfin fun y ↦
      (measurable_test hf.continuous).comp_aemeasurable
        (aemeasurable_cell M (by omega) y)).aestronglyMeasurable Q
      (ae_of_all _ fun ω ↦ crvar2_abs_cellAvg_le hfin hQ fun y ↦ abs_le_testNorm hfn _)
  have h3 : ∫ ω, |A ω - m₀| ∂M.P.toMeasure ≤ ∫ ω, |A ω - ∫ ω', A ω' ∂M.P.toMeasure| ∂M.P.toMeasure +
      |∫ ω', A ω' ∂M.P.toMeasure - m₀| := by
    calc _ ≤ ∫ ω, (|A ω - ∫ ω', A ω' ∂M.P.toMeasure| + |∫ ω', A ω' ∂M.P.toMeasure - m₀|)
           ∂M.P.toMeasure :=
          integral_mono (iA.sub (integrable_const _)).abs
            ((iA.sub (integrable_const _)).abs.add (integrable_const _))
            fun ω ↦ abs_sub_le _ _ _
      _ = _ := by
          rw [integral_add (f := fun ω ↦ |A ω - ∫ ω', A ω' ∂M.P.toMeasure|)
            (iA.sub (integrable_const _)).abs (integrable_const _)]
          simp
  refine h3.trans ((add_le_add h2 h1).trans ?_)
  set u := (1 + H) * (blockLength κ γ : ℝ)⁻¹
  set v := Real.sqrt (γ * blockLength κ γ)
  set w := (3 : ℝ) ^ (-(d * blockLength κ γ / 2 : ℝ))
  have hu : 0 ≤ u := by positivity
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hw : 0 ≤ w := by positivity
  have x1 : Real.exp (C₂ * H) ≤ Real.exp ((C₁ + C₂) * H) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hH)
  have x2 : Real.exp (C₁ * H) ≤ Real.exp ((C₁ + C₂) * H) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hH)
  have t1 : C₂ * Q * Real.exp (C₂ * H) * (v + w) ≤ C₂ * Q * Real.exp ((C₁ + C₂) * H) *
    (u + v + w) :=
    mul_le_mul (mul_le_mul_of_nonneg_left x1 (by positivity)) (by linarith) (by positivity)
      (by positivity)
  have t2 : C₁ * Q * Real.exp (C₁ * H) * (u + v) ≤ C₁ * Q * Real.exp ((C₁ + C₂) * H) *
    (u + v + w) :=
    mul_le_mul (mul_le_mul_of_nonneg_left x2 (by positivity)) (by linarith) (by positivity)
      (by positivity)
  linarith

/-- **Lemma 10.9 of *The multifractal structure*** (single-cell averages, `l.ty.tests`,
`e.ty.tests`). There are `γ₃ > 0` and `C` which depend only on the data `d`, `c_*`, `κ` (and on the
integers `j₀`, `j₁` of *The intermittent field*, Definition 4.2, which are fixed there in terms of
the data: any `J ≥ max(J₁, 1)`, `j₀ ≥ 2 J + 2` and `j₁ = j₀ + J + 1` are allowed), such that for
every law of the shells, every `γ ∈ (0, γ₃]`, every `N ≥ 2 + j₁ h` with `h = blockLength κ γ`, at
`ν = 0`, and every `f ∈ C⁴(ℝ^{d × d})` with `‖f‖_* < ∞`, `E |⨍_{Q ∈ 𝒞_{-N}(A_*)} f(𝔹_Q) - E f(F_H)|
≤ C ‖f‖_* e^{C H} ((1 + H)/h + (γ h)^{1/2} + 3^{-d h/2})`, `H = (N - 2) γ log 3`.

Clauses: `testNorm f` is the norm (7.3) of *The intermittent field* for one slot and one copy, in
`[0, ∞]`; `cellIndex d (-N) (-2)` lists the cells of scale `-N` in `A_* = □_{-2}`;
`inviscidCellMatrix 0 · (-N)` is `𝔹_Q` at `ν = 0`; `F` is the Brownian motion on `SL` over an
arbitrary driving matrix Brownian motion `G₀`. Both integrands are integrable, so no integral has
the junk value zero. -/
theorem single_cell_averages (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ J₁ : ℕ, ∀ J j₀ j₁ : ℕ, J₁ ≤ J → 1 ≤ J → 2 * J + 2 ≤ j₀ → j₁ = j₀ + J + 1 →
    ∃ C γ₃ : ℝ, 0 < C ∧ 0 < γ₃ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₃ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ N : ℕ, 2 + j₁ * blockLength κ γ ≤ (N : ℤ) →
      ∀ {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
        {G₀ : ℝ≥0 → Ω₀ → Mat d}
        (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)),
      ∀ f : Mat d → ℝ, ContDiff ℝ 4 f → testNorm f ≠ ∞ →
        let h : ℝ := blockLength κ γ
        let H : ℝ := ((N : ℝ) - 2) * γ * Real.log 3
        let D : (ℤ → ShellField d) → ℝ := fun ω ↦
          cellAvg (cellIndex d (-(N : ℤ)) (-2))
            (fun y ↦ f (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω)) -
            ∫ ω₀, f (MatrixChaos.brownianSL hG₀ H.toNNReal ω₀) ∂P₀
        Integrable (fun ω₀ ↦ f (MatrixChaos.brownianSL hG₀ H.toNNReal ω₀)) P₀ ∧
        Integrable D M.P.toMeasure ∧
        ∫ ω, |D ω| ∂M.P.toMeasure ≤
          C * (testNorm f).toReal * Real.exp (C * H) * ((1 + H) / h + (γ * h) ^ (1 / 2 : ℝ) +
            (3 : ℝ) ^ (-(d * h) / 2)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨J₁, H1⟩ := exists_viscous_tests d hd cstar hcstar κ hκ
  obtain ⟨γ₂, hγ₂, H2⟩ := tendsto_cubeMatrix_inviscidCellMatrix d hd cstar hcstar
  obtain ⟨γ₃, hγ₃, hγ₃', H3⟩ := Height.exists_threshold hκ.1 1 1 one_pos
  refine ⟨J₁, fun J j₀ j₁ hJ hJ1 hj₀ hj₁ ↦ ?_⟩
  obtain ⟨C, γ₁, hC, hγ₁, H1⟩ := H1 J j₀ j₁ hJ hJ1 hj₀ hj₁
  refine ⟨C, min γ₁ (min γ₂ γ₃), hC, by positivity,
    fun γ hγ hle M hM hrot N hN Ω₀ _ P₀ _ G₀ hG₀ f hf hfn ↦ ?_⟩
  simp only [le_min_iff] at hle
  intro h H D
  have hhZ : 1 ≤ blockLength κ γ := by exact_mod_cast (H3 γ hγ hle.2.2).1
  have hj : 0 ≤ j₁ * blockLength κ γ := by positivity
  replace H1 (ν : {v : ℝ // 0 < v}) := H1 γ hγ hle.1 (Thin.Trees.withNu M ν) hM hrot (-(N : ℤ))
    0 (by omega)
  replace H2 := H2 γ hγ hle.2.1 M hM hrot 0 (-(N : ℤ))
  clear H3
  set n : ℤ := -(N : ℤ) with hn
  set Q := (testNorm f).toReal
  have hQ : 0 ≤ Q := ENNReal.toReal_nonneg
  have hfin := finite_cellIndex d n (-2)
  have := hfin.fintype
  have := ivlim_neBot
  let l : Filter {v : ℝ // 0 < v} := comap Subtype.val (𝓝[>] 0)
  let m (u : ℝ) : ℝ := ∫ ω₀, f (MatrixChaos.brownianSL hG₀ u.toNNReal ω₀) ∂P₀
  have hm (u : ℝ) : |m u| ≤ Q := by
    have h1 := norm_integral_le_of_norm_le_const (μ := P₀)
      (f := fun ω₀ ↦ f (MatrixChaos.brownianSL hG₀ u.toNNReal ω₀)) (C := Q)
      (ae_of_all _ fun ω₀ ↦ abs_le_testNorm hfn _)
    rwa [Measure.real, measure_univ, ENNReal.toReal_one, mul_one] at h1
  let A (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) : ℝ :=
    cellAvg (cellIndex d n (-2)) fun y ↦ f (cubeMatrix ν.2 0 0 (cube (latticePt n y) n) ω)
  have mA (ν) : AEStronglyMeasurable (A ν) M.P.toMeasure := by
    refine (gndesc_aemeasurable_cellAvg hfin fun y ↦
      (measurable_test hf.continuous).comp_aemeasurable ?_).aestronglyMeasurable
    exact aemeasurable_cell (Thin.Trees.withNu M ν) (n := n) (s := 0) (by omega) y
  have hHt := OrderOne.Inviscid.tendsto_height_nu γ cstar (m := 0) (l := n) (by omega)
  have hHe : γ * (((0 : ℤ) : ℝ) - (n : ℝ) - 2) * Real.log 3 =
    H := by simp only [hn, H]; push_cast; ring
  rw [hHe] at hHt
  have hmt : Tendsto (fun ν : {v : ℝ // 0 < v} ↦ m (height ν.1 γ cstar 0 n)) l (𝓝 (m H)) :=
    (((continuous_brownian_mean hd hG₀ hf hfn).comp continuous_real_toNNReal).tendsto H).comp hHt
  have hAt' : ∀ᵐ ω ∂M.P.toMeasure, Tendsto (fun ν ↦ A ν ω - m (height ν.1 γ cstar 0 n)) l
    (𝓝 (D ω)) := by
    have h1 := ae_all_iff.2 fun y : cellIndex d n (-2) ↦
      (H2 y (ivcells_cell_subset (by omega) y.2)).1
    filter_upwards [h1] with ω hω
    refine Tendsto.sub ?_ hmt
    simp only [A, crvar2_cellAvg_eq]
    exact (tendsto_finsetSum _ fun y _ ↦ (hf.continuous.tendsto _).comp (hω y)).const_mul _
  have hAt : ∀ᵐ ω ∂M.P.toMeasure, Tendsto (fun ν ↦ |A ν ω - m (height ν.1 γ cstar 0 n)|) l
    (𝓝 |D ω|) :=
    hAt'.mono fun ω hω ↦ hω.abs
  have hAb (ν ω) : |A ν ω - m (height ν.1 γ cstar 0 n)| ≤ 2 * Q := by
    have := crvar2_abs_cellAvg_le hfin hQ (f :=
      fun y ↦ f (cubeMatrix ν.2 0 0 (cube (latticePt n y) n) ω)) fun y ↦ abs_le_testNorm hfn _
    exact (abs_sub _ _).trans (by linarith [hm (height ν.1 γ cstar 0 n)])
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := M.P.toMeasure) (l := l)
    (fun _ ↦ 2 * Q)
    (.of_forall fun ν ↦ ((mA ν).sub aestronglyMeasurable_const).norm)
    (.of_forall fun ν ↦ ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]; exact hAb ν ω) (integrable_const _) hAt
  have mD : AEStronglyMeasurable D M.P.toMeasure := by
    refine aestronglyMeasurable_of_tendsto_ae l (f := fun ν ω ↦ A ν ω - m (height ν.1 γ cstar 0 n))
      (fun ν ↦ (mA ν).sub aestronglyMeasurable_const) ?_
    filter_upwards [hAt'] with ω hω
    exact hω
  have hDb : ∀ᵐ ω ∂M.P.toMeasure, ‖D ω‖ ≤ 2 * Q := by
    filter_upwards [hAt'] with ω hω
    exact le_of_tendsto hω.norm (.of_forall fun ν ↦ hAb ν ω)
  refine ⟨?_, Integrable.of_bound mD (2 * Q) hDb, ?_⟩
  · have : TopologicalSpace.PseudoMetrizableSpace (Mat d) :=
      inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
    have : BorelSpace (Mat d) := inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
    exact Integrable.of_bound ((measurable_test hf.continuous).comp_aemeasurable
      (MatrixChaos.brownianSL hG₀ _).aemeasurable).aestronglyMeasurable Q
      (ae_of_all _ fun ω₀ ↦ abs_le_testNorm hfn _)
  have hR : Tendsto (fun ν : {v : ℝ // 0 < v} ↦ C * Q * Real.exp (C * height ν.1 γ cstar 0 n) *
      ((1 + height ν.1 γ cstar 0 n) * h⁻¹ + Real.sqrt (γ * h) + (3 : ℝ) ^ (-(d * h / 2 : ℝ)))) l
      (𝓝 (C * Q * Real.exp (C * H) * ((1 + H) * h⁻¹ + Real.sqrt (γ * h) +
        (3 : ℝ) ^ (-(d * h / 2 : ℝ))))) := by
    have hc : Continuous fun x : ℝ ↦ C * Q * Real.exp (C * x) *
        ((1 + x) * h⁻¹ + Real.sqrt (γ * h) + (3 : ℝ) ^ (-(d * h / 2 : ℝ))) := by fun_prop
    exact (hc.tendsto H).comp hHt
  have key :=
    le_of_tendsto_of_tendsto hlim hR
    ((exjmain_eventually_molecular γ cstar (n + 2) one_pos).mono fun ν hν ↦
    H1 ν hν hG₀ f hf hfn)
  rw [div_eq_mul_inv, ← Real.sqrt_eq_rpow, neg_div]
  exact key

end ScalarMultifractal.Typical.Fluctuations
