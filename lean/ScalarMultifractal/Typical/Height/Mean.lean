module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import ScalarMultifractal.Typical.Height.Inviscid
public import ScalarMultifractal.Typical.Height.Trace
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Proof.Recurrence.Observations
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Equipartition.Dirichlet
import IntermittentField.Equipartition.EnergyMean
import IntermittentField.Inviscid.Cells.Structure
import LagrangianIntermittency.Frozen.dissipation_eq_sigmaBar_mul_vecDot_energyTensor
import LagrangianIntermittency.Frozen.dissipation_equipartition_two
import LagrangianIntermittency.Similarity.Moments.Small
import ScalarMultifractal.Thin.Trees.Viscosity

/-! # The mean of the energy of the cells (Proposition 10.8, Step 7)

Source: `sections/10b-heights.tex:79-82`, the display `e.ty.ht.mean`. The cell average `Ȳ` of the energy density `Y` satisfies
`E |Ȳ - 1| ≤ C γ^{1/4} |log γ|^{1/2}`: at `ν > 0` it is the energy density of `□_{m-2}` and the bound is Lemma 4.2 of
*Lagrangian intermittency*; at `ν = 0` it follows by Fatou's lemma along a sequence of viscosities. -/

public section

open MeasureTheory Filter Topology Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField LagrangianIntermittency
open scoped ENNReal

namespace ScalarMultifractal.Typical.Height

variable {d : ℕ}

/-- The cell average of the density of the trace is the average over the directions. -/
private theorem cellAvg_cellDensity_none {I : Set (Fin d → ℤ)} (hI : I.Finite) (A : I → Mat d) :
    (cellAvg I fun y ↦ cellDensity none (A y)) =
      (d : ℝ)⁻¹ * ∑ a : Fin d, cellAvg I fun y ↦ cellDensity (some (coordDirection a)) (A y) := by
  have := hI.fintype
  simp only [cellDensity_none, cellAvg, finsum_eq_sum_of_fintype, ← Finset.mul_sum, ← Finset.sum_div]
  rw [Finset.sum_comm, mul_div_assoc]

/-- The distance of the cell average at positive viscosity from one is measurable. -/
private theorem measurable_dist_one (M : ABKModel d) {n m k : ℤ} (hnm : n + 2 ≤ m) (hk : k = m - 2)
    (s : Option {ξ : Vec d // vecNorm ξ = 1}) : Measurable fun ω ↦ ENNReal.ofReal |(cellAvg (cellIndex d n k) fun y ↦
      cellDensity s (energyTensor M m (cube (latticePt n y) n) ω)) - 1| := by
  subst hk
  have h := measurable_cellAvg (finite_cellIndex d n (m - 2)) (f := fun y ω ↦
    cellDensity s (energyTensor M m (cube (latticePt n y) n) ω)) fun y ↦
      measurable_cellDensity (fun ξ ↦ (measurable_nonneg_energyTensor M hnm y ξ).1) s
  exact (continuous_abs.measurable.comp (h.sub_const 1)).ennreal_ofReal

/-- **The mean of the energy at positive viscosity**, in cell-average form. -/
theorem exists_viscous_mean (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ s : Option {ξ : Vec d // vecNorm ξ = 1}, ∀ n m : ℤ, n + 2 ≤ m →
      ∫⁻ ω, ENNReal.ofReal |(cellAvg (cellIndex d n (m - 2)) fun y ↦
          cellDensity s (energyTensor M m (cube (latticePt n y) n) ω)) - 1| ∂M.P.toMeasure ≤
        ENNReal.ofReal (C * γ ^ (1 / 4 : ℝ) * |Real.log γ| ^ (1 / 2 : ℝ)) := by
  obtain ⟨C, γ₀, hC, hγ₀, H⟩ := dissipation_equipartition_two d hd cstar hcstar
  refine ⟨C, γ₀, hC, hγ₀, fun γ hγ hle M hM hrot s n m hnm ↦ ?_⟩
  have key (ξ : {ξ : Vec d // vecNorm ξ = 1}) : ∫⁻ ω, ENNReal.ofReal |(cellAvg (cellIndex d n (m - 2)) fun y ↦
      cellDensity (some ξ) (energyTensor M m (cube (latticePt n y) n) ω)) - 1| ∂M.P.toMeasure ≤
        ENNReal.ofReal (C * γ ^ (1 / 4 : ℝ) * |Real.log γ| ^ (1 / 2 : ℝ)) := by
    refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_).trans (H γ hγ hle M hM hrot m ξ.1 ξ.2).2
    have hfin : Finite (cellIndex d (m - 2) m) := finite_cellIndex d _ _
    have hσ : sigmaBar M m ≠ 0 := (Annealed.sigmaBar M m).2.ne'
    refine le_of_eq_of_le ?_ (le_ciSup (Set.finite_range fun y : cellIndex d (m - 2) m ↦
      |dissipation M m (cube (latticePt (m - 2) y) (m - 2)) ξ.1 ω / sigmaBar M m - 1|).bddAbove
      ⟨0, Proof.recurrence_zero_mem_cellIndex d _ _⟩)
    dsimp only
    rw [TwoLevel.latticePt_zero, dissipation_eq_sigmaBar_mul_vecDot_energyTensor M m 0 (m - 2) (cube_sub_two_subset 0 m),
      mul_div_cancel_left₀ _ hσ, ← equi_cellAvg_energyTensor M m (m - 2) n (by omega) (by omega) ω ξ.1]
    rfl
  cases s with
  | some ξ => exact key ξ
  | none =>
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    calc _ ≤ ∫⁻ ω, ENNReal.ofReal (d : ℝ)⁻¹ * ∑ a : Fin d, ENNReal.ofReal |(cellAvg (cellIndex d n (m - 2)) fun y ↦
            cellDensity (some (coordDirection a)) (energyTensor M m (cube (latticePt n y) n) ω)) - 1| ∂M.P.toMeasure := by
          refine lintegral_mono fun ω ↦ ?_
          dsimp only
          rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ abs_nonneg _, ← ENNReal.ofReal_mul (by positivity),
            cellAvg_cellDensity_none (finite_cellIndex d n (m - 2))]
          refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_)
            (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)))
          rw [← abs_of_pos (inv_pos.2 hd0), ← abs_mul, abs_of_pos (inv_pos.2 hd0), Finset.sum_sub_distrib, mul_sub,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hd0.ne']
      _ ≤ ENNReal.ofReal (d : ℝ)⁻¹ * (d * ENNReal.ofReal (C * γ ^ (1 / 4 : ℝ) * |Real.log γ| ^ (1 / 2 : ℝ))) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun a _ ↦ measurable_dist_one M hnm rfl (some (coordDirection a))]
          refine mul_le_mul' le_rfl ((Finset.sum_le_card_nsmul _ _ _ fun a _ ↦ key (coordDirection a)).trans_eq ?_)
          rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hd0.ne',
            ENNReal.ofReal_one, one_mul]

open Thin.Block Thin.Trees in
/-- Along the sequence of viscosities the densities of the cells converge. -/
private theorem tendsto_cellDensity {M : ABKModel d} {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)}
    {ν : ℕ → {v : ℝ // 0 < v}} {ω : ℤ → ShellField d} {n : ℤ} {y : Fin d → ℤ}
    (h : ∀ ξ : Vec d, Tendsto (fun i ↦ cellEnergy (withNu M (ν i)) (fun _ : Unit ↦ ξ) (cube (latticePt n y) n) ω) atTop
      (𝓝 (quadForm (fun _ : Unit ↦ ξ) ((volume (cube (latticePt n y) n)).toReal⁻¹ • μ ω (cube (latticePt n y) n)))))
    (s : Option {ξ : Vec d // vecNorm ξ = 1}) :
    Tendsto (fun i ↦ cellDensity s (energyTensor (withNu M (ν i)) 0 (cube (latticePt n y) n) ω)) atTop
      (𝓝 (cellDensity s (cellTensor μ n y ω))) := by
  have key (ξ : {ξ : Vec d // vecNorm ξ = 1}) :
      Tendsto (fun i ↦ cellDensity (some ξ) (energyTensor (withNu M (ν i)) 0 (cube (latticePt n y) n) ω)) atTop
        (𝓝 (cellDensity (some ξ) (cellTensor μ n y ω))) := by
    have h1 := h ξ.1
    simp only [cellEnergy, quadForm, Fintype.sum_unique] at h1
    exact h1
  cases s with
  | some ξ => exact key ξ
  | none =>
    simp only [cellDensity_none]
    exact (tendsto_finsetSum _ fun a _ ↦ key (coordDirection a)).const_mul _

/-- The distance of a cell average from one is lower semicontinuous along a sequence. -/
private theorem dist_one_le_liminf {n k : ℤ} {a : ℕ → (Fin d → ℤ) → ℝ} {b : (Fin d → ℤ) → ℝ}
    (h : ∀ y : cellIndex d n k, Tendsto (fun i ↦ a i y) atTop (𝓝 (b y))) :
    ENNReal.ofReal |(cellAvg (cellIndex d n k) fun y ↦ b y) - 1| ≤
      liminf (fun i ↦ ENNReal.ofReal |(cellAvg (cellIndex d n k) fun y ↦ a i y) - 1|) atTop := by
  have hfin : Fintype (cellIndex d n k) := (finite_cellIndex d n k).fintype
  have h2 : Tendsto (fun i ↦ cellAvg (cellIndex d n k) fun y ↦ a i y) atTop (𝓝 (cellAvg (cellIndex d n k) fun y ↦ b y)) := by
    simp only [cellAvg, finsum_eq_sum_of_fintype]
    exact (tendsto_finsetSum _ fun y _ ↦ h y).div_const _
  exact ((ENNReal.continuous_ofReal.tendsto _).comp ((h2.sub_const 1).abs)).liminf_eq.symm.le

open Thin.Block Thin.Trees in
/-- **The mean of the energy at zero viscosity**, in cell-average form: `E |Ȳ - 1| ≤ C γ^{1/4} |log γ|^{1/2}`. -/
theorem exists_inviscid_mean (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ s : Option {ξ : Vec d // vecNorm ξ = 1}, ∀ n : ℤ, n ≤ -2 →
      ∫⁻ ω, ENNReal.ofReal |(cellAvg (cellIndex d n (-2)) fun y ↦ cellDensity s (cellTensor μ n y ω)) - 1|
          ∂M.P.toMeasure ≤
        ENNReal.ofReal (C * γ ^ (1 / 4 : ℝ) * |Real.log γ| ^ (1 / 2 : ℝ)) := by
  obtain ⟨C, γ₁, hC, hγ₁, H1⟩ := exists_viscous_mean d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, H2⟩ := exists_viscosity_sequence d hd cstar hcstar
  refine ⟨C, min γ₁ γ₂, hC, by positivity, fun γ hγ hle M hM hrot μ hμ s n hn ↦ ?_⟩
  obtain ⟨ν, -, hν⟩ := H2 γ hγ (hle.trans (min_le_right _ _)) M hM hrot μ hμ
  let F (i : ℕ) (ω : ℤ → ShellField d) : ℝ≥0∞ := ENNReal.ofReal |(cellAvg (cellIndex d n (-2)) fun y ↦
    cellDensity s (energyTensor (withNu M (ν i)) 0 (cube (latticePt n y) n) ω)) - 1|
  have hm (i : ℕ) : Measurable (F i) :=
    measurable_dist_one (withNu M (ν i)) (n := n) (m := 0) (k := -2) (by omega) (by norm_num) s
  have hF (i : ℕ) : ∫⁻ ω, F i ω ∂M.P.toMeasure ≤ ENNReal.ofReal (C * γ ^ (1 / 4 : ℝ) * |Real.log γ| ^ (1 / 2 : ℝ)) := by
    have h := H1 γ hγ (hle.trans (min_le_left _ _)) (withNu M (ν i)) hM hrot s n 0 (by omega)
    rw [show (0 : ℤ) - 2 = -2 by norm_num] at h
    exact h
  have hae : ∀ᵐ ω ∂M.P.toMeasure, ENNReal.ofReal |(cellAvg (cellIndex d n (-2)) fun y ↦
      cellDensity s (cellTensor μ n y ω)) - 1| ≤ liminf (fun i ↦ F i ω) atTop := by
    filter_upwards [hν] with ω hω
    exact dist_one_le_liminf (a := fun i y ↦ cellDensity s (energyTensor (withNu M (ν i)) 0 (cube (latticePt n y) n) ω))
      (b := fun y ↦ cellDensity s (cellTensor μ n y ω)) fun y ↦ tendsto_cellDensity
        (fun ξ ↦ hω Unit (fun _ ↦ ξ) n y.1 (ivcells_cell_subset hn y.2)) s
  exact (lintegral_mono_ae hae).trans ((lintegral_liminf_le hm).trans
    (liminf_le_of_frequently_le' (.of_forall hF)))

/-- The bound for the mean tends to zero with `γ`. -/
theorem exists_rate_le {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → C * γ ^ (1 / 4 : ℝ) * |Real.log γ| ^ (1 / 2 : ℝ) ≤ ε := by
  obtain ⟨γ₀, hγ₀, H⟩ := limomA_small_quarter (C := C / (2 * ε)) (by positivity)
  refine ⟨γ₀, hγ₀, fun γ hγ hle ↦ ?_⟩
  have h := mul_le_mul_of_nonneg_left (H γ hγ hle) (show 0 ≤ 2 * ε by positivity)
  calc _ = 2 * ε * (C / (2 * ε) * γ ^ (1 / 4 : ℝ) * |Real.log γ| ^ (1 / 2 : ℝ)) := by field_simp
    _ ≤ _ := h
    _ = ε := by ring

end ScalarMultifractal.Typical.Height
