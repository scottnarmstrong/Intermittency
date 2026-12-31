module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import ScalarMultifractal.Typical.Height.Inviscid
import AnomalousScaling.Exports.MatrixOperatorNormP3
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Proof.Recurrence.Observations
import IntermittentField.Exponents.Joining.Main.Limit
import IntermittentField.Frozen.tendsto_cubeMatrix_inviscidCellMatrix
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Inviscid.Cells.Structure
import IntermittentField.Variance.Main.Cells
import IntermittentField.Variance.Main.Middle
import IntermittentField.Zero.Comparison.Energy
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import ScalarMultifractal.OrderOne.Inviscid.Transfer
import ScalarMultifractal.Thin.Trees.Viscosity
import ScalarMultifractal.Typical.Fluctuations.EnergyMoments
import ScalarMultifractal.Typical.Fluctuations.EnergyViscous
import ScalarMultifractal.Typical.Fluctuations.Startup
import ScalarMultifractal.Typical.Height.Gradient
import ScalarMultifractal.Typical.Height.Limits

/-! # The energy and the gradient of the cells (Lemma 10.10)

Source: `sections/10b-heights.tex:105-120`. At zero viscosity the energy density `μ_ξ(Q) / |Q|` of
the cells is close to `e^{-H} |𝔹_Q ξ|^2` in mean. The estimate at positive viscosity passes to the
limit: the energies converge in `L^1`, the matrices almost surely, and Fatou's lemma applies along a
sequence of viscosities which tends to zero. -/

public section

open MeasureTheory Filter Topology Homogenization Homogenization.Book.Ch02 AnomalousScaling
  IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace ScalarMultifractal.Typical.Fluctuations

variable {d : ℕ}

/-- Fatou's lemma for the average distance of two families of cells, one of which is approximated in
`L^1`. -/
private theorem lintegral_cellAvg_dist_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {I : Set (Fin d → ℤ)} (hI : I.Finite)
    (hne : I.Nonempty) {y b : I → Ω → ℝ} {u v e : ℕ → I → Ω → ℝ} {B : ℕ → ℝ} {B₀ : ℝ}
    (my : ∀ i, AEMeasurable (y i) P)
    (mv : ∀ k i, AEMeasurable (v k i) P) (me : ∀ k i, AEMeasurable (e k i) P)
    (he : ∀ k i ω, |y i ω - u k i ω| ≤ e k i ω)
    (h1 : ∀ i, Tendsto (fun k ↦ ∫⁻ ω, ENNReal.ofReal (e k i ω) ∂P) atTop (𝓝 0))
    (h2 : ∀ᶠ k in atTop, ∫⁻ ω, ENNReal.ofReal (cellAvg I fun i ↦ |u k i ω - v k i ω|) ∂P ≤
      ENNReal.ofReal (B k))
    (h3 : ∀ᵐ ω ∂P, ∀ i, Tendsto (fun k ↦ v k i ω) atTop (𝓝 (b i ω))) (hB : Tendsto B atTop (𝓝 B₀)) :
    AEMeasurable (fun ω ↦ cellAvg I fun i ↦ |y i ω - b i ω|) P ∧
      ∫⁻ ω, ENNReal.ofReal (cellAvg I fun i ↦ |y i ω - b i ω|) ∂P ≤ ENNReal.ofReal B₀ := by
  have := hI.fintype
  have : Nonempty I := hne.to_subtype
  have mb (i : I) : AEMeasurable (b i) P :=
    aemeasurable_of_tendsto_metrizable_ae atTop (fun k ↦ mv k i) (h3.mono fun ω h ↦ h i)
  refine ⟨gndesc_aemeasurable_cellAvg hI fun i ↦
    continuous_abs.measurable.comp_aemeasurable ((my i).sub (mb i)), ?_⟩
  have he0 (k i ω) : 0 ≤ e k i ω := (abs_nonneg _).trans (he k i ω)
  have mF (k : ℕ) : AEMeasurable (fun ω ↦ ENNReal.ofReal (cellAvg I fun i ↦ |y i ω - v k i ω|)) P :=
    (gndesc_aemeasurable_cellAvg hI fun i ↦
      continuous_abs.measurable.comp_aemeasurable ((my i).sub (mv k i))).ennreal_ofReal
  have hlim : ∀ᵐ ω ∂P, ENNReal.ofReal (cellAvg I fun i ↦ |y i ω - b i ω|) ≤
      liminf (fun k ↦ ENNReal.ofReal (cellAvg I fun i ↦ |y i ω - v k i ω|)) atTop := by
    filter_upwards [h3] with ω hω
    have h4 : Tendsto (fun k ↦ cellAvg I fun i ↦ |y i ω - v k i ω|) atTop
      (𝓝 (cellAvg I fun i ↦ |y i ω - b i ω|)) := by
      simp only [crvar2_cellAvg_eq]
      exact (tendsto_finsetSum _ fun i _ ↦ ((hω i).const_sub _).abs).const_mul _
    exact ((ENNReal.continuous_ofReal.tendsto _).comp h4).liminf_eq.symm.le
  let E (k : ℕ) : ℝ≥0∞ := ENNReal.ofReal (Fintype.card I : ℝ)⁻¹ * ∑ i, ∫⁻ ω, ENNReal.ofReal
    (e k i ω) ∂P
  have hE : Tendsto E atTop (𝓝 0) := by
    have h5 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (Fintype.card I : ℝ)⁻¹)
      (tendsto_finsetSum Finset.univ fun i _ ↦ h1 i) (.inr ENNReal.ofReal_ne_top)
    rwa [Finset.sum_const_zero, mul_zero] at h5
  have hk (k : ℕ) : ∫⁻ ω, ENNReal.ofReal (cellAvg I fun i ↦ |y i ω - v k i ω|) ∂P ≤
      E k + ∫⁻ ω, ENNReal.ofReal (cellAvg I fun i ↦ |u k i ω - v k i ω|) ∂P := by
    have h6 : ∫⁻ ω, ENNReal.ofReal (cellAvg I fun i ↦ e k i ω) ∂P = E k := by
      simp only [crvar2_cellAvg_eq, E]
      rw [← lintegral_finsetSum' _ fun i _ ↦ (me k i).ennreal_ofReal,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun ω ↦ ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun i _ ↦ he0 k i ω]
    rw [← h6, ← lintegral_add_left' (gndesc_aemeasurable_cellAvg hI fun i ↦ me k i).ennreal_ofReal]
    refine lintegral_mono fun ω ↦ ?_
    simp only [crvar2_cellAvg_eq]
    rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ he0 k i ω))
      (by positivity), ← mul_add,
      ← Finset.sum_add_distrib]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
      ?_) (by positivity))
    exact (abs_sub_le _ (u k i ω) _).trans (add_le_add (he k i ω) le_rfl)
  have hS : Tendsto (fun k ↦ E k + ENNReal.ofReal (B k)) atTop (𝓝 (ENNReal.ofReal B₀)) := by
    simpa using hE.add ((ENNReal.continuous_ofReal.tendsto _).comp hB)
  calc _ ≤ ∫⁻ ω, liminf (fun k ↦ ENNReal.ofReal (cellAvg I fun i ↦ |y i ω - v k i ω|)) atTop ∂P :=
         lintegral_mono_ae hlim
    _ ≤ liminf (fun k ↦ ∫⁻ ω, ENNReal.ofReal (cellAvg I fun i ↦ |y i ω - v k i ω|) ∂P) atTop :=
      lintegral_liminf_le' mF
    _ ≤ liminf (fun k ↦ E k + ENNReal.ofReal (B k)) atTop :=
        liminf_le_liminf (h2.mono fun k h ↦ (hk k).trans (add_le_add le_rfl h))
    _ = _ := hS.liminf_eq

/-- **Lemma 10.10 of *The multifractal structure*** (energy and gradient, `l.ty.energy`,
`e.ty.energy`). There are `γ₃ > 0` and `C` which depend only on the data `d`, `c_*`, `κ`, such that
for every law of the shells, every `γ ∈ (0, γ₃]`, every `N ≥ 2`, at `ν = 0`, and every unit vector
`ξ`, `E ⨍_{Q ∈ 𝒞_{-N}(A_*)} |Y_Q - e^{-H} |𝔹_Q ξ|^2| ≤ C e^{C H} (γ^{1/8} + H / h)`, `H = (N - 2) γ
log 3`, `h = blockLength κ γ`.

Clauses: `μ` is the matrix energy measure of `A = □_0` at `ν = 0`, `Y_Q = μ_ξ(Q) / |Q|` is
`ξ · (|Q|^{-1} μ(Q)) ξ`; `cellIndex d (-N) (-2)` lists the cells of scale `-N` in `A_* = □_{-2}`;
`inviscidCellMatrix 0 · (-N)` is `𝔹_Q` at `ν = 0`. The average is integrable, so the expectation
does not have the junk value zero. -/
theorem energy_gradient (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ C γ₃ : ℝ, 0 < C ∧ 0 < γ₃ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₃ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ N : ℕ, 2 ≤ N → ∀ ξ : Vec d, vecNorm ξ = 1 →
        let h : ℝ := blockLength κ γ
        let H : ℝ := ((N : ℝ) - 2) * γ * Real.log 3
        let Q : (Fin d → ℤ) → Set (Vec d) := fun y ↦ cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))
        let D : (ℤ → ShellField d) → ℝ := fun ω ↦ cellAvg (cellIndex d (-(N : ℤ)) (-2)) fun y ↦
          |vecDot ξ (matVecMul ((volume (Q y)).toReal⁻¹ • μ ω (Q y)) ξ) -
            Real.exp (-H) *
              vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω) ξ) ^
              2|
        Integrable D M.P.toMeasure ∧
        ∫ ω, D ω ∂M.P.toMeasure ≤ C * Real.exp (C * H) * (γ ^ (1 / 8 : ℝ) + H / h) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C, γ₁, hC, hγ₁, H1⟩ := exists_viscous_energy d hd cstar hcstar κ hκ
  obtain ⟨γ₂, hγ₂, H2⟩ := tendsto_cubeMatrix_inviscidCellMatrix d hd cstar hcstar
  obtain ⟨γ₃, hγ₃, H3⟩ := zcomp_tendsto_errY d hd cstar hcstar
  obtain ⟨γ₄, hγ₄, H4⟩ := Height.exists_inviscid_measurable_nonneg d hd cstar hcstar
  obtain ⟨γ₅, hγ₅, -, H5⟩ := Height.exists_threshold hκ.1 1 1 one_pos
  refine ⟨C, min γ₁ (min γ₂ (min γ₃ (min γ₄ γ₅))), hC, by positivity,
    fun γ hγ hle M hM hrot μ hμ N hN ξ hξ ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨l1, l2, l3, l4, l5⟩ := hle
  intro h H Q D
  have hh : 1 ≤ h := (H5 γ hγ l5).1
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hH : 0 ≤ H := mul_nonneg (mul_nonneg (by linarith) hγ.le) (Real.log_nonneg (by norm_num))
  set n : ℤ := -(N : ℤ) with hn
  have hn2 : n ≤ -2 := by omega
  have hsub (y : cellIndex d n (-2)) : cube (latticePt n y.1) n ⊆ cube 0 0 :=
    ivcells_cell_subset hn2 y.2
  have hfin := finite_cellIndex d n (-2)
  have hne : (cellIndex d n (-2)).Nonempty := ⟨0, Proof.recurrence_zero_mem_cellIndex d _ _⟩
  have := hfin.fintype
  have : Countable (cellIndex d n (-2)) := Finite.to_countable
  have := ivlim_neBot
  obtain ⟨ν, hν⟩ := exists_seq_tendsto (comap (Subtype.val : {v : ℝ // 0 < v} → ℝ) (𝓝[>] 0))
  have hHt := OrderOne.Inviscid.tendsto_height_nu γ cstar (m := 0) (l := n) (by omega)
  have hHe : γ * (((0 : ℤ) : ℝ) - (n : ℝ) - 2) * Real.log 3 =
    H := by simp only [hn, H]; push_cast; ring
  rw [hHe] at hHt
  replace hHt := hHt.comp hν
  have hexp : Tendsto (fun k ↦ Real.exp (-height (ν k).1 γ cstar 0 n)) atTop (𝓝 (Real.exp (-H))) :=
    (Real.continuous_exp.tendsto _).comp hHt.neg
  have key := lintegral_cellAvg_dist_le (P := M.P.toMeasure) hfin hne
    (y := fun y ω ↦ Height.cellDensity (some ⟨ξ, hξ⟩) (Height.cellTensor μ n y ω))
    (b := fun y ω ↦ Real.exp (-H) * vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt n y) n ω) ξ)
      ^ 2)
    (u := fun k y ω ↦
      Height.cellDensity (some ⟨ξ, hξ⟩)
    (energyTensor (Thin.Trees.withNu M (ν k)) 0 (cube (latticePt n y) n) ω))
    (v := fun k y ω ↦ Real.exp (-height (ν k).1 γ cstar 0 n) *
      vecNorm (matVecMul (cubeMatrix (ν k).2 0 0 (cube (latticePt n y) n) ω) ξ) ^ 2)
    (e := fun k y ω ↦ zcomp_errY M 0 μ (n, y.1) (ν k) ω)
    (B := fun k ↦ C * Real.exp (C * height (ν k).1 γ cstar 0 n) *
      (γ ^ (1 / 8 : ℝ) + height (ν k).1 γ cstar 0 n / h))
    (B₀ := C * Real.exp (C * H) * (γ ^ (1 / 8 : ℝ) + H / h))
    (fun y ↦ ((H4 γ hγ l4 M hM hrot μ hμ (some ⟨ξ, hξ⟩)).1 n y).aemeasurable)
    (fun k y ↦ ((measurable_sq_column ξ).comp_aemeasurable
      (aemeasurable_cell (Thin.Trees.withNu M (ν k)) (n := n) (s := 0) (by omega) y)).const_mul _)
    (fun k y ↦ (zcomp_measurable_errY M 0 μ hμ.2.1 (n, y.1) (hsub y) (ν k)).aemeasurable)
    (fun k y ω ↦ ?_) (fun y ↦ ?_) ?_ ?_ ?_
  · obtain ⟨mD, bD⟩ := key
    change AEMeasurable D M.P.toMeasure at mD
    change ∫⁻ ω, ENNReal.ofReal (D ω) ∂M.P.toMeasure ≤ _ at bD
    have hD0 (ω) : 0 ≤ D ω := by
      simp only [D, crvar2_cellAvg_eq]
      positivity
    have hB0 : 0 ≤ C * Real.exp (C * H) * (γ ^ (1 / 8 : ℝ) + H / h) := by positivity
    refine ⟨⟨mD.aestronglyMeasurable, ?_⟩, ?_⟩
    · rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hD0)]
      exact bD.trans_lt ENNReal.ofReal_lt_top
    · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hD0) mD.aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal hB0 bD
  · rw [abs_sub_comm]
    have h1 := abs_vecDot_matVecMul_le_matrixOperatorNorm_mul_vecNormSq
      (energyTensor (Thin.Trees.withNu M (ν k)) 0 (cube (latticePt n y) n) ω -
        Height.cellTensor μ n y ω) ξ
    rw [← vecNorm_sq_eq_vecNormSq, hξ, one_pow, mul_one] at h1
    refine le_of_eq_of_le ?_ h1
    congr 1
    change vecDot ξ _ - vecDot ξ _ = _
    simp only [vecDot, matVecMul, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]
  · have h1 := (H3 γ hγ l3 M hM hrot 0 μ hμ n y.1 (hsub y) 1 one_pos).comp hν
    simpa only [Function.comp_def, Real.rpow_one] using h1
  · filter_upwards [hν.eventually (exjmain_eventually_molecular γ cstar (n + 2) one_pos)] with k hk
    exact H1 γ hγ l1 (Thin.Trees.withNu M (ν k)) hM hrot n 0 (by omega) hk ⟨ξ, hξ⟩
  · filter_upwards [ae_all_iff.2 fun y : cellIndex d n (-2) ↦
      (H2 γ hγ l2 M hM hrot 0 n y.1 (hsub y)).1] with ω hω y
    have hc : Continuous fun A : Mat d ↦ vecNorm (matVecMul A ξ) ^ 2 := continuous_sq_column ξ
    exact hexp.mul ((hc.tendsto _).comp ((hω y).comp hν))
  · have hc : Continuous fun x : ℝ ↦ C * Real.exp (C * x) * (γ ^ (1 / 8 : ℝ) + x / h) := by fun_prop
    exact (hc.tendsto H).comp hHt

end ScalarMultifractal.Typical.Fluctuations
