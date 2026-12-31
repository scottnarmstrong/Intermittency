module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import ScalarMultifractal.Thin.Trees.Infinite
public import ScalarMultifractal.Thin.Trees.Reindex
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Corollaries.DissPair.Nest
import ScalarMultifractal.Cells.Mass
import ScalarMultifractal.Pressure.Energy.Compare
import ScalarMultifractal.Thin.Trees.Finite
import ScalarMultifractal.Thin.Trees.Limit
import ScalarMultifractal.Thin.Trees.RareCells
import ScalarMultifractal.Thin.Trees.Select
import ScalarMultifractal.Thin.Trees.Viscosity

/-! # Infinite trees at viscosity zero, near one exponent (Lemma 9.9, Steps 4–5)

Source: `sections/09-thin.tex:110-112`. Along a sequence `ν_i ↓ 0` with heights `J_i → ∞`, outside events
of small probability the exceptional leaves carry little energy at `ν = 0`, hence at `ν_i` for large `i`,
as the energies of the cells converge. If this holds for infinitely many `i`, the finite trees at `ν_i`
give an infinite tree at `ν = 0`. The depth `k` of the leaves is arbitrary. -/

public section

open MeasureTheory Filter Topology Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField ScalarMultifractal.Thin.Block
open scoped ENNReal NNReal

namespace ScalarMultifractal.Thin.Trees

variable {d : ℕ} {ι : Type} [Fintype ι]

/-- The energy densities of the lattice cells for a matrix measure. -/
@[expose] noncomputable def massArray (S₀ : ι → Vec d) (A : VectorMeasure (Vec d) (Mat d)) (n : ℤ)
    (y : Fin d → ℤ) : ℝ :=
  quadForm S₀ ((volume (cube (latticePt n y) n)).toReal⁻¹ • A (cube (latticePt n y) n))

private theorem quadForm_smul (S₀ : ι → Vec d) (c : ℝ) (A : Mat d) :
    quadForm S₀ (c • A) = c * quadForm S₀ A := by
  simp only [quadForm_eq_sum, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ by ring

private theorem volume_toReal (c : Vec d) (n : ℤ) : (volume (cube c n)).toReal = ((3 : ℝ) ^ n) ^ d := by
  rw [Cells.volume_cube_eq_ofReal, ENNReal.toReal_ofReal (by positivity), mul_comm,
    Real.rpow_mul_natCast (by norm_num), Real.rpow_intCast]

theorem massArray_eq (S₀ : ι → Vec d) (A : VectorMeasure (Vec d) (Mat d)) (n : ℤ) (y : Fin d → ℤ) :
    massArray S₀ A n y = (((3 : ℝ) ^ n) ^ d)⁻¹ * quadForm S₀ (A (cube (latticePt n y) n)) := by
  rw [massArray, quadForm_smul, volume_toReal]

open Classical in
/-- If the trace on the exceptional leaves is small, their part of the energy of `A_*` is small. -/
private theorem sum_massArray_le {S₀ : ι → Vec d}
    (hdom : ∀ A : Mat d, A.PosSemidef → quadForm S₀ A ≤ Matrix.trace A)
    {A : VectorMeasure (Vec d) (Mat d)} (hA : ∀ E, MeasurableSet E → (A E).PosSemidef) {η : ℝ}
    (hη : η < quadForm S₀ (A (cube 0 (-2)))) (k : ℕ) (Z : (Fin d → ℤ) → Prop)
    (h : ∑ y ∈ (cellFin d (-((k : ℤ) + 2)) (-2)).filter Z,
      Matrix.trace (A (cube (latticePt (-((k : ℤ) + 2)) y) (-((k : ℤ) + 2)))) ≤ η / 8) :
    ∑ y ∈ (cellFin d (-((k : ℤ) + 2)) (-2)).filter Z, massArray S₀ A (-((k : ℤ) + 2)) y ≤
      (cellFin d (-((k : ℤ) + 2)) (-2)).card * massArray S₀ A (-2) 0 / 8 := by
  set v : ℝ := (((3 : ℝ) ^ (-((k : ℤ) + 2))) ^ d)⁻¹ with hv
  have hv0 : 0 < v := by positivity
  have h1 : ((cellFin d (-((k : ℤ) + 2)) (-2)).card : ℝ) * massArray S₀ A (-2) 0 =
      v * quadForm S₀ (A (cube 0 (-2))) := by
    rw [massArray_eq, dpair_latticePt_zero, ← mul_assoc, card_cellFin d (by lia)]
    congr 1
    have h2 : (3 : ℝ) ^ (-((k : ℤ) + 2)) = ((3 : ℝ) ^ k)⁻¹ * 3 ^ (-2 : ℤ) := by
      rw [neg_add, zpow_add₀ three_ne_zero, zpow_neg, zpow_natCast]
    rw [hv, show (-2 - -((k : ℤ) + 2)).toNat = k by lia, h2, mul_pow, mul_inv, inv_pow, inv_inv,
      mul_comm d k, pow_mul]
    push_cast
    rfl
  rw [h1, Finset.sum_congr rfl fun y _ ↦ massArray_eq S₀ A _ y, ← Finset.mul_sum, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hv0.le
  refine (Finset.sum_le_sum fun y _ ↦ hdom _ (hA _ (cube_isDomain _ _).1.measurableSet)).trans ?_
  linarith only [h, hη]

/-- **Infinite trees at viscosity zero near one exponent.** -/
theorem exists_ae_infinite_trees (ι : Type) [Fintype ι] (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ K A₀ : ℝ, 1 ≤ K ∧ ∀ θ L β B x₀ : ℝ, 0 < θ → 0 < L → 0 < β → 0 < B → A₀ ≤ θ * L →
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)),
    (let Y := fun ω ↦ Real.exp (-L) • ((MatrixChaos.brownianSL hG₀ L.toNNReal ω).transpose *
        MatrixChaos.brownianSL hG₀ L.toNNReal ω)
      ∀ S : ι → Vec d, slopeSq S = 1 → ∀ σ, σ = x₀ - 4 * θ ∨ σ = x₀ + 4 * θ → ENNReal.ofReal (100 * 3 ^ d * β) ≤
        P₀ {ω | Real.exp ((σ - θ / 2) * L) ≤ quadForm S (Y ω) ∧
          quadForm S (Y ω) ≤ Real.exp ((σ + θ / 2) * L) ∧ MatrixChaos.frobNorm (Y ω) ≤ B}) →
    ∃ (b : ℕ) (η₃ γ₀ : ℝ), 0 < η₃ ∧ 0 < γ₀ ∧
    ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
    ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
    (∀ᵐ ω ∂M.P.toMeasure, ∀ E, MeasurableSet E → (μ ω E).PosSemidef) →
    ∀ N : ℕ, 1 ≤ N → |γ * N * Real.log 3 - L| ≤ η₃ →
    ∀ S₀ : ι → Vec d, 0 < slopeSq S₀ → (∀ A : Mat d, A.PosSemidef → quadForm S₀ A ≤ Matrix.trace A) →
      ∀ᵐ ω ∂M.P.toMeasure, 0 < quadForm S₀ (μ ω (cube 0 (-2))) →
        ∃ r ≤ -2 - (b : ℤ) - 4, ∃ zR : Fin d → ℤ, closure (cube (latticePt r zR) r) ⊆ cube 0 (-2) ∧
          0 < massArray S₀ (μ ω) r zR ∧
          ∀ e ∈ {e : ℝ | |e - x₀| ≤ θ ∧ |e| * |γ * N * Real.log 3 - L| ≤ θ * L / 2},
            ∃ Tr, ∀ J, IsCellTree (massArray S₀ (μ ω)) N ⌊β * 3 ^ (d * N)⌋₊ b K (Real.exp (8 * θ * L))
              (γ * e) r zR J Tr := by
  classical
  obtain ⟨c₁, K, A₀, hc₁, hK, H⟩ := exists_finite_trees ι d hd cstar hc
  refine ⟨K, A₀, hK, fun θ L β B x₀ hθ hL hβ hB hA₀ Ω₀ _ P₀ _ G₀ hG₀ hband ↦ ?_⟩
  obtain ⟨b, k₀, c, C₀, η₃, γ₁, hc0, hC₀, hη₃, hγ₁, H⟩ := H θ L β B x₀ hθ hL hβ hB hA₀ Ω₀ P₀ G₀ hG₀ hband
  obtain ⟨γ₂, hγ₂, Hν⟩ := exists_viscosity_sequence d hd cstar hc
  obtain ⟨γ₃, hγ₃, Hr⟩ := exists_lintegral_rare_cells_le d hd cstar hc hc0
  refine ⟨b, η₃, min γ₁ (min γ₂ γ₃), hη₃, by positivity,
    fun γ M hM hR hγ μ hμ hpsd N hN1 hN S₀ hS₀ hdom ↦ ?_⟩
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  obtain ⟨ν, hν₁, hν₂⟩ := Hν γ hγ0 (hγ.trans ((min_le_right _ _).trans (min_le_left _ _))) M hM hR μ hμ
  have Hr := Hr γ hγ0 (hγ.trans ((min_le_right _ _).trans (min_le_right _ _))) M hM hR μ hμ C₀
  set P := M.P.toMeasure with hP
  set Conc : (ℤ → ShellField d) → Prop := fun ω ↦
    ∃ r ≤ -2 - (b : ℤ) - 4, ∃ zR : Fin d → ℤ, closure (cube (latticePt r zR) r) ⊆ cube 0 (-2) ∧
      0 < massArray S₀ (μ ω) r zR ∧
      ∀ e ∈ {e : ℝ | |e - x₀| ≤ θ ∧ |e| * |γ * N * Real.log 3 - L| ≤ θ * L / 2},
        ∃ Tr, ∀ J, IsCellTree (massArray S₀ (μ ω)) N ⌊β * 3 ^ (d * N)⌋₊ b K (Real.exp (8 * θ * L))
          (γ * e) r zR J Tr with hConc
  -- the exceptional set of a level `η` is null
  have key (η : ℝ) (hη : 0 < η) : P {ω | η < quadForm S₀ (μ ω (cube 0 (-2))) ∧ ¬Conc ω} = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
    rw [zero_add]
    have hε' : (0 : ℝ) < ε := hε
    obtain ⟨k, hk, hk₀⟩ := ((Hr (ε * (η / 8)) hC₀ (by positivity)).and (eventually_ge_atTop k₀)).exists
    -- the heights
    let J (i : ℕ) : ℕ := (i - (k + b + 4)) / N
    have hJ : Tendsto J atTop atTop :=
      (Nat.tendsto_div_const_atTop (by omega)).comp (tendsto_sub_atTop_nat _)
    have hmol : ∀ᶠ i in atTop, ∀ r : ℤ, -((k : ℤ) + 2) - b - 4 ≤ r → r ≤ -2 →
        molecularRatio (withNu M (ν i)).nu γ cstar (r - J i * N + 2) ≤ η₃ := by
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const hη₃,
        eventually_ge_atTop (k + b + 4)] with i hi₁ hi₂ r hr _
      refine (hν₁ i _ ?_).trans hi₁
      have h1 : J i * N ≤ i - (k + b + 4) := Nat.div_mul_le_self _ _
      have h2 : ((J i : ℤ) * N) ≤ i - (k + b + 4) := by
        have := (Int.ofNat_le.2 h1)
        push_cast [Nat.cast_sub hi₂] at this
        exact this
      lia
    -- the exceptional leaves
    obtain ⟨Bad, hBad⟩ := (hmol.mono fun i hi ↦
      H γ (withNu M (ν i)) hM hR (hγ.trans (min_le_left _ _)) (J i) N k hk₀ hN hi).choice
    let g (i : ℕ) (ω : ℤ → ShellField d) : ℝ≥0∞ := ∑ y ∈ cellFin d (-((k : ℤ) + 2)) (-2),
      (toMeasurable P (Bad i y)).indicator (fun ω ↦ ENNReal.ofReal
        (Matrix.trace (μ ω (cube (latticePt (-((k : ℤ) + 2)) y) (-((k : ℤ) + 2)))))) ω
    let G (i : ℕ) : Set (ℤ → ShellField d) := {ω | ENNReal.ofReal (η / 8) ≤ g i ω}
    have hg (i : ℕ) : Measurable (g i) := Finset.measurable_fun_sum _ fun y _ ↦
      (Pressure.Energy.measurable_energyCellMass hμ.2.1 none
        (cube_isDomain _ _).1.measurableSet).indicator (measurableSet_toMeasurable _ _)
    have hη8 : 0 < η / 8 := by positivity
    have hG : ∀ᶠ i in atTop, P (G i) ≤ ε := by
      filter_upwards [hBad] with i hi
      have h1 := hk (fun y ↦ toMeasurable P (Bad i y)) (fun y ↦ measurableSet_toMeasurable _ _)
        ((Finset.sum_congr rfl fun y _ ↦ measure_toMeasurable _).trans_le hi.1)
      refine (meas_ge_le_lintegral_div (hg i).aemeasurable (ENNReal.ofReal_pos.2 hη8).ne'
        ENNReal.ofReal_ne_top).trans ((ENNReal.div_le_div_right h1 _).trans_eq ?_)
      rw [← ENNReal.ofReal_div_of_pos hη8, mul_div_cancel_right₀ _ hη8.ne', ENNReal.ofReal_coe_nnreal]
    refine measure_le_of_eventually_mem hG ?_
    filter_upwards [hν₂, hpsd] with ω hω hA hωη
    by_contra hcon
    refine hωη.2 ?_
    have hpos : 0 < massArray S₀ (μ ω) (-2) 0 := by
      rw [massArray_eq, dpair_latticePt_zero]
      exact mul_pos (by positivity) (hη.trans hωη.1)
    have hF (n : ℤ) (y : Fin d → ℤ) (hy : cube (latticePt n y) n ⊆ cube 0 0) :
        Tendsto (fun i ↦ cellArray (withNu M (ν i)) S₀ ω n y) atTop (𝓝 (massArray S₀ (μ ω) n y)) :=
      hω ι S₀ n y hy
    refine exists_trees_of_frequently (k := k) hF hJ hc₁ hpos ?_
    refine ((not_eventually.1 hcon).and_eventually
      (hBad.and (eventually_bad_small hF hpos k fun i y ↦ ω ∈ Bad i y))).mono fun i ⟨hi₁, hi₂, hi₃, hi₄⟩ ↦ ?_
    have hcell : cellArray (withNu M (ν i)) S₀ ω (-2) 0 =
        cellEnergy (withNu M (ν i)) S₀ (cube 0 (-2)) ω := by rw [cellArray, dpair_latticePt_zero]
    -- the trace on the exceptional leaves
    have h1 : ∑ y ∈ (cellFin d (-((k : ℤ) + 2)) (-2)).filter fun y ↦ ω ∈ Bad i y,
        Matrix.trace (μ ω (cube (latticePt (-((k : ℤ) + 2)) y) (-((k : ℤ) + 2)))) ≤ η / 8 := by
      refine (ENNReal.ofReal_le_ofReal_iff hη8.le).1 (le_trans ?_ (not_le.1 hi₁).le)
      rw [ENNReal.ofReal_sum_of_nonneg fun y _ ↦ (hA _ (cube_isDomain _ _).1.measurableSet).trace_nonneg,
        Finset.sum_filter]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      split_ifs with hy
      · rw [Set.indicator_of_mem (subset_toMeasurable _ _ hy)]
      · exact zero_le
    have h2 := hi₄ (sum_massArray_le hdom hA hωη.1 k _ h1)
    rw [hcell] at hi₃ h2 ⊢
    obtain ⟨r, hr, zR, hR', hc', hT⟩ := hi₂.2 ω S₀ hS₀ hi₃ h2
    exact ⟨r, hr, zR, hR', hc', fun e he ↦ hT e he.1 he.2⟩
  have hun : {ω | 0 < quadForm S₀ (μ ω (cube 0 (-2))) ∧ ¬Conc ω} ⊆
      ⋃ j : ℕ, {ω | 1 / ((j : ℝ) + 1) < quadForm S₀ (μ ω (cube 0 (-2))) ∧ ¬Conc ω} := by
    rintro ω ⟨h1, h2⟩
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt h1
    exact Set.mem_iUnion.2 ⟨j, hj, h2⟩
  have hnull := measure_mono_null hun (measure_iUnion_null fun j ↦ key _ (by positivity))
  refine (ae_iff.2 (measure_mono_null (fun ω hω ↦ ?_) hnull) : ∀ᵐ ω ∂P, _ → Conc ω)
  exact not_imp.1 hω

end ScalarMultifractal.Thin.Trees
