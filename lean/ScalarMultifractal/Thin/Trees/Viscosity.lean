module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import ScalarMultifractal.Thin.Block.Main
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Inviscid.Limit.Dict
import IntermittentField.Zero.Comparison.Energy

/-! # A sequence of viscosities (Lemma 9.9, Step 5)

Source: `sections/09-thin.tex:112`. There is a sequence `ν_i ↓ 0` along which, almost surely, the energy
densities of all the cells of `D` converge to those of the energy measure, and along which the molecular
ratios at the scales `≥ -i` tend to zero. -/

public section

open MeasureTheory Filter Topology Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField ScalarMultifractal.Thin.Block
open scoped ENNReal NNReal

namespace ScalarMultifractal.Thin.Trees

variable {d : ℕ}

/-- The same laws with the viscosity `ν`. -/
@[expose] def withNu (M : ABKModel d) (ν : {v : ℝ // 0 < v}) : ABKModel d :=
  { M with nu := ν.1, nu_pos := ν.2 }

private theorem tendsto_molecularRatio (γ cstar : ℝ) (m : ℤ) :
    Tendsto (fun ν : {v : ℝ // 0 < v} ↦ molecularRatio ν.1 γ cstar m)
      (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
  have h : Tendsto (fun ν : ℝ ↦ molecularRatio ν γ cstar m) (𝓝 0) (𝓝 (molecularRatio 0 γ cstar m)) := by
    unfold molecularRatio
    exact Continuous.tendsto (by fun_prop) 0
  have h0 : molecularRatio 0 γ cstar m = 0 := by simp [molecularRatio]
  rw [h0] at h
  exact (h.mono_left nhdsWithin_le_nhds).comp tendsto_comap

/-- The energy density of a cell converges if the error of the energy tensor tends to zero. -/
private theorem tendsto_cellEnergy {ι : Type} [Fintype ι] (M : ABKModel d)
    (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)) (S₀ : ι → Vec d) (s : ℤ × (Fin d → ℤ))
    (ν : ℕ → {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    (h : Tendsto (fun i ↦ zcomp_errY M 0 μ s (ν i) ω) atTop (𝓝 0)) :
    Tendsto (fun i ↦ cellEnergy (withNu M (ν i)) S₀ (cube (latticePt s.1 s.2) s.1) ω) atTop
      (𝓝 (quadForm S₀ ((volume (cube (latticePt s.1 s.2) s.1)).toReal⁻¹ •
        μ ω (cube (latticePt s.1 s.2) s.1)))) := by
  refine ((continuous_quadForm S₀).tendsto _).comp (tendsto_pi_nhds.2 fun a ↦ tendsto_pi_nhds.2 fun b ↦ ?_)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) h
  rw [Real.norm_eq_abs]
  exact abs_entry_le_matrixOperatorNorm (energyTensor (withNu M (ν i)) 0
    (cube (latticePt s.1 s.2) s.1) ω - (volume (cube (latticePt s.1 s.2) s.1)).toReal⁻¹ •
      μ ω (cube (latticePt s.1 s.2) s.1)) a b

/-- **The sequence of viscosities.** -/
theorem exists_viscosity_sequence (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∃ ν : ℕ → {v : ℝ // 0 < v},
        (∀ i : ℕ, ∀ m : ℤ, -(i : ℤ) ≤ m → molecularRatio (ν i).1 γ cstar m ≤ 1 / ((i : ℝ) + 1)) ∧
        ∀ᵐ ω ∂M.P.toMeasure, ∀ (ι : Type) [Fintype ι] (S₀ : ι → Vec d) (n : ℤ) (y : Fin d → ℤ),
          cube (latticePt n y) n ⊆ cube 0 0 →
          Tendsto (fun i ↦ cellEnergy (withNu M (ν i)) S₀ (cube (latticePt n y) n) ω) atTop
            (𝓝 (quadForm S₀ ((volume (cube (latticePt n y) n)).toReal⁻¹ •
              μ ω (cube (latticePt n y) n)))) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ0, h0, H⟩ := zcomp_tendsto_errY d hd cstar hcstar
  refine ⟨γ0, h0, fun γ hγ hle M hM hrot μ hμ ↦ ?_⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (ℤ × (Fin d → ℤ))
  have hne : (comap (Subtype.val : {v : ℝ // 0 < v} → ℝ) (𝓝[>] 0)).NeBot := ivlim_neBot
  have hev (i : ℕ) : ∃ ν : {v : ℝ // 0 < v}, molecularRatio ν.1 γ cstar (-(i : ℤ)) ≤ 1 / ((i : ℝ) + 1) ∧
      ∀ j ∈ Finset.range (i + 1), cube (latticePt (e j).1 (e j).2) (e j).1 ⊆ cube 0 0 →
        ∫⁻ ω, ENNReal.ofReal (zcomp_errY M 0 μ (e j) ν ω ^ (1 : ℝ)) ∂M.P.toMeasure ≤ (2⁻¹ : ℝ≥0∞) ^ i := by
    refine (((tendsto_molecularRatio γ cstar (-(i : ℤ))).eventually_le_const (by positivity)).and
      ((Finset.eventually_all _).2 fun j _ ↦ ?_)).exists
    by_cases hj : cube (latticePt (e j).1 (e j).2) (e j).1 ⊆ cube 0 0
    · filter_upwards [(H γ hγ hle M hM hrot 0 μ hμ (e j).1 (e j).2 hj 1 one_pos).eventually_le_const
        (show (0 : ℝ≥0∞) < 2⁻¹ ^ i from ENNReal.pow_pos (by simp) _)] with ν hν _ using hν
    · exact .of_forall fun ν h ↦ absurd h hj
  choose ν hν₁ hν₂ using hev
  refine ⟨ν, fun i m hm ↦ le_trans ?_ (hν₁ i), ?_⟩
  · unfold molecularRatio
    have hc := hcstar.1
    have h1 : (3 : ℝ) ^ (2 * γ * ((-(i : ℤ) : ℤ) : ℝ)) ≤ (3 : ℝ) ^ (2 * γ * (m : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left (Int.cast_le.2 hm) (by positivity))
    gcongr
  have key (j : ℕ) (hj : cube (latticePt (e j).1 (e j).2) (e j).1 ⊆ cube 0 0) :
      ∀ᵐ ω ∂M.P.toMeasure, Tendsto (fun i ↦ zcomp_errY M 0 μ (e j) (ν i) ω) atTop (𝓝 0) := by
    have hm (i : ℕ) : Measurable fun ω ↦ ENNReal.ofReal (zcomp_errY M 0 μ (e j) (ν i) ω ^ (1 : ℝ)) :=
      ((zcomp_measurable_errY M 0 μ hμ.2.1 (e j) hj (ν i)).pow_const _).ennreal_ofReal
    have h1 : ∫⁻ ω, ∑' i, ENNReal.ofReal (zcomp_errY M 0 μ (e j) (ν (i + j)) ω ^ (1 : ℝ))
        ∂M.P.toMeasure ≠ ⊤ := by
      rw [lintegral_tsum fun i ↦ (hm (i + j)).aemeasurable]
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun i ↦
        (hν₂ (i + j) j (Finset.mem_range.2 (by omega)) hj).trans
          (pow_le_pow_right_of_le_one' (by simp) (Nat.le_add_right i j)))
      rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      exact ENNReal.ofNat_ne_top
    filter_upwards [ae_lt_top (Measurable.tsum fun i ↦ hm (i + j)) h1] with ω hω
    have h2 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
    have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
    refine (tendsto_add_atTop_iff_nat j).1 (h3.congr fun i ↦ ?_)
    rw [Function.comp_apply, Real.rpow_one, ENNReal.toReal_ofReal (zcomp_errY_nonneg _ _ _ _ _ _)]
  have hall : ∀ᵐ ω ∂M.P.toMeasure, ∀ j, cube (latticePt (e j).1 (e j).2) (e j).1 ⊆ cube 0 0 →
      Tendsto (fun i ↦ zcomp_errY M 0 μ (e j) (ν i) ω) atTop (𝓝 0) :=
    ae_all_iff.2 fun j ↦ by
      by_cases hj : cube (latticePt (e j).1 (e j).2) (e j).1 ⊆ cube 0 0
      · filter_upwards [key j hj] with ω hω _ using hω
      · exact .of_forall fun ω h ↦ absurd h hj
  filter_upwards [hall] with ω hω ι _ S₀ n y hy
  obtain ⟨j, hj⟩ := he (n, y)
  have h := hω j (by rw [hj]; exact hy)
  rw [hj] at h
  exact tendsto_cellEnergy M μ S₀ (n, y) ν ω h

end ScalarMultifractal.Thin.Trees
