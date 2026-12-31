module

public import LagrangianIntermittency.Peclet.Stream.Defs
import AnomalousScaling.Prelim.Measurability.Cutoff
import LagrangianIntermittency.Peclet.Stream.Main
import Mathlib.MeasureTheory.Integral.MeanInequalities

public section

/-!
# Measurability of the Hölder seminorm of the random stream

`streamTheta M l m z` is measurable in the shells: the coefficient field is continuous in space and
measurable in the shells at every point, so the supremum defining the seminorm may be taken over a
countable dense subset of the cube (`lipeu_measurable_streamTheta`).
-/

section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Algsuperdiff.Frozen.Assumptions
  Algsuperdiff.Section3 Topology
open AnomalousScaling
open scoped ENNReal

namespace LagrangianIntermittency

variable {d : ℕ}

theorem lipeu_continuous_opNorm : Continuous (fun A : Mat d ↦ matrixOperatorNorm A) := by
  unfold matrixOperatorNorm
  exact (LinearMap.continuous_of_finiteDimensional
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).toAlgEquiv.toLinearMap).norm

theorem lipeu_continuous_vecNorm : Continuous (fun x : Vec d ↦ vecNorm x) := by
  unfold vecNorm
  exact continuous_norm.comp (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ).symm.continuous

/-- The Hölder seminorm of a random continuous field is measurable. -/
theorem lipeu_measurable_holderSeminorm {Ω : Type*} [MeasurableSpace Ω] {α : ℝ} (hα : 0 < α)
    (U : Set (Vec d)) (f : Ω → Vec d → Mat d) (hc : ∀ ω, Continuous (f ω))
    (hm : ∀ x i j, Measurable fun ω ↦ f ω x i j) : Measurable fun ω ↦ holderSeminorm α U (f ω) := by
  obtain ⟨D, hDU, hDc, hUD⟩ := (TopologicalSpace.IsSeparable.of_separableSpace U).exists_countable_dense_subset
  let g : Ω → Vec d → Vec d → ℝ≥0∞ := fun ω x y ↦
    ENNReal.ofReal (matrixOperatorNorm (f ω x - f ω y) / vecNorm (x - y) ^ α)
  have hgm : ∀ x y, Measurable fun ω ↦ g ω x y := fun x y ↦
    ENNReal.measurable_ofReal.comp
      ((lipeu_continuous_opNorm.measurable.comp (measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦
        (hm x i j).sub (hm y i j))).div_const _)
  have key : ∀ ω, holderSeminorm α U (f ω) = ⨆ x ∈ D, ⨆ y ∈ D, g ω x y := fun ω ↦ by
    refine le_antisymm ?_ (iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦
      le_iSup₂_of_le x (hDU hx) (le_iSup₂_of_le y (hDU hy) le_rfl))
    set S := ⨆ x ∈ D, ⨆ y ∈ D, g ω x y with hS
    refine iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ ?_
    by_cases hxy : x = y
    · subst hxy
      simp [vecNorm, Real.zero_rpow hα.ne']
    · have hne : vecNorm (x - y) ≠ 0 := by
        intro h0
        have h1 := norm_eq_zero.1 (show ‖(WithLp.toLp 2 (x - y) : EuclideanSpace ℝ (Fin d))‖ = 0 from h0)
        exact hxy (sub_eq_zero.1 (WithLp.toLp_injective 2 (by simpa using h1)))
      have hcont : ContinuousAt (fun p : Vec d × Vec d ↦ g ω p.1 p.2) (x, y) := by
        refine ENNReal.continuous_ofReal.continuousAt.comp ?_
        refine ContinuousAt.div ?_ ?_ ?_
        · exact (lipeu_continuous_opNorm.comp (((hc ω).comp continuous_fst).sub
            ((hc ω).comp continuous_snd))).continuousAt
        · exact ((lipeu_continuous_vecNorm.comp (continuous_fst.sub continuous_snd)).rpow_const
            fun _ ↦ Or.inr hα.le).continuousAt
        · exact Real.rpow_ne_zero (vecNorm_nonneg _) hα.ne' |>.2 hne
      have hmem : (x, y) ∈ closure (D ×ˢ D) := by
        rw [closure_prod_eq]; exact ⟨hUD hx, hUD hy⟩
      rw [mem_closure_iff_nhdsWithin_neBot] at hmem
      exact le_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall
        fun p (hp : p ∈ D ×ˢ D) ↦ le_iSup₂_of_le p.1 hp.1 (le_iSup₂_of_le p.2 hp.2 le_rfl))
  simp_rw [key]
  exact Measurable.biSup D hDc fun x _ ↦ Measurable.biSup D hDc fun y _ ↦ hgm x y

/-- **`θ_z` is measurable** in the shells. -/
theorem lipeu_measurable_streamTheta (M : ABKModel d) (l m : ℤ) (z : Vec d) :
    Measurable (streamTheta M l m z) := by
  have := lipeu_measurable_holderSeminorm (Ω := ℤ → ShellField d) (α := M.gamma / 2)
    (by have := M.shellPrefix.gamma_pos; positivity) (cube z (l + 1))
    (fun ω x ↦ coeffField M.nu m ω x) (fun ω ↦ continuous_coeffField M.nu m ω)
    (fun x i j ↦ (measurable_apply_entry x i j).comp (measurable_coeffField M.nu m))
  exact this.const_mul _

end LagrangianIntermittency

end

/-!
# Moments of `1 + θ_z` (Theorem 3.13, Step 3)

Minkowski's inequality and Lemma 5.2 (`listream_holder_moment`) give
`E[(1+θ_z)^q] ≤ (1 + C_s γ⁻¹ √q)^q` for `q ≥ 1`; in particular `θ_z < ∞` almost surely.
-/

section

open MeasureTheory Homogenization Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal

namespace LagrangianIntermittency

theorem lipeu_theta_moment (d : ℕ) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ (M : ABKModel d) (γ : ℝ), IsShellModel M γ cstar →
      ∀ (l m : ℤ) (z : Vec d), 1 ≤ molecularRatio M.nu γ cstar l → ∀ q : ℝ, 1 ≤ q →
        ∫⁻ ω, (1 + streamTheta M l m z ω) ^ q ∂M.P.toMeasure ≤
          ENNReal.ofReal ((1 + Cs * γ⁻¹ * Real.sqrt q) ^ q) := by
  obtain ⟨Cs, hCs, hmom⟩ := listream_holder_moment d cstar hc
  refine ⟨Cs, hCs, fun M γ hM l m z hl q hq ↦ ?_⟩
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hγ : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hmin := ENNReal.lintegral_Lp_add_le (μ := M.P.toMeasure) (f := fun _ ↦ (1 : ℝ≥0∞))
    (g := streamTheta M l m z) aemeasurable_const
    (lipeu_measurable_streamTheta M l m z).aemeasurable hq
  have h1 : (∫⁻ ω, (1 : ℝ≥0∞) ^ q ∂M.P.toMeasure) ^ (1 / q) = 1 := by
    simp
  rw [h1] at hmin
  have h2 := (hmin.trans (add_le_add le_rfl (hmom M γ hM l m z hl q hq)))
  have h3 : (1 : ℝ≥0∞) + ENNReal.ofReal (Cs * γ⁻¹ * Real.sqrt q) =
      ENNReal.ofReal (1 + Cs * γ⁻¹ * Real.sqrt q) := by
    rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
  rw [h3] at h2
  have h4 := ENNReal.rpow_le_rpow h2 hq0.le
  rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hq0.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le] at h4
  simpa [Pi.add_apply] using h4

/-- `θ_z < ∞` almost surely. -/
theorem lipeu_theta_ae_ne_top (d : ℕ) (cstar : ℝ) (hc : 0 < cstar) :
    ∀ (M : ABKModel d) (γ : ℝ), IsShellModel M γ cstar →
      ∀ (l m : ℤ) (z : Vec d), 1 ≤ molecularRatio M.nu γ cstar l →
        ∀ᵐ ω ∂M.P.toMeasure, streamTheta M l m z ω ≠ ⊤ := by
  obtain ⟨Cs, -, hmom⟩ := lipeu_theta_moment d cstar hc
  intro M γ hM l m z hl
  have h := hmom M γ hM l m z hl 1 le_rfl
  have hmeas : AEMeasurable (fun ω ↦ 1 + streamTheta M l m z ω) M.P.toMeasure :=
    (measurable_const.add (lipeu_measurable_streamTheta M l m z)).aemeasurable
  filter_upwards [ae_lt_top' hmeas (by simpa using (h.trans_lt ENNReal.ofReal_lt_top).ne)] with ω hω
  intro htop
  simp [htop] at hω

end LagrangianIntermittency

end
