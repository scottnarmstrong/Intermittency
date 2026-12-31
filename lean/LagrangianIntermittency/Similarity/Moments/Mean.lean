module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import LagrangianIntermittency.Frozen.Defs.dissipation
import LagrangianIntermittency.Frozen.dissipation_equipartition_two
import LagrangianIntermittency.Frozen.dissipation_eq_sigmaBar_mul_vecDot_energyTensor
import LagrangianIntermittency.Cubes.Oscillation.Holder
import LagrangianIntermittency.Cubes.Equipartition.Mean
import LagrangianIntermittency.Cubes.Oscillation.Measurable
import IntermittentField.Exponents.Quenched.Interp
import IntermittentField.Equipartition.Dirichlet
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Proof.Recurrence.Observations
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Jensen's inequality over the cells and the shells, and the mean of `D_Q` (Theorem 3.9, Step 1)

`E[Y^q] ≥ E[Y]^q` for the random cell `Q` and the shells, and `E[D_Q[ξ]] ≥ σ̄_m/2` for `Q` uniform in
`𝒞_n(□_{m-2})`: the cells tile `□_{m-2}` and Lemma 4.2 with `K = 2` (`04-similarity.tex:35`).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace LagrangianIntermittency

variable {d : ℕ}

/-- Jensen's inequality for the average over a finite set of cells and the shells. -/
theorem limomA_jensen {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (I : Set (Fin d → ℤ)) [Fintype I] (g : I → Ω → ℝ) (hg : ∀ y, Measurable (g y))
    (hg0 : ∀ y ω, 0 ≤ g y ω) {q : ℝ} (hq : 1 ≤ q) :
    (∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ g y ω) ∂μ) ^ q ≤
      ∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ g y ω ^ q) ∂μ := by
  have hq0 : 0 < q := by linarith
  set G : Ω → ℝ := fun ω ↦ cellAvg I fun y ↦ g y ω with hG
  have hGm : Measurable G := by
    simp only [hG, cellAvg, finsum_eq_sum_of_fintype]
    exact (Finset.measurable_sum _ fun y _ ↦ hg y).div_const _
  have hG0 : ∀ ω, 0 ≤ G ω := fun ω ↦ by
    simp only [hG, cellAvg, finsum_eq_sum_of_fintype]
    exact div_nonneg (Finset.sum_nonneg fun y _ ↦ hg0 y ω) (Nat.cast_nonneg _)
  have h1 : ∀ ω, G ω ^ q ≤ cellAvg I fun y ↦ g y ω ^ q := fun ω ↦ by
    have := quenched_cellAvg_rpow_le (Set.toFinite I) (x := fun y ↦ g y ω) (hg0 · ω) one_pos hq
    simp only [Real.rpow_one] at this
    calc G ω ^ q ≤ ((cellAvg I fun y ↦ g y ω ^ q) ^ (1 / q)) ^ q :=
          Real.rpow_le_rpow (hG0 ω) this hq0.le
      _ = _ := by
        rw [← Real.rpow_mul (by simp only [cellAvg, finsum_eq_sum_of_fintype]
                                exact div_nonneg (Finset.sum_nonneg fun y _ ↦
                                  Real.rpow_nonneg (hg0 y ω) _) (Nat.cast_nonneg _)),
          one_div_mul_cancel hq0.ne', Real.rpow_one]
  have hL := eLpNorm_le_eLpNorm_of_exponent_le (μ := μ) (f := G) (p := ENNReal.ofReal 1)
    (q := ENNReal.ofReal q) (ENNReal.ofReal_le_ofReal hq)
  rw [liosc_eLpNorm_eq μ one_pos hGm hG0, liosc_eLpNorm_eq μ hq0 hGm hG0] at hL
  simp only [Real.rpow_one, div_one, ENNReal.rpow_one] at hL
  calc (∫⁻ ω, ENNReal.ofReal (G ω) ∂μ) ^ q ≤ ((∫⁻ ω, ENNReal.ofReal (G ω ^ q) ∂μ) ^ (1 / q)) ^ q :=
        ENNReal.rpow_le_rpow hL hq0.le
    _ = ∫⁻ ω, ENNReal.ofReal (G ω ^ q) ∂μ := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
    _ ≤ _ := lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (h1 ω)

/-- `E[D_Q[ξ]/s] ≥ σ̄_m/(2s)` for `Q` uniform in `𝒞_n(□_{m-2})` (Lemma 4.2 with `K = 2`, `ε = 1/2`). -/
theorem limomA_mean_ge (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ γ : ℝ, 0 < γ → γ ≤ c →
    C * γ ^ (1 / 4 : ℝ) * |Real.log γ| ^ (1 / 2 : ℝ) ≤ 1 / 2 →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n m : ℤ, n + 2 ≤ m → ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 → ∀ s : ℝ, 0 < s →
      ENNReal.ofReal (sigmaBar M m / (2 * s)) ≤ ∫⁻ ω, ENNReal.ofReal
        (cellAvg (cellIndex d n (m - 2)) fun y ↦
          dissipation M m (cube (latticePt n y) n) ξ ω / s) ∂M.P.toMeasure := by
  obtain ⟨C, c, hC, hc, H⟩ := dissipation_equipartition_two d hd cstar hcstar
  refine ⟨C, c, hC, hc, fun γ hγ hγc hsm M hM hRot n m hnm ξ hξ s hs ↦ ?_⟩
  have : NeZero d := ⟨by omega⟩
  obtain ⟨hXm, hXint⟩ := H γ hγ hγc M hM hRot m ξ hξ
  have hσ : 0 < sigmaBar M m := (Annealed.sigmaBar M m).2
  have := (finite_cellIndex d n (m - 2)).fintype
  have := (finite_cellIndex d (m - 2) m).to_subtype
  set a := sigmaBar M m / s with ha
  have ha0 : 0 < a := div_pos hσ hs
  have hbig : cube (0 : Vec d) (m - 2) ⊆ cube (0 : Vec d) m := compare_cube_mono _ (by omega)
  have hsub (y : cellIndex d n (m - 2)) : cube (latticePt n y) n ⊆ cube (0 : Vec d) m :=
    liosc_cube_subset (j := n) (by omega) y.2
  set X : (ℤ → ShellField d) → ℝ := fun ω ↦ ⨆ y : cellIndex d (m - 2) m,
    |dissipation M m (cube (latticePt (m - 2) y) (m - 2)) ξ ω / sigmaBar M m - 1| with hX
  have hX1 : ∫⁻ ω, ENNReal.ofReal (X ω) ∂M.P.toMeasure ≤ ENNReal.ofReal (1 / 2) :=
    hXint.trans (ENNReal.ofReal_le_ofReal hsm)
  have hpt : ∀ ω, a ≤ cellAvg (cellIndex d n (m - 2)) (fun y ↦
      dissipation M m (cube (latticePt n y) n) ξ ω / s) + a * X ω := fun ω ↦ by
    set Qb := vecDot ξ (matVecMul (energyTensor M m (cube 0 (m - 2)) ω) ξ) with hQb
    have hT := equi_cellAvg_energyTensor M m (m - 2) n (by omega) (by omega) ω ξ
    have e1 : cellAvg (cellIndex d n (m - 2)) (fun y ↦
        dissipation M m (cube (latticePt n y) n) ξ ω / s) = a * Qb := by
      have hy (y : cellIndex d n (m - 2)) : dissipation M m (cube (latticePt n y) n) ξ ω / s =
          a * vecDot ξ (matVecMul (energyTensor M m (cube (latticePt n y) n) ω) ξ) := by
        rw [dissipation_eq_sigmaBar_mul_vecDot_energyTensor M m _ n (hsub y) ξ ω, ha]
        ring
      rw [hQb, ← hT]
      simp only [cellAvg, finsum_eq_sum_of_fintype, hy, ← Finset.mul_sum, mul_div_assoc]
    have e2 : dissipation M m (cube 0 (m - 2)) ξ ω / sigmaBar M m = Qb := by
      rw [dissipation_eq_sigmaBar_mul_vecDot_energyTensor M m 0 (m - 2) hbig ξ ω,
        mul_div_cancel_left₀ _ hσ.ne']
    have h0 : (0 : Fin d → ℤ) ∈ cellIndex d (m - 2) m :=
      Proof.recurrence_zero_mem_cellIndex d (m - 2) m
    have h3 : |Qb - 1| ≤ X ω := by
      rw [← e2]
      have := le_ciSup (Set.finite_range fun y : cellIndex d (m - 2) m ↦
        |dissipation M m (cube (latticePt (m - 2) y) (m - 2)) ξ ω / sigmaBar M m - 1|).bddAbove
        ⟨0, h0⟩
      simpa only [hX, show latticePt (m - 2) (0 : Fin d → ℤ) = 0 by ext i; simp [latticePt]] using this
    rw [e1]
    nlinarith [neg_abs_le (Qb - 1), le_abs_self (Qb - 1)]
  have hXnn : ∀ ω, 0 ≤ X ω := fun ω ↦ Real.iSup_nonneg fun y ↦ abs_nonneg _
  have hcA0 : ∀ ω, 0 ≤ cellAvg (cellIndex d n (m - 2)) fun y ↦
      dissipation M m (cube (latticePt n y) n) ξ ω / s := fun ω ↦ by
    simp only [cellAvg, finsum_eq_sum_of_fintype]
    exact div_nonneg (Finset.sum_nonneg fun y _ ↦ div_nonneg (compare_average_nonneg fun x ↦
      mul_nonneg M.nu_pos.le (vecNormSq_nonneg _)) hs.le) (Nat.cast_nonneg _)
  have hpt' : ∀ ω, ENNReal.ofReal a ≤ ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
      dissipation M m (cube (latticePt n y) n) ξ ω / s) + ENNReal.ofReal a * ENNReal.ofReal (X ω) :=
    fun ω ↦ by
      rw [← ENNReal.ofReal_mul ha0.le, ← ENNReal.ofReal_add (hcA0 ω) (mul_nonneg ha0.le (hXnn ω))]
      exact ENNReal.ofReal_le_ofReal (hpt ω)
  have key : ENNReal.ofReal a ≤ (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        dissipation M m (cube (latticePt n y) n) ξ ω / s) ∂M.P.toMeasure) + ENNReal.ofReal (a / 2) := by
    calc ENNReal.ofReal a = ∫⁻ _ : ℤ → ShellField d, ENNReal.ofReal a ∂M.P.toMeasure := by simp
      _ ≤ ∫⁻ ω, (ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
            dissipation M m (cube (latticePt n y) n) ξ ω / s) +
            ENNReal.ofReal a * ENNReal.ofReal (X ω)) ∂M.P.toMeasure := lintegral_mono hpt'
      _ = (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
            dissipation M m (cube (latticePt n y) n) ξ ω / s) ∂M.P.toMeasure) +
            ENNReal.ofReal a * ∫⁻ ω, ENNReal.ofReal (X ω) ∂M.P.toMeasure := by
          rw [lintegral_add_right' _ (hXm.ennreal_ofReal.const_mul _),
            lintegral_const_mul'' _ hXm.ennreal_ofReal]
      _ ≤ _ := by
          gcongr
          calc ENNReal.ofReal a * ∫⁻ ω, ENNReal.ofReal (X ω) ∂M.P.toMeasure
              ≤ ENNReal.ofReal a * ENNReal.ofReal (1 / 2) := by gcongr
            _ = ENNReal.ofReal (a / 2) := by
              rw [← ENNReal.ofReal_mul ha0.le]; congr 1; ring
  have hsplit : ENNReal.ofReal a = ENNReal.ofReal (a / 2) + ENNReal.ofReal (a / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  rw [hsplit] at key
  have hr : ENNReal.ofReal (sigmaBar M m / (2 * s)) = ENNReal.ofReal (a / 2) := by
    rw [ha]; congr 1; ring
  rw [hr]
  exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top key

end LagrangianIntermittency
