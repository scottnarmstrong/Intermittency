module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.matInner
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import MatrixChaos.Frozen.Defs.frobNorm
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Exponents.Conventions.Frob.Jensen
import IntermittentField.Exponents.Conventions.Frob.Zero
import IntermittentField.Exponents.Quenched.Interp
import IntermittentField.Exponents.Quenched.Prob
import IntermittentField.Exponents.Oscillation.Sum.Meas
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Propagation.Step.Step3

/-!
# Step 1: Frobenius moments of the cell matrices, one order and all orders (08:283-285).
-/

public section

namespace IntermittentField

section
/-! ### Quenched exponents, Step 1: the Frobenius moments (08:284) -/
open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

/-- Step 1, Frobenius moments, one order `p`. -/
theorem quenched_frob_ae (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ p : ℝ, 2 ≤ p → ∀ a : ℝ, 0 < a →
      Tendsto (fun k : ℕ ↦ Real.logb 3 (inviscidStructureFn M e' p (k + 2) (by omega)).toReal /
        ((k : ℝ) + 2)) atTop (𝓝 a) → ∀ ε : ℝ, 0 < ε →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ᶠ N : ℕ in atTop,
        cellAvg (cellIndex d (-(N : ℤ)) (-2)) (fun y ↦
          MatrixChaos.frobNorm (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω) ^ p) ≤
          (3 : ℝ) ^ ((N : ℝ) * (a + ε)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ1, h1, H1⟩ := exconv_frob_zero d hd cstar hcstar
  obtain ⟨γ2, h2, H2⟩ := exosc_aemeasurable_cellMatrix d hd cstar hcstar
  refine ⟨min γ1 γ2, lt_min h1 h2, fun γ hγ hle M hM hrot e' he' p hp a ha hlim ε hε ↦ ?_⟩
  have hle1 := hle.trans (min_le_left _ _)
  have hle2 := hle.trans (min_le_right _ _)
  have hp0 : 0 < p := by linarith
  -- the measurability of the cell averages
  have hmeas : ∀ N : ℕ, 2 ≤ N → AEMeasurable (fun ω ↦ cellAvg (cellIndex d (-(N : ℤ)) (-2)) (fun y ↦
      MatrixChaos.frobNorm (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω) ^ p))
      M.P.toMeasure := fun N hN ↦ by
    have hfin : (cellIndex d (-(N : ℤ)) (-2)).Finite := finite_cellIndex d _ _
    have := hfin.to_subtype
    have := Fintype.ofFinite (cellIndex d (-(N : ℤ)) (-2))
    simp only [cellAvg, finsum_eq_sum_of_fintype]
    refine (Finset.aemeasurable_fun_sum _ fun y _ ↦ ?_).div_const _
    have hz0 : latticePt (-(N : ℤ)) (0 : Fin d → ℤ) = 0 := TwoLevel.latticePt_zero _
    have hsub : cube (latticePt (-(N : ℤ)) (y : Fin d → ℤ)) (-(N : ℤ)) ⊆ cube 0 0 := by
      simpa [hz0] using (gndesc_cell_subset (x := 0) (n := -(N : ℤ)) (s := 0) (by omega)
        (show (y : Fin d → ℤ) - 0 ∈ cellIndex d (-(N : ℤ)) (0 - 2) by simp)).2
    exact H2 γ hγ hle2 M hM hrot (-(N : ℤ)) _ hsub _ (exconv_continuous_frobNorm_rpow (d := d) hp0.le)
  -- the mean bound
  have hmean : ∀ N : ℕ, ∀ hN : 2 ≤ N, ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (-(N : ℤ)) (-2))
      (fun y ↦ MatrixChaos.frobNorm (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω) ^ p))
      ∂M.P.toMeasure ≤ ENNReal.ofReal ((d : ℝ) ^ (p / 2)) *
        inviscidStructureFn M e' p (N : ℤ) (by omega) := fun N hN ↦ by
    have := (H1 γ hγ hle1 M hM hrot e' e' he' he' p hp 0 (-(N : ℤ)) (by omega)).2
    convert this using 3
    all_goals simp
  -- the structure function
  have hcongr : ∀ (n n' : ℤ) (h : 2 ≤ n) (h' : 2 ≤ n'), n = n' →
      inviscidStructureFn M e' p n h = inviscidStructureFn M e' p n' h' := by
    rintro n n' h h' rfl; rfl
  have hS := quenched_le_exp_of_logb (T := fun k : ℕ ↦ inviscidStructureFn M e' p ((k : ℤ) + 2) (by omega))
    ha hε hlim
  have hd0 : 0 < (d : ℝ) ^ (p / 2) := Real.rpow_pos_of_pos (by exact_mod_cast NeZero.pos d) _
  have hbig : ∀ᶠ N : ℕ in atTop, (d : ℝ) ^ (p / 2) ≤ (3 : ℝ) ^ ((N : ℝ) * (ε / 4)) := by
    have : Tendsto (fun N : ℕ ↦ (3 : ℝ) ^ ((N : ℝ) * (ε / 4))) atTop atTop :=
      (tendsto_rpow_atTop_of_base_gt_one 3 (by norm_num)).comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
    exact this.eventually_ge_atTop _
  have hmean' : ∀ᶠ N : ℕ in atTop, ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (-(N : ℤ)) (-2))
      (fun y ↦ MatrixChaos.frobNorm (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω) ^ p))
      ∂M.P.toMeasure ≤ ENNReal.ofReal ((3 : ℝ) ^ ((N : ℝ) * (a + ε / 2))) := by
    obtain ⟨K, hK⟩ := eventually_atTop.1 hS
    filter_upwards [eventually_ge_atTop (K + 2), hbig] with N hN hb
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
    refine (hmean (k + 2) (by omega)).trans ?_
    have hSk := hK k (by omega)
    rw [hcongr ((k + 2 : ℕ) : ℤ) ((k : ℤ) + 2) (by omega) (by omega) (by push_cast; ring)]
    refine (mul_le_mul' le_rfl hSk).trans ?_
    rw [← ENNReal.ofReal_mul hd0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast at hb ⊢
    calc (d : ℝ) ^ (p / 2) * (3 : ℝ) ^ (((k : ℝ) + 2) * (a + ε / 4))
        ≤ (3 : ℝ) ^ (((k : ℝ) + 2) * (ε / 4)) * (3 : ℝ) ^ (((k : ℝ) + 2) * (a + ε / 4)) :=
          mul_le_mul_of_nonneg_right hb (by positivity)
      _ = (3 : ℝ) ^ (((k : ℝ) + 2) * (a + ε / 2)) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  exact quenched_ae_eventually_le M.P.toMeasure ((eventually_ge_atTop 2).mono fun N hN ↦ hmeas N hN) a hε hmean'

end

section
/-! ### Quenched exponents, Step 1: the Frobenius moments for all orders (08:283-285) -/
open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

theorem quenched_frob_all (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ (ps : ℝ) (ξ : ℝ → ℝ), 2 ≤ ps →
      ConvexOn ℝ (Set.Icc 2 ps) ξ → (∀ p ∈ Set.Icc 2 ps, 0 < ξ p) →
      (∀ p ∈ Set.Icc 2 ps, Tendsto (fun k : ℕ ↦
        Real.logb 3 (inviscidStructureFn M e' p (k + 2) (by omega)).toReal / ((k : ℝ) + 2)) atTop
        (𝓝 (ξ p))) →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ p : ℝ, 2 ≤ p → p ≤ ps → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
        cellAvg (cellIndex d (-(N : ℤ)) (-2)) (fun y ↦
          matInner (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω)
            (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω) ^ (p / 2)) ≤
          (3 : ℝ) ^ ((N : ℝ) * (ξ p + ε)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γA, hγA, H⟩ := quenched_frob_ae d hd cstar hcstar
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot e' he' ps ξ hps hconv hpos hlim ↦ ?_⟩
  have hF : ∀ A : Mat d, 0 ≤ MatrixChaos.frobNorm A := fun A ↦ Real.sqrt_nonneg _
  have key := quenched_interp_ae (μ := M.P.toMeasure) (fun N : ℕ ↦ finite_cellIndex d (-(N : ℤ)) (-2))
    (x := fun ω N y ↦ MatrixChaos.frobNorm (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω))
    (Eventually.of_forall fun _ _ _ ↦ hF _) (a := 2) (b := ps) (c := 1) two_pos hps one_pos hconv
    (fun p hp ↦ (hpos p hp).le) (fun r hr ε hε ↦ by
      simpa only [div_one] using H γ hγ hle M hM hrot e' he' r hr.1 (ξ r) (hpos r hr) (hlim r hr) ε hε)
  filter_upwards [key] with ω hω p hp hpps ε hε
  refine (hω p ⟨hp, hpps⟩ ε hε).mono fun N hN ↦ ?_
  simp only [div_one] at hN
  convert hN using 3 with y
  rw [pgstep_matInner_self, ← Real.rpow_natCast (MatrixChaos.frobNorm _) 2,
    ← Real.rpow_mul (hF _), show (2 : ℕ) * (p / 2) = p by push_cast; ring]

end

end IntermittentField
