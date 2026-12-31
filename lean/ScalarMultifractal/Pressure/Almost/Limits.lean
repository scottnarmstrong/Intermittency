module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.dissipationMoment
public import IntermittentField.Frozen.Defs.energyTensor
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import IntermittentField.Frozen.Defs.sphereProb
public import IntermittentField.Frozen.Defs.structureFn
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import MatrixChaos.Frozen.Defs.partitionExponent
public import QuenchedIntermittency.Frozen.Defs.IsDissipationExponent
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import QuenchedIntermittency.Frozen.Defs.inviscidSpatialAvg
public import QuenchedIntermittency.Frozen.Defs.slopeEnergyMeasure
public import QuenchedIntermittency.Lower.Cells.Index
public import ScalarMultifractal.Frozen.Defs.cellDensityAvg
public import ScalarMultifractal.Frozen.Defs.cubeCells
public import ScalarMultifractal.Frozen.Defs.traceMeasure
public import ScalarMultifractal.Frozen.cubeCells_measurableSet
public import ScalarMultifractal.Frozen.cubeCells_nonempty
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Exponents.Existence.UnitVec
import IntermittentField.Exponents.Quenched.Cells
import IntermittentField.Exponents.Quenched.ProbB
import IntermittentField.Exponents.Quenched.Upper
import IntermittentField.Frozen.isEnergyMeasure_properties
import Mathlib.Analysis.Convex.Continuous
import QuenchedIntermittency.Zero.Limits.Family
import QuenchedIntermittency.Zero.Limits.Matrix
import ScalarMultifractal.Frozen.energyMeasureOf_apply
import ScalarMultifractal.Pressure.Almost.Interior
import ScalarMultifractal.Pressure.Almost.OneRealization
import ScalarMultifractal.Pressure.Almost.Transfer
import ScalarMultifractal.Pressure.Almost.Upper

/-!
# The almost sure limits of Theorem 3.6(b), conditional on Lemma 6.6(b)

Step 3 of the proof of Theorem 3.6(b) of *The multifractal structure* (`sections/06-pressure.tex:168`): one event for
all cubes `U ⊆ A_*`, all slopes and all orders. **The lower bound below the order two, Lemma 6.6(b) = (e.pr.window),
is a hypothesis** (`hW`).
-/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal.Pressure.Almost

noncomputable section

/-- **Theorem 3.6(b)** (the last clause of `pressure_fixed_intensity`), **conditional** on `hW`, the statement of
Lemma 6.6(b) at the orders `p < 2`. The exponent `ξe` is given on the larger interval `[(1+p₀)/2, P+1]`, with its
convexity and the limits which define it; `Pressure.Join.exists_pressure_exponent` provides them. -/
theorem exists_ae_limits_of_window (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1)
    (hW : haveI : NeZero d := ⟨by omega⟩
      ∃ (C₆ c₀ Cα C₁ C : ℝ) (k₀ Δ : ℕ), 0 < c₀ ∧ c₀ ≤ 1 ∧ 1 ≤ Cα ∧ 1 ≤ C₁ ∧ 1 ≤ C ∧ 1 ≤ k₀ ∧ 1 ≤ Δ ∧
      ∀ Cmol ≥ (0 : ℝ), ∃ c γstar : ℝ, 0 < c ∧ 0 < γstar ∧
      ∀ γ ∈ Set.Ioc (0 : ℝ) γstar,
        let h := blockLength κ γ
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ p : ℝ, 1 < p → p < 2 →
        let kin : ℤ := max 2 ⌈C₆ * p / (h : ℝ)⌉ * h + 2
        ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / (h : ℝ) →
        ∀ (m : ℤ) (hmn : n + 2 ≤ m) (m' : ℤ) (y : Fin d → ℤ),
        let U := cube (latticePt m' y) m'
        U ⊆ cube (0 : Vec d) (m - 2) →
        ∀ k : ℤ, (k₀ : ℤ) ≤ k → k ≤ m' - n - kin →
        ∃ G : Set (ℤ → ShellField d),
          M.P.toMeasure Gᶜ ≤ ENNReal.ofReal (C₁ * Real.exp (-(c₀ * (k : ℝ)))) ∧
          ∀ η > (0 : ℝ),
            C₁ * ((k : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (2 * Cα * Real.sqrt γ * ((m - m' : ℤ) : ℝ)) *
              ((3 : ℝ) ^ (-(3 / 4 : ℝ) * (⌊(k : ℝ) / 8⌋ : ℝ)) +
                (3 : ℝ) ^ (-((k : ℝ) / (10 * (Δ : ℝ))))) ≤ η / 5 →
            ∀ ω ∈ G, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
            η ≤ vecDot ξ (matVecMul (energyTensor M m U ω) ξ) →
            ENNReal.ofReal (c * η * (((k : ℝ) + 3) ^ 6)⁻¹ *
              (3 : ℝ) ^ (-(C * Real.sqrt γ * ((m - m' + k : ℤ) : ℝ)))) * structureFn M e' p m n hmn ≤
              ENNReal.ofReal (cellAvg (lowCellsOf n m' y) fun z ↦ Book.Ch02.vecNorm
                (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n z) n) ω) ξ) ^ p)) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ p0 P : ℝ, ∀ hp0 : 1 < p0, ∃ γ0 : ℝ, 0 < γ0 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ ξe : ℝ → ℝ, ConvexOn ℝ (Set.Icc ((1 + p0) / 2) (P + 1)) ξe →
        (∀ p ∈ Set.Icc ((1 + p0) / 2) (P + 1), ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
          Tendsto (fun k : ℕ ↦ Real.logb 3 (inviscidStructureFn M e' p (k + 2) (by omega)).toReal /
            ((k : ℝ) + 2)) atTop (𝓝 (ξe p))) →
        ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
        ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
          (∀ p (hp : p ∈ Set.Icc p0 P), ∀ (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1),
            0 < slopeEnergyMeasure ξ (μ ω) (cube 0 (-2)) →
            Tendsto (fun N : ℕ ↦ partitionExponent (slopeEnergyMeasure ξ (μ ω)) (p / 2)
                (cubeCells 0 (-2) (-((N : ℤ) + 2)) (by omega)) (N + 2) (by omega)
                (by linarith [hp.1] : (0 : ℝ) < p / 2).ne'
                (cubeCells_nonempty _ _ _ _) (cubeCells_measurableSet _ _ _ _)) atTop
              (𝓝 (((d : ℝ) * (p / 2 - 1) - (ξe p - γ * (p / 2)) : ℝ) : EReal)) ∧
            Tendsto (fun N : ℕ ↦ ENNReal.log (ENNReal.ofReal
                (inviscidSpatialAvg p 0 (-((N : ℤ) + 2)) (by omega) ξ ω)) *
                ((((N : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop (𝓝 (ξe p : EReal))) ∧
          (∀ p (hp : p ∈ Set.Icc p0 P), 0 < traceMeasure (μ ω) hA (cube 0 (-2)) →
            Tendsto (fun N : ℕ ↦ partitionExponent (traceMeasure (μ ω) hA) (p / 2)
                (cubeCells 0 (-2) (-((N : ℤ) + 2)) (by omega)) (N + 2) (by omega)
                (by linarith [hp.1] : (0 : ℝ) < p / 2).ne'
                (cubeCells_nonempty _ _ _ _) (cubeCells_measurableSet _ _ _ _)) atTop
              (𝓝 (((d : ℝ) * (p / 2 - 1) - (ξe p - γ * (p / 2)) : ℝ) : EReal))) ∧
          ∀ (j : ℕ) (z : Fin d → ℤ) (_hj : 2 ≤ j),
            cube (latticePt (-(j : ℤ)) z) (-(j : ℤ)) ⊆ cube 0 (-2) →
            (∀ p (hp : p ∈ Set.Icc p0 P), ∀ (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1),
              0 < slopeEnergyMeasure ξ (μ ω) (cube (latticePt (-(j : ℤ)) z) (-(j : ℤ))) →
              Tendsto (fun N : ℕ ↦ partitionExponent (slopeEnergyMeasure ξ (μ ω)) (p / 2)
                  (cubeCells z (-(j : ℤ)) (-((j : ℤ) + N)) (by omega)) (j + N) (by omega)
                  (by linarith [hp.1] : (0 : ℝ) < p / 2).ne'
                  (cubeCells_nonempty _ _ _ _) (cubeCells_measurableSet _ _ _ _)) atTop
                (𝓝 (((d : ℝ) * (p / 2 - 1) - (ξe p - γ * (p / 2)) : ℝ) : EReal)) ∧
              Tendsto (fun N : ℕ ↦ ENNReal.log (ENNReal.ofReal
                  (cellAvg (cellIndex d (-((j : ℤ) + N)) (-(j : ℤ))) fun y ↦
                    Book.Ch02.vecNorm (matVecMul (inviscidCellMatrix 0
                      (latticePt (-(j : ℤ)) z + latticePt (-((j : ℤ) + N)) y)
                      (-((j : ℤ) + N)) ω) ξ) ^ p)) *
                  ((((j : ℝ) + N) * Real.log 3)⁻¹ : ℝ)) atTop (𝓝 (ξe p : EReal))) ∧
            ∀ p (hp : p ∈ Set.Icc p0 P),
              0 < traceMeasure (μ ω) hA (cube (latticePt (-(j : ℤ)) z) (-(j : ℤ))) →
              Tendsto (fun N : ℕ ↦ partitionExponent (traceMeasure (μ ω) hA) (p / 2)
                  (cubeCells z (-(j : ℤ)) (-((j : ℤ) + N)) (by omega)) (j + N) (by omega)
                  (by linarith [hp.1] : (0 : ℝ) < p / 2).ne'
                  (cubeCells_nonempty _ _ _ _) (cubeCells_measurableSet _ _ _ _)) atTop
                (𝓝 (((d : ℝ) * (p / 2 - 1) - (ξe p - γ * (p / 2)) : ℝ) : EReal)) := by
  have : NeZero d := ⟨by omega⟩
  intro p0 P hp0
  obtain ⟨γ₁, h₁, HU⟩ := exists_ae_upper d hd cstar hcstar (P + 1)
  obtain ⟨γ₂, h₂, HT⟩ := exists_ae_lower_of_events d hd cstar hcstar
  obtain ⟨γ₃, h₃, HI⟩ := exists_interior_events d hd cstar hcstar κ hκ hW (P + 1)
  obtain ⟨C, γ₄, -, h₄, HE⟩ := quenched_as_B d hd cstar hcstar
  obtain ⟨_, γ₅, -, h₅, HP⟩ := isEnergyMeasure_properties d hd cstar hcstar
  refine ⟨min (min γ₁ γ₂) (min γ₃ (min γ₄ γ₅)), by positivity, fun γ hγ hle M hM hrot ξe hconv hlim μ hμ ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨hle₁, hle₂⟩, hle₃, hle₄, hle₅⟩ := hle
  obtain ⟨e', he⟩ := exexist_unit_vec d hd
  set a : ℝ := (1 + p0) / 2 with ha
  have ha1 : 1 < a := by rw [ha]; linarith
  have hU (r : ℚ) : ∀ᵐ ω ∂M.P.toMeasure, ∀ hr : (r : ℝ) ∈ Set.Ioo a (P + 1), ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, _ :=
    ae_all_iff.2 fun hr ↦ HU γ hγ hle₁ M hM hrot μ hμ r (ha1.trans hr.1) hr.2.le e' he (ξe r)
      (hlim r (Set.Ioo_subset_Icc_self hr) e' he)
  have hL (r : ℚ) (k : ℤ) (z : Fin d → ℤ) : ∀ᵐ ω ∂M.P.toMeasure, (r : ℝ) ∈ Set.Ioo a (P + 1) →
      cube (latticePt k z) k ⊆ cube (0 : Vec d) (-2) → ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
        0 < vecDot ξ (matVecMul (μ ω (cube (latticePt k z) k)) ξ) → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
          (3 : ℝ) ^ ((ξe r - ε) * (N : ℝ)) ≤ cellAvg (lowCellsOf (-(N : ℤ)) k z) fun y ↦
            Book.Ch02.vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω) ξ) ^ (r : ℝ) :=
    ae_all_iff.2 fun hr ↦ ae_all_iff.2 fun hz ↦ HT γ hγ hle₂ M hM hrot μ hμ r (by linarith [hr.1]) e' he (ξe r)
      (hlim r (Set.Ioo_subset_Icc_self hr) e' he) k z (hz.trans (Zero.qizero_ninth_sub d))
      (HI γ hγ hle₃ M hM hrot r (ha1.trans hr.1) hr.2.le e' he k z hz)
  filter_upwards [ae_all_iff.2 hU, ae_all_iff.2 fun r ↦ ae_all_iff.2 fun k ↦ ae_all_iff.2 (hL r k),
    HE γ hγ hle₄ M hM hrot μ hμ, (HP γ hγ hle₅ M hM hrot μ hμ).1] with ω hU hL hE hA
  have key {k : ℤ} {z : Fin d → ℤ} (hk : k ≤ -2) (hz : cube (latticePt k z) k ⊆ cube 0 (-2)) {N : ℕ → ℕ}
      (hN : Tendsto N atTop atTop) (hNk : ∀ i, -(N i : ℤ) ≤ k) {p : ℝ} (hp : p ∈ Set.Icc p0 P) :=
    tendsto_on_cube (B := fun n c ↦ inviscidCellMatrix 0 c n ω) (x := ξe) (γ := γ) (a := a) (b := P + 1) hA
      Rat.denseRange_cast (zero_lt_one.trans ha1)
      ((hconv.subset Set.Ioo_subset_Icc_self (convex_Ioo _ _)).continuousOn isOpen_Ioo)
      (by rintro _ ⟨⟨r, rfl⟩, hr⟩ ε hε; exact (hU r hr ε hε).mono fun N h ↦ h.1)
      (by rintro _ ⟨⟨r, rfl⟩, hr⟩ _ ε hε; exact (hU r hr ε hε).mono fun N h ↦ h.2)
      (fun β hβ ↦ by
        filter_upwards [hE, eventually_poly_mul_rpow_le C γ hβ] with N h1 h2 y hy ξ hξ
        have h3 := h1 y (quenched_cellIndex_mono (by norm_num) hy) ξ
        rw [quenched_vecDot_smul] at h3
        exact h3.trans (mul_le_mul_of_nonneg_right h2 (mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
          (Zero.qizero_quad_bounds (hA _ (measurableSet_cube _ _)) hξ).1)))
      hk hz (by rintro _ ⟨⟨r, rfl⟩, hr⟩; exact hL r k z hr hz) hN hNk
      (p := p) ⟨by rw [ha]; linarith [hp.1], by linarith [hp.2]⟩
  have hslope {ξ : Vec d} (hξ : Book.Ch02.vecNorm ξ = 1) {U : Set (Vec d)} (hU : MeasurableSet U)
      (h : 0 < slopeEnergyMeasure ξ (μ ω) U) : 0 < vecDot ξ (matVecMul (μ ω U) ξ) :=
    ENNReal.ofReal_pos.1 (h.trans_eq (energyMeasureOf_apply (some ⟨ξ, hξ⟩) hA hU))
  refine ⟨hA, fun p hp ξ hξ hpos ↦ ?_, fun p hp hpos ↦ ?_, fun j z hj hz ↦ ⟨fun p hp ξ hξ hpos ↦ ?_, fun p hp hpos ↦ ?_⟩⟩
  all_goals have hq : 0 < p / 2 := by linarith [hp.1]
  · have h := key (k := -2) (z := 0) le_rfl (by rw [TwoLevel.latticePt_zero]) (tendsto_add_atTop_nat 2)
      (fun i ↦ by push_cast; omega) hp
    simp only [TwoLevel.latticePt_zero, zero_add] at h
    have h1 := h.2 (some ⟨ξ, hξ⟩) hq (fun i ↦ by omega) hpos
    have h2 := h.1 ξ hξ (hslope hξ (measurableSet_cube _ _) hpos)
    push_cast at h1 h2
    exact ⟨h1, h2⟩
  · have h := key (k := -2) (z := 0) le_rfl (by rw [TwoLevel.latticePt_zero]) (tendsto_add_atTop_nat 2)
      (fun i ↦ by push_cast; omega) hp
    simp only [TwoLevel.latticePt_zero, zero_add] at h
    have h1 := h.2 none hq (fun i ↦ by omega) hpos
    push_cast at h1
    exact h1
  · have h := key (k := -(j : ℤ)) (z := z) (by omega) hz (N := fun i ↦ j + i)
      (tendsto_atTop_mono (fun i ↦ Nat.le_add_left i j) tendsto_id) (fun i ↦ by push_cast; omega) hp
    have h1 := h.2 (some ⟨ξ, hξ⟩) hq (fun i ↦ by omega) hpos
    have h2 := h.1 ξ hξ (hslope hξ (measurableSet_cube _ _) hpos)
    push_cast at h1 h2
    exact ⟨h1, h2⟩
  · have h1 := (key (k := -(j : ℤ)) (z := z) (by omega) hz (N := fun i ↦ j + i)
      (tendsto_atTop_mono (fun i ↦ Nat.le_add_left i j) tendsto_id) (fun i ↦ by push_cast; omega) hp).2 none hq
      (fun i ↦ by omega) hpos
    push_cast at h1
    exact h1

end

end ScalarMultifractal.Pressure.Almost
