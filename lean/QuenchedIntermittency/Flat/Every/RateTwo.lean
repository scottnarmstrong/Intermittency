module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidSolution
public import SpontaneousStochasticity.Frozen.Defs.MemLocalSobolev
public import QuenchedIntermittency.Frozen.Defs.HasPropertyAN
public import QuenchedIntermittency.Frozen.Defs.inviscidSpatialAvg
public import QuenchedIntermittency.Flat.Every.NoFlat
public import QuenchedIntermittency.Flat.Every.RatePow
import IntermittentField.Frozen.quenched_exponents
import IntermittentField.Frozen.exists_isEnergyMeasure
import QuenchedIntermittency.Common.Rates.PowerMean
import QuenchedIntermittency.Zero.Exponents.Basic
import IntermittentField.Exponents.Existence.UnitVec

/-! # Corollary 3.8(b) from Theorem 3.7 (`07-flat.tex:110`, `01-statements.tex:203–208`)

Conditional on the conclusion `hT37` of `no_flat_zones`, copied as it is stated: almost surely
`ξ·M_γ(A_*)ξ > 0` for every unit `ξ`, so the clause of *The intermittent field*'s `quenched_exponents` after
(3.18) gives `N⁻¹ log₃ X_{0,-N}(2; ξ) → γ`; the second claim is Jensen's inequality
`⨍ |𝔹_Qξ|^p ≥ (⨍ |𝔹_Qξ|²)^{p/2}`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- The spatial averages are nonnegative. -/
private theorem qievery_spatialAvg_nonneg [NeZero d] (p : ℝ) (m n : ℤ) (hl : n + 2 ≤ m) (ξ : Vec d)
    (ω : ℤ → ShellField d) : 0 ≤ inviscidSpatialAvg p m n hl ξ ω :=
  div_nonneg (finsum_nonneg fun _ ↦ Real.rpow_nonneg (Book.Ch02.vecNorm_nonneg _) _)
    (Nat.cast_nonneg _)

/-- Jensen: `X(2)^{p/2} ≤ X(p)`. -/
private theorem qievery_spatialAvg_jensen [NeZero d] {p : ℝ} (hp : 2 ≤ p) (m n : ℤ) (hl : n + 2 ≤ m)
    (ξ : Vec d) (ω : ℤ → ShellField d) :
    inviscidSpatialAvg 2 m n hl ξ ω ^ (p / 2) ≤ inviscidSpatialAvg p m n hl ξ ω := by
  have := Common.qicommon_cellAvg_rpow_le (cellIndex d n (m - 2))
    (fun y ↦ Book.Ch02.vecNorm (matVecMul (inviscidCellMatrix m (latticePt n y) n ω) ξ))
    (fun _ ↦ Book.Ch02.vecNorm_nonneg _) (r := 2) (p := p) two_pos hp
  unfold inviscidSpatialAvg
  exact this

/-- The rates of the spatial averages at `2` and `p ≥ 2` from the clause after (3.18) of
`quenched_exponents` (the `N = k + 2` shift, the cast bridge and Jensen's inequality). -/
theorem qievery_rate_two_core [NeZero d] {γ : ℝ} (hγ : 0 < γ) (ξ : Vec d)
    (ω : ℤ → ShellField d) (p : ℝ) (hp : 2 ≤ p)
    (hN : Tendsto (fun N : ℕ ↦ Real.logb 3 (cellAvg (cellIndex d (-(N : ℤ)) (-2)) fun y ↦
        Book.Ch02.vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y)
          (-(N : ℤ)) ω) ξ) ^ 2) / N) atTop (𝓝 γ)) :
    Tendsto (fun k : ℕ ↦
            ENNReal.log (ENNReal.ofReal (inviscidSpatialAvg 2 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) *
              ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop (𝓝 (γ : EReal)) ∧
        ((p * γ / 2 : ℝ) : EReal) ≤ liminf (fun k : ℕ ↦
            ENNReal.log (ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) *
              ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop := by
  have hX2 := (tendsto_add_atTop_iff_nat 2).2 hN
  -- the rates of the spatial averages at `p = 2` are those of the clause after (3.18)
  have e2 : ∀ k : ℕ, inviscidSpatialAvg 2 0 (-((k : ℤ) + 2)) (by omega) ξ ω =
      cellAvg (cellIndex d (-((k + 2 : ℕ) : ℤ)) (-2)) fun y ↦ Book.Ch02.vecNorm
        (matVecMul (inviscidCellMatrix 0 (latticePt (-((k + 2 : ℕ) : ℤ)) y)
          (-((k + 2 : ℕ) : ℤ)) ω) ξ) ^ 2 := fun k ↦ by
    simp only [inviscidSpatialAvg, Real.rpow_two]
    push_cast
    rfl
  have hXlim : Tendsto (fun k : ℕ ↦ Real.logb 3 (inviscidSpatialAvg 2 0 (-((k : ℤ) + 2)) (by omega) ξ ω) /
      ((k : ℝ) + 2)) atTop (𝓝 γ) := by
    refine hX2.congr fun k ↦ ?_
    rw [e2 k]
    push_cast
    rfl
  have hX0 : ∀ (q : ℝ) (k : ℕ), 0 ≤ inviscidSpatialAvg q 0 (-((k : ℤ) + 2)) (by omega) ξ ω :=
    fun q k ↦ qievery_spatialAvg_nonneg q _ _ _ ξ ω
  exact Flat.qievery_rate_two_of_jensen
    (X₂ := fun k : ℕ ↦ inviscidSpatialAvg 2 0 (-((k : ℤ) + 2)) (by omega) ξ ω)
    (X := fun k : ℕ ↦ inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω) hγ hp (hX0 2) hXlim
    fun k ↦ qievery_spatialAvg_jensen hp 0 (-((k : ℤ) + 2)) (by omega) ξ ω


/-- **Corollary 3.8(b) given Theorem 3.7**: the statement of `rate_two_every_slope`, with the conclusion
`hT37` of `no_flat_zones` as hypothesis. -/
theorem qievery_rate_two_every_slope_of (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1)
    (hT37 : haveI : NeZero d := ⟨by omega⟩
      ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → HasPropertyAN M →
        ∀ μ : ℤ → (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d),
          (∀ m, IsEnergyMeasure M m (μ m)) →
        ∀ᵐ ω ∂M.P.toMeasure, ∀ (m : ℤ) (ξ : Vec d), Book.Ch02.vecNorm ξ = 1 →
          ∀ V : TopologicalSpace.Opens (Vec d), (V : Set (Vec d)).Nonempty →
            (V : Set (Vec d)) ⊆ cube 0 (m - 2) →
            (¬ ∃ a : ℝ, ∀ x ∈ (V : Set (Vec d)), inviscidSolution m ξ ω x = a) ∧
            ¬ SpontaneousStochasticity.MemLocalSobolev (1 - γ / 2) V (inviscidSolution m ξ ω) ∧
            0 < vecDot ξ (matVecMul (μ m ω V) ξ) ∧ (μ m ω V).PosDef) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γB : ℝ, 0 < γB ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → HasPropertyAN M →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 → ∀ p : ℝ, 2 ≤ p →
        Tendsto (fun k : ℕ ↦
            ENNReal.log (ENNReal.ofReal (inviscidSpatialAvg 2 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) *
              ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop (𝓝 (γ : EReal)) ∧
        ((p * γ / 2 : ℝ) : EReal) ≤ liminf (fun k : ℕ ↦
            ENNReal.log (ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) *
              ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, hγ₁, h₁⟩ := qievery_noflat_zero d hd cstar hcstar hT37
  obtain ⟨γB, crg, hγB, hcrg, hqe⟩ := quenched_exponents d hd cstar hcstar κ hκ
  obtain ⟨γ₃, hγ₃, h₃⟩ := exists_isEnergyMeasure d hd cstar hcstar
  refine ⟨min γ₁ (min γB γ₃), lt_min hγ₁ (lt_min hγB hγ₃), fun γ hγ hle M hM hrot hAN ↦ ?_⟩
  have hγ1 : γ ≤ γ₁ := hle.trans (min_le_left _ _)
  have hγB' : γ ≤ γB := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγ3 : γ ≤ γ₃ := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨μ, hμ⟩ := (h₃ γ hγ hγ3 M hM hrot).1 0
  obtain ⟨-, hq⟩ := hqe γ hγ hγB'
  obtain ⟨e', he'⟩ := exexist_unit_vec d hd
  obtain ⟨-, -, -, -, -, hlast⟩ := hq M hM hrot μ hμ e' he'
  filter_upwards [hlast, h₁ γ hγ hγ1 M hM hrot hAN μ hμ] with ω hω hn ξ hξ p hp
  have hpos := (hn ξ hξ ⟨cube 0 (-2), (cube_isDomain 0 (-2)).1⟩ (cube_isDomain 0 (-2)).2.2
      subset_rfl).2
  exact qievery_rate_two_core hγ ξ ω p hp ((hω ξ hξ).2 hpos)

end

end QuenchedIntermittency
