module

public import QuenchedIntermittency.Frozen.Defs.inviscidSpatialAvg
public import AnomalousScaling.Frozen.Defs.matInner
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
import QuenchedIntermittency.Zero.Limits.Matrix
import QuenchedIntermittency.Zero.Limits.Rates
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Genealogy.Descent.Average

/-!
# The deterministic parts of Steps 2 and 3 (`06-zero.tex:20-26`)

For a fixed realization: the upper bounds `limsup ≤ ξ_p` (`μ_q`) from the Frobenius (trace) bounds of *The
intermittent field*, and the lower bound for the dissipation from the lower bound for the spatial average at `2q` and
Lemma 8.1.
-/

public section

open Filter Topology MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open QuenchedIntermittency.Common

namespace QuenchedIntermittency.Zero

variable {d : ℕ}

/-- Upper bound for the log rate of the average of `|𝔹_Q ξ| ^ p` over the cells of a finite index
family `T`. -/
theorem qizero_limsup_spatial_at [NeZero d] {T : ℤ → Set (Fin d → ℤ)}
    (hT : ∀ᶠ k : ℕ in atTop, (T (-((k : ℤ) + 2))).Finite) {p : ℝ} (hp : 0 < p) {a : ℝ} {ω : ℤ → ShellField d}
    (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      cellAvg (T (-(N : ℤ))) (fun y ↦
        matInner (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω)
          (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω) ^ (p / 2)) ≤
        (3 : ℝ) ^ ((N : ℝ) * (a + ε)))
    {ξ : Vec d} (hξ : vecNorm ξ = 1) :
    limsup (fun k : ℕ ↦ ENNReal.log (ENNReal.ofReal
      (cellAvg (T (-((k : ℤ) + 2))) fun y ↦ vecNorm (matVecMul
        (inviscidCellMatrix 0 (latticePt (-((k : ℤ) + 2)) y) (-((k : ℤ) + 2)) ω) ξ) ^ p)) *
      ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop ≤ (a : EReal) := by
  refine qicommon_limsup_logRate_le fun ε hε ↦ ?_
  filter_upwards [(tendsto_add_atTop_nat 2).eventually (hb ε hε), hT] with k hk hTk
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (hk.trans_eq ?_))
  · exact qizero_cellAvg_rpow_le_matInner hTk
      (fun y ↦ inviscidCellMatrix 0 (latticePt (-((k : ℤ) + 2)) y) (-((k : ℤ) + 2)) ω) hξ hp
  · push_cast; ring_nf

/-- Upper bound for the log rate of the spatial average at `ν = 0` (the upper bound of Theorem 3.3). -/
theorem qizero_limsup_spatial [NeZero d] {p : ℝ} (hp : 0 < p) {a : ℝ} {ω : ℤ → ShellField d}
    (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      cellAvg (cellIndex d (-(N : ℤ)) (-2)) (fun y ↦
        matInner (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω)
          (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω) ^ (p / 2)) ≤
        (3 : ℝ) ^ ((N : ℝ) * (a + ε)))
    {ξ : Vec d} (hξ : vecNorm ξ = 1) :
    limsup (fun k : ℕ ↦ ENNReal.log (ENNReal.ofReal
      (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) *
      ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop ≤ (a : EReal) :=
  qizero_limsup_spatial_at (T := fun n ↦ cellIndex d n (-2)) (Eventually.of_forall fun _ ↦ finite_cellIndex d _ _) hp hb hξ

/-- Upper bound for the log rate of the dissipation average over the cells of a finite index family `T`. -/
theorem qizero_limsup_dissipation_at [NeZero d] {T : ℤ → Set (Fin d → ℤ)}
    (hT : ∀ᶠ k : ℕ in atTop, (T (-((k : ℤ) + 2))).Finite) {q : ℝ} (hq : 0 < q) {a : ℝ} {ω : ℤ → ShellField d}
    {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)}
    (hPSD : ∀ E, MeasurableSet E → (μ ω E).PosSemidef)
    (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      cellAvg (T (-(N : ℤ))) (fun y ↦ Matrix.trace
        (((volume (cube (latticePt (-(N : ℤ)) (y : Fin d → ℤ)) (-(N : ℤ)))).toReal)⁻¹ •
          μ ω (cube (latticePt (-(N : ℤ)) (y : Fin d → ℤ)) (-(N : ℤ)))) ^ q) ≤
        (3 : ℝ) ^ ((N : ℝ) * (a + ε)))
    {ξ : Vec d} (hξ : vecNorm ξ = 1) :
    limsup (fun k : ℕ ↦ ENNReal.log (ENNReal.ofReal (cellAvg (T (-((k : ℤ) + 2)))
      fun y ↦ vecDot ξ (matVecMul
        (((volume (cube (latticePt (-((k : ℤ) + 2)) (y : Fin d → ℤ)) (-((k : ℤ) + 2)))).toReal)⁻¹ •
          μ ω (cube (latticePt (-((k : ℤ) + 2)) (y : Fin d → ℤ)) (-((k : ℤ) + 2)))) ξ) ^ q)) *
      ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop ≤ (a : EReal) := by
  refine qicommon_limsup_logRate_le fun ε hε ↦ ?_
  filter_upwards [(tendsto_add_atTop_nat 2).eventually (hb ε hε), hT] with k hk hTk
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (hk.trans_eq ?_))
  · refine gndesc_cellAvg_mono hTk fun y ↦ ?_
    have hPS := (hPSD (cube (latticePt (-((k : ℤ) + 2)) (y : Fin d → ℤ)) (-((k : ℤ) + 2)))
      (measurableSet_cube _ _)).smul
      (inv_nonneg.2 ENNReal.toReal_nonneg : (0 : ℝ) ≤ ((volume (cube
        (latticePt (-((k : ℤ) + 2)) (y : Fin d → ℤ)) (-((k : ℤ) + 2)))).toReal)⁻¹)
    obtain ⟨h1, h2⟩ := qizero_quad_bounds hPS hξ
    exact Real.rpow_le_rpow h1 h2 hq.le
  · push_cast; ring_nf

/-- Upper bound for the log rate of the dissipation average (the upper bound of Theorem 3.3). -/
theorem qizero_limsup_dissipation [NeZero d] {q : ℝ} (hq : 0 < q) {a : ℝ} {ω : ℤ → ShellField d}
    {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)}
    (hPSD : ∀ E, MeasurableSet E → (μ ω E).PosSemidef)
    (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      cellAvg (cellIndex d (-(N : ℤ)) (-2)) (fun y ↦ Matrix.trace
        (((volume (cube (latticePt (-(N : ℤ)) (y : Fin d → ℤ)) (-(N : ℤ)))).toReal)⁻¹ •
          μ ω (cube (latticePt (-(N : ℤ)) (y : Fin d → ℤ)) (-(N : ℤ)))) ^ q) ≤
        (3 : ℝ) ^ ((N : ℝ) * (a + ε)))
    {ξ : Vec d} (hξ : vecNorm ξ = 1) :
    limsup (fun k : ℕ ↦ ENNReal.log (ENNReal.ofReal (cellAvg (cellIndex d (-((k : ℤ) + 2)) (-2))
      fun y ↦ vecDot ξ (matVecMul
        (((volume (cube (latticePt (-((k : ℤ) + 2)) (y : Fin d → ℤ)) (-((k : ℤ) + 2)))).toReal)⁻¹ •
          μ ω (cube (latticePt (-((k : ℤ) + 2)) (y : Fin d → ℤ)) (-((k : ℤ) + 2)))) ξ) ^ q)) *
      ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop ≤ (a : EReal) :=
  qizero_limsup_dissipation_at (T := fun n ↦ cellIndex d n (-2)) (Eventually.of_forall fun _ ↦ finite_cellIndex d _ _) hq hPSD hb hξ

/-- Lower bound for the log rate of the dissipation average over a finite index family `T`, from the
lower bound at `2q` and Lemma 8.1. -/
theorem qizero_liminf_dissipation_at [NeZero d] {T : ℤ → Set (Fin d → ℤ)}
    (hT : ∀ᶠ k : ℕ in atTop, (T (-((k : ℤ) + 2))).Finite) {q γ c0 a : ℝ} (hq : 0 < q) (hc0 : 0 < c0)
    {ω : ℤ → ShellField d} {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)} {ξ : Vec d}
    (hξ : vecNorm ξ = 1)
    (h3 : ∀ᶠ N : ℕ in atTop, ∀ y ∈ T (-(N : ℤ)), ∀ ξ' : Vec d, vecNorm ξ' = 1 →
      c0 * (((N : ℝ) + 3) ^ (-(12 : ℝ)) * (3 : ℝ) ^ (-(γ * N))) *
        vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω) ξ') ^ 2 ≤
      vecDot ξ' (matVecMul ((volume (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)))).toReal⁻¹ •
        μ ω (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)))) ξ'))
    (hX : (a : EReal) ≤ liminf (fun k : ℕ ↦ ENNReal.log (ENNReal.ofReal
      (cellAvg (T (-((k : ℤ) + 2))) fun y ↦ vecNorm (matVecMul
        (inviscidCellMatrix 0 (latticePt (-((k : ℤ) + 2)) y) (-((k : ℤ) + 2)) ω) ξ) ^ (2 * q))) *
      ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop) :
    ((a + -(γ * q) : ℝ) : EReal) ≤ liminf (fun k : ℕ ↦ ENNReal.log (ENNReal.ofReal
      (cellAvg (T (-((k : ℤ) + 2)))
      fun y ↦ vecDot ξ (matVecMul
        (((volume (cube (latticePt (-((k : ℤ) + 2)) (y : Fin d → ℤ)) (-((k : ℤ) + 2)))).toReal)⁻¹ •
          μ ω (cube (latticePt (-((k : ℤ) + 2)) (y : Fin d → ℤ)) (-((k : ℤ) + 2)))) ξ) ^ q)) *
      ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop := by
  refine qizero_liminf_of_mul (c := c0 ^ q) (E := 12 * q) (s := -(γ * q)) (Real.rpow_pos_of_pos hc0 _) ?_ hX
  filter_upwards [(tendsto_add_atTop_nat 2).eventually h3, hT] with k hk hTk
  have hk3 : (0 : ℝ) < ((k : ℝ) + 2 + 3) := by positivity
  have hcN : 0 ≤ c0 * (((k + 2 : ℕ) : ℝ) + 3) ^ (-(12 : ℝ)) * (3 : ℝ) ^ (-(γ * ((k + 2 : ℕ) : ℝ))) := by
    positivity
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := qizero_cellAvg_pow_ge hTk
    (f := fun y ↦ vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-((k : ℤ) + 2)) y)
      (-((k : ℤ) + 2)) ω) ξ))
    (g := fun y ↦ vecDot ξ (matVecMul
        (((volume (cube (latticePt (-((k : ℤ) + 2)) (y : Fin d → ℤ)) (-((k : ℤ) + 2)))).toReal)⁻¹ •
          μ ω (cube (latticePt (-((k : ℤ) + 2)) (y : Fin d → ℤ)) (-((k : ℤ) + 2)))) ξ))
    (c := c0 * (((k + 2 : ℕ) : ℝ) + 3) ^ (-(12 : ℝ)) * (3 : ℝ) ^ (-(γ * ((k + 2 : ℕ) : ℝ))))
    (by simpa [mul_assoc] using hcN) hq (fun y ↦ vecNorm_nonneg _)
    (fun y ↦ by simpa [mul_assoc] using hk y.1 y.2 ξ hξ)
  refine le_trans (le_of_eq ?_) this
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
  have e1 : -(12 : ℝ) * q = -(12 * q) := by ring
  have e2 : -(γ * ((k + 2 : ℕ) : ℝ)) * q = -(γ * q) * ((k : ℝ) + 2) := by push_cast; ring
  rw [e1, e2]

/-- Lower bound for the log rate of the dissipation average from the lower bound at `2q` and Lemma 8.1 (Step 3). -/
theorem qizero_liminf_dissipation [NeZero d] {q γ c0 a : ℝ} (hq : 0 < q) (hc0 : 0 < c0)
    {ω : ℤ → ShellField d} {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)} {ξ : Vec d}
    (hξ : vecNorm ξ = 1)
    (h3 : ∀ᶠ N : ℕ in atTop, ∀ y ∈ cellIndex d (-(N : ℤ)) (-2), ∀ ξ' : Vec d, vecNorm ξ' = 1 →
      c0 * (((N : ℝ) + 3) ^ (-(12 : ℝ)) * (3 : ℝ) ^ (-(γ * N))) *
        vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω) ξ') ^ 2 ≤
      vecDot ξ' (matVecMul ((volume (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)))).toReal⁻¹ •
        μ ω (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)))) ξ'))
    (hX : (a : EReal) ≤ liminf (fun k : ℕ ↦ ENNReal.log (ENNReal.ofReal
      (inviscidSpatialAvg (2 * q) 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) *
      ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop) :
    ((a + -(γ * q) : ℝ) : EReal) ≤ liminf (fun k : ℕ ↦ ENNReal.log (ENNReal.ofReal
      (cellAvg (cellIndex d (-((k : ℤ) + 2)) (-2))
      fun y ↦ vecDot ξ (matVecMul
        (((volume (cube (latticePt (-((k : ℤ) + 2)) (y : Fin d → ℤ)) (-((k : ℤ) + 2)))).toReal)⁻¹ •
          μ ω (cube (latticePt (-((k : ℤ) + 2)) (y : Fin d → ℤ)) (-((k : ℤ) + 2)))) ξ) ^ q)) *
      ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop :=
  qizero_liminf_dissipation_at (T := fun n ↦ cellIndex d n (-2)) (Eventually.of_forall fun _ ↦ finite_cellIndex d _ _) hq hc0 hξ h3 hX

end QuenchedIntermittency.Zero
