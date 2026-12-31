module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.matInner
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.dissipationMoment
public import IntermittentField.Frozen.Defs.inviscidStructureFn
import IntermittentField.Exponents.Quenched.FrobAll
import IntermittentField.Exponents.Quenched.Trace
import IntermittentField.Exponents.Quenched.Step4.LowAe
import IntermittentField.Frozen.dissipationMoment_exponent
import IntermittentField.Frozen.exists_inviscidExponent
import IntermittentField.Frozen.isEnergyMeasure_properties
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Proof of `IntermittentField.quenched_exponents` (Theorem 3.4(e), (e.B.quenched), (e.B.unrotated)), written
from `exists_inviscidExponent`, `dissipationMoment_exponent` and `isEnergyMeasure_properties`. The limits for
`ξ` and `μq := ξ(2q) - γ q` come from the first two (the latter by uniqueness of limits); the almost sure
upper bounds are `quenched_frob_all` and `quenched_trace_all`; the almost sure limits are `quenched_lower_ae`
(Step 4: scale sum, `Step4/Lower`), with `ξ·μ(□_0)ξ > 0` from `(μ ω □_0).PosDef`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField.Provider

noncomputable section

private theorem quad_pos {d : ℕ} {A : Mat d} (hA : A.PosDef) {v : Vec d} (hv : Book.Ch02.vecNorm v = 1) :
    0 < vecDot v (matVecMul A v) := by
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp [Book.Ch02.vecNorm] at hv
  simpa [vecDot, matVecMul, dotProduct, Matrix.mulVec] using hA.dotProduct_mulVec_pos hv0

theorem quenched_exponents (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γB crg : ℝ, 0 < γB ∧ 0 < crg ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      let pstar : ℝ := crg * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ))
      4 ≤ pstar ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
      let B : ℕ → (Fin d → ℤ) → (ℤ → ShellField d) → Mat d := fun N y ω ↦
        inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω
      ∃ ξ μq : ℝ → ℝ,
      (∀ p : ℝ, 2 ≤ p → p ≤ pstar →
        Tendsto (fun k : ℕ ↦ Real.logb 3 (inviscidStructureFn M e' p (k + 2) (by omega)).toReal /
          ((k : ℝ) + 2)) atTop (𝓝 (ξ p))) ∧
      (∀ q : ℝ, 1 ≤ q → q ≤ pstar / 2 →
        Tendsto (fun k : ℕ ↦ Real.logb 3 (dissipationMoment M μ q (k + 2) (by omega)).toReal /
          ((k : ℝ) + 2)) atTop (𝓝 (μq q))) ∧
      (∀ᵐ ω ∂M.P.toMeasure,
        (∀ p : ℝ, 2 ≤ p → p ≤ pstar → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
          cellAvg (cellIndex d (-(N : ℤ)) (-2)) (fun y ↦ matInner (B N y ω) (B N y ω) ^ (p / 2)) ≤
            (3 : ℝ) ^ (N * (ξ p + ε))) ∧
        ∀ q : ℝ, 1 ≤ q → q ≤ pstar / 2 → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
          cellAvg (cellIndex d (-(N : ℤ)) (-2)) (fun y ↦
            Matrix.trace
              (((volume (cube (latticePt (-(N : ℤ)) (y : Fin d → ℤ)) (-(N : ℤ)))).toReal)⁻¹ •
              μ ω (cube (latticePt (-(N : ℤ)) (y : Fin d → ℤ)) (-(N : ℤ)))) ^ q) ≤
            (3 : ℝ) ^ (N * (μq q + ε))) ∧
      ∀ᵐ ω ∂M.P.toMeasure, ∀ v : Vec d, Book.Ch02.vecNorm v = 1 →
        Tendsto (fun N : ℕ ↦ Real.logb 3 (cellAvg (cellIndex d (-(N : ℤ)) 0) fun y ↦
          Book.Ch02.vecNorm (matVecMul (B N y ω) v) ^ 2) / N) atTop (𝓝 γ) ∧
        (0 < vecDot v (matVecMul (μ ω (cube 0 (-2))) v) →
          Tendsto (fun N : ℕ ↦ Real.logb 3 (cellAvg (cellIndex d (-(N : ℤ)) (-2)) fun y ↦
            Book.Ch02.vecNorm (matVecMul (B N y ω) v) ^ 2) / N) atTop (𝓝 γ)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ1, crg1, C1, h1, hc1, -, H1⟩ := exists_inviscidExponent d hd cstar hcstar κ hκ
  obtain ⟨γ2, crg2, C2, h2, hc2, -, H2⟩ := dissipationMoment_exponent d hd cstar hcstar κ hκ
  obtain ⟨crg₀, hcrg₀, HT⟩ := quenched_trace_all d hd cstar hcstar κ hκ
  obtain ⟨γF, hγF, HF⟩ := quenched_frob_all d hd cstar hcstar
  obtain ⟨γL, hγL, -, HL⟩ := quenched_lower_ae d hd cstar hcstar
  obtain ⟨C0, γP, -, hγP, HP⟩ := isEnergyMeasure_properties d hd cstar hcstar
  set crg : ℝ := min (min crg1 crg2) crg₀ with hcrg
  have hcrg0 : 0 < crg := lt_min (lt_min hc1 hc2) hcrg₀
  obtain ⟨γT, hγT, HT'⟩ := HT crg hcrg0 (min_le_right _ _)
  refine ⟨min (min (min γ1 γ2) (min γT γF)) (min γL γP), crg, lt_min (lt_min (lt_min h1 h2)
    (lt_min hγT hγF)) (lt_min hγL hγP), hcrg0, fun γ hγ hle ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨⟨hle1, hle2⟩, hleT, hleF⟩, hleL, hleP⟩ := hle
  have hbl : (0 : ℝ) ≤ blockLength κ γ := by
    exact_mod_cast Int.ceil_nonneg (mul_nonneg (by linarith [hκ.1]) (abs_nonneg _))
  have hX : 0 ≤ (γ * (blockLength κ γ : ℝ)) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_nonneg (mul_nonneg hγ.le hbl) _
  intro pstar
  have hps1 : pstar ≤ crg1 * (γ * (blockLength κ γ : ℝ)) ^ (-(1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hX
  have hps2 : pstar ≤ crg2 * (γ * (blockLength κ γ : ℝ)) ^ (-(1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hX
  obtain ⟨-, Cp1, H1m⟩ := H1 γ hγ hle1
  obtain ⟨-, Cp2, H2m⟩ := H2 γ hγ hle2
  obtain ⟨hp4, HTm⟩ := HT' γ hγ hleT
  refine ⟨hp4, fun M hM hrot μ hμ e' he' ↦ ?_⟩
  intro B
  obtain ⟨ξ, hξ1, hconv, -, hξb, -⟩ := H1m M hM hrot
  obtain ⟨-, hdis, -⟩ := H2m M hM hrot μ hμ e' he'
  have hlim : ∀ p : ℝ, 2 ≤ p → p ≤ pstar → Tendsto (fun k : ℕ ↦ Real.logb 3
      (inviscidStructureFn M e' p (k + 2) (by omega)).toReal / ((k : ℝ) + 2)) atTop (𝓝 (ξ p)) :=
    fun p hp hpp ↦ (hξ1 e' he' p hp (hpp.trans hps1)).1
  have hconvP : ConvexOn ℝ (Set.Icc 2 pstar) ξ :=
    hconv.subset (Set.Icc_subset_Icc_right hps1) (convex_Icc _ _)
  have hlow : ∀ p ∈ Set.Icc 2 pstar, p * γ / 2 ≤ ξ p := fun p hp ↦
    (le_max_left _ _).trans (hξb p hp.1 (hp.2.trans hps1)).1
  have hpos : ∀ p ∈ Set.Icc 2 pstar, 0 < ξ p := fun p hp ↦
    lt_of_lt_of_le (div_pos (mul_pos (by linarith [hp.1]) hγ) two_pos) (hlow p hp)
  refine ⟨ξ, fun q ↦ ξ (2 * q) - γ * q, hlim, ?_, ?_, ?_⟩
  · intro q hq hqp
    obtain ⟨μ', hT1, hT2, -⟩ := hdis q hq (by linarith)
    have hu := tendsto_nhds_unique hT2 (hlim (2 * q) (by linarith) (by linarith))
    have : μ' = ξ (2 * q) - γ * q := by linarith
    show Tendsto _ _ (𝓝 (ξ (2 * q) - γ * q))
    rw [← this]
    exact hT1
  · filter_upwards [HF γ hγ hleF M hM hrot e' he' pstar ξ (by linarith) hconvP hpos
      (fun p hp ↦ hlim p hp.1 hp.2), HTm M hM hrot μ hμ e' he' ξ hconvP hlow
      (fun p hp ↦ hlim p hp.1 hp.2)] with ω hf ht
    exact ⟨hf, ht⟩
  · filter_upwards [HL γ hγ hleL M hM hrot μ hμ,
      (HP γ hγ hleP M hM hrot μ hμ).2.2.2.1] with ω hL hPD v hv
    refine ⟨?_, fun hpos ↦ ?_⟩
    · refine Tendsto.congr (fun N ↦ ?_) (hL 0 (by norm_num) le_rfl v hv (quad_pos hPD hv))
      simp only [Book.Ch02.vecNorm_sq_eq_vecNormSq]
      rfl
    · refine Tendsto.congr (fun N ↦ ?_) (hL (-2) le_rfl (by norm_num) v hv hpos)
      simp only [Book.Ch02.vecNorm_sq_eq_vecNormSq]
      rfl

end

end IntermittentField.Provider
