module

public import IntermittentField.Signed.Conv.Meas
public import MatrixChaos.Frozen.Defs.sobolevNegNorm
import IntermittentField.Signed.Dual.Calculus

/-!
# Finiteness of the viscous dual norm, and the Borel–Cantelli step

`sections/07-inviscid.tex:170-172`. For `ν > 0` and `s ≥ 0` the dual norm `‖𝟙_D J^ν_0‖_{H^{-s}}` is finite:
the entries are in `L²(D)` and `sgdual_le_L2` applies. Summable `L¹` norms give an a.s. null limit
(`sgconv_ae_tendsto_zero`).
-/

public section

open MeasureTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- `‖𝟙_D J^ν_0‖_{H^{-s}} < ⊤` for `ν > 0`, `s ≥ 0`, and every `ω`. -/
theorem sgconv_norm_visc_ne_top [NeZero d] {s : ℝ} (hs : 0 ≤ s) {ν : ℝ} (hν : 0 < ν)
    (ω : ℤ → ShellField d) :
    MatrixChaos.sobolevNegNorm s (fun Φ ↦ MatrixChaos.funPairing (MatrixChaos.testMatrix Φ)
      (fun x ↦ (cube (0 : Vec d) 0).indicator (gradMatrix hν 0 ω) (WithLp.ofLp x))) ≠ ⊤ := by
  choose u w hw using fun k : Fin d ↦ ivneg_affine_solution (d := d) ⟨ν, hν⟩ ω (Pi.single k 1)
  have hDm := (cube_isDomain (d := d) 0 0).1.measurableSet
  have hent : ∀ i k, MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦
      ((cube (0 : Vec d) 0).indicator (gradMatrix hν 0 ω) (WithLp.ofLp x)) i k) 2 := fun i k ↦ by
    have h1 : MemLp ((cube (0 : Vec d) 0).indicator (fun y ↦ gradMatrix hν 0 ω y i k)) 2 volume :=
      (memLp_indicator_iff_restrict hDm).2 (sgrep_memLp_gradMatrix hν ω k i (hw k).2.2.1 (hw k).2.2.2.2)
    convert h1.comp_measurePreserving (PiLp.volume_preserving_ofLp (Fin d)) using 1
    funext x
    by_cases hx : WithLp.ofLp x ∈ cube (0 : Vec d) 0 <;> simp [Set.indicator, hx]
  refine ne_top_of_le_ne_top ?_ (sgdual_le_L2 hs hent)
  refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.sum_ne_top.2 fun i _ ↦
    ENNReal.sum_ne_top.2 fun k _ ↦ ?_)
  have := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := 2) (by norm_num) (by norm_num)
    (hent i k).eLpNorm_lt_top
  simpa [ENNReal.rpow_two] using this.ne

/-- The dual norm does not see the sign of the functional. -/
theorem sgconv_norm_neg {s : ℝ}
    (L : (Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) → ℝ) :
    MatrixChaos.sobolevNegNorm s (fun Φ ↦ -L Φ) = MatrixChaos.sobolevNegNorm s L := by
  simp [MatrixChaos.sobolevNegNorm]

/-- **Borel–Cantelli**: if `∫ X_n ≤ C r^n` with `r < 1`, then `X_n → 0` almost surely. -/
theorem sgconv_ae_tendsto_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ≥0∞}
    (hX : ∀ n, AEMeasurable (X n) P) {C r : ℝ≥0∞} (hC : C ≠ ⊤) (hr : r < 1)
    (h : ∀ n, ∫⁻ ω, X n ω ∂P ≤ C * r ^ n) : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 0) := by
  have hsum : ∫⁻ ω, ∑' n, X n ω ∂P ≠ ⊤ := by
    rw [lintegral_tsum hX]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top hC (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hr).ne')
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hX) hsum] with ω hω
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne

end IntermittentField
