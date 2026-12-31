module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.structureFunction
public import AnomalousScaling.Frozen.Defs.cellMatrix
public import AnomalousScaling.Frozen.neZero_of_model
public import AnomalousScaling.Frozen.Defs.cellAvg
import AnomalousScaling.Prelim.Pullback.Haar

/-! Proof of the theorem `haar_stationarity` (Lemma 3.4), from `AnomalousScaling.Pullback.haar_stationarity`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Provider

noncomputable section

theorem haar_stationarity (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 256) (M : ABKModel d) (hM : IsShellModel M γ cstar)
    (hR : IsRotationInvariant M) (n : ℤ) (e e' : Vec d) (he : Book.Ch02.vecNorm e = 1)
    (he' : Book.Ch02.vecNorm e' = 1) :
    haveI := neZero_of_model M
    (∀ p : ℝ, 2 ≤ p → ∀ (l : ℤ) (hl : n + 2 ≤ l),
      structureFunction M n e e' p l = ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (l - 2))
        fun y ↦ Book.Ch02.vecNorm (matVecMul (matTranspose
          (cellMatrix M.nu_pos hl (z := 0) (z' := y) (by simp) ω)) e') ^ p) ∂M.P.toMeasure) ∧
    ∀ (l : ℤ) (hl : n + 2 ≤ l) (z : Fin d → ℤ),
      AEMeasurable (fun ω (y : cellIndex d n (l - 2)) ↦
          cellMatrix M.nu_pos hl (z := z) (z' := z + y) (by simp) ω) M.P.toMeasure ∧
      Measure.map (fun ω (y : cellIndex d n (l - 2)) ↦
          cellMatrix M.nu_pos hl (z := z) (z' := z + y) (by simp) ω) M.P.toMeasure =
        Measure.map (fun ω (y : cellIndex d n (l - 2)) ↦
          cellMatrix M.nu_pos hl (z := 0) (z' := y) (by simp) ω) M.P.toMeasure :=
  AnomalousScaling.Pullback.haar_stationarity d hd cstar hcstar γ hγ M hM hR n e e' he he'

end

end AnomalousScaling.Provider
