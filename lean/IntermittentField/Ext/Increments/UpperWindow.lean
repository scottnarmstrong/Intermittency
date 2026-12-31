module

public import IntermittentField.Frozen.Defs.incrementMoment
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.blockLength
import IntermittentField.Ext.Increments.Outer
import MatrixChaos.Frozen.Defs.frobNorm
import IntermittentField.Ext.Increments.UpperBound
import IntermittentField.Exponents.Conventions.Step.Short

/-! The finite-scale upper bound on the common order window. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

/-- Short structure-function growth controls the Frobenius series with one constant
for all models, directions, and depths. -/
theorem inc_upper_window (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γB crg : ℝ, 0 < γB ∧ 0 < crg ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      ∀ p : ℝ, ∀ hp : 2 ≤ p, p ≤ crg * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∃ C : ℝ, 0 < C ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      (∀ᵐ ω ∂M.P.toMeasure, ∀ e : Vec d, inviscidSolution 0 e ω =
        fun x ↦ ∑ i, e i * inviscidSolution 0 (Pi.single i 1) ω x) →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ N : ℤ, ∀ hN : 4 ≤ N, ∀ r : ℝ,
      (3 : ℝ) ^ (-N - 1) ≤ r → r < (3 : ℝ) ^ (-N) →
      ∀ hr : r ∈ Set.Ioc 0 ((3 : ℝ) ^ (-4 : ℤ)),
      let Sph := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
      let F (ω : ℤ → ShellField d) := ⨆ (e : Sph) (v : Sph),
        ENNReal.ofReal (inviscidIncrement hd p (zero_lt_two.trans_le hp) e (radialDisplacement r hr v) ω)
      AEMeasurable F M.P.toMeasure →
        (∫⁻ ω, F ω ∂M.P.toMeasure) ≤ ENNReal.ofReal (C * r ^ p) * inviscidStructureFn M e' p N (by omega) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨γf, cf, hγf, hcf, HF⟩ := inc_outer_frob_moment d hd cstar hcstar κ hκ
  obtain ⟨γs, cs, Cs, hγs, hcs, _, HS⟩ := exconv_short d hd cstar hcstar κ hκ
  refine ⟨min γf γs, min cf cs, lt_min hγf hγs, lt_min hcf hcs, ?_⟩
  intro γ hγ hγle p hp hp'
  have hg : 0 ≤ (γ * (blockLength κ γ : ℝ)) ^ (-(1 / 2 : ℝ)) := by
    have hh : 0 ≤ blockLength κ γ := Int.ceil_nonneg
      (mul_nonneg (by linarith [hκ.1]) (abs_nonneg _))
    exact Real.rpow_nonneg (mul_nonneg hγ.le (by exact_mod_cast hh)) _
  obtain ⟨Df, hDf, HF⟩ := HF γ hγ (hγle.trans (min_le_left _ _)) p hp
    (hp'.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hg))
  obtain ⟨hξ, Ds, hDs, HS⟩ := HS γ hγ (hγle.trans (min_le_right _ _)) p hp
    (hp'.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hg))
  obtain ⟨C, hC, HC⟩ := inc_lintegral_directionSup_le d hd p hp (Df * Ds) (mul_pos hDf hDs)
  refine ⟨C, hC, fun M hM hrot hlin e' he' N hN r hrlo hrhi hr ↦ ?_⟩
  intro Sph F hF
  let B (k : ℤ) (ω : ℤ → ShellField d) := cellAvg (cellIndex d k (-1)) fun y ↦
    MatrixChaos.frobNorm (inviscidCellMatrix 0 (latticePt k y) k ω) ^ p
  have H (s : ℕ) : AEMeasurable (B (-N - s)) M.P.toMeasure ∧
      (∫⁻ ω, ENNReal.ofReal (B (-N - s) ω) ∂M.P.toMeasure) ≤
        ENNReal.ofReal Df * inviscidStructureFn M e' p (N + s) (by omega) := by
    have H := HF M hM hrot e' he' (N + s) (by omega)
    change AEMeasurable (B (-(N + s))) M.P.toMeasure ∧
      (∫⁻ ω, ENNReal.ofReal (B (-(N + s)) ω) ∂M.P.toMeasure) ≤ _ at H
    rwa [show -(N + (s : ℤ)) = -N - s by ring] at H
  refine HC M hlin e' N hN r hrlo hrhi hr hF (fun s ↦ (H s).1) (fun s ↦ (H s).2.trans ?_)
  have hf := (HS M hM hrot e' he' (N + s) (by omega) 0).2.1
  have hf₀ := (HS M hM hrot e' he' N (by omega) 0).2.1
  have hs := (HS M hM hrot e' he' N (by omega) s).2.2
  have hpow : (3 : ℝ) ^ (γ * growthExponent d p * (1 + Cs / blockLength κ γ) * (s : ℝ)) ≤
      (3 : ℝ) ^ (p / 2 * (s : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hξ.le (Nat.cast_nonneg s))
  have hle : inviscidStructureFn M e' p (N + s) (by omega) ≤
      ENNReal.ofReal (Ds * (3 : ℝ) ^ (p / 2 * (s : ℝ))) * inviscidStructureFn M e' p N (by omega) := by
    rw [← ENNReal.ofReal_toReal hf.ne, ← ENNReal.ofReal_toReal hf₀.ne, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hs.trans (by gcongr))
  refine (mul_le_mul_right hle _).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hDf.le, mul_assoc]

end IntermittentField
