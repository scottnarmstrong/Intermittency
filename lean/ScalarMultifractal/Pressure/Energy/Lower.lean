module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import ScalarMultifractal.Frozen.Defs.cellDensityAvg
public import ScalarMultifractal.Frozen.Defs.energyCellMass
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Block.Remainders.Columns
import IntermittentField.Frozen.isEnergyMeasure_properties
import ScalarMultifractal.Cells.Family
import ScalarMultifractal.Growth.Directions.Inviscid
import ScalarMultifractal.Growth.Directions.Monotone
import ScalarMultifractal.Pressure.Energy.Mean

/-!
# The lower bound for the annealed energy

`𝔼 E_N(q) ≥ c (N+3)^{-12q} 3^{-γqN} 𝒮_p(N)`, `q = p/2`, for the trace and for every direction `ξ`, uniformly in `ξ`, in
the unit vector `e'` of the structure function and in `1 ≤ p ≤ P` (Step 3 of the proof of Theorem 3.6(a),
`sections/06-pressure.tex:140`). The first expectation bound is combined with the comparison of the directions (Lemma
6.4(b)), and the error is absorbed by `𝒮_p ≥ (3/4)^p`.
-/

public section

open MeasureTheory Filter Topology Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency ScalarMultifractal.Cells
open scoped ENNReal

namespace ScalarMultifractal.Pressure.Energy

variable {d : ℕ}

/-- The mean energy of the trace is at least that of a coordinate direction. -/
private theorem lintegral_direction_le_trace {M : ABKModel d}
    {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)}
    (hμ : ∀ᵐ ω ∂M.P.toMeasure, ∀ E, MeasurableSet E → (μ ω E).PosSemidef) (a : Fin d) {q : ℝ} (hq : 0 < q)
    (n : ℤ) (hn : n ≤ -2) :
    ∫⁻ ω, cellDensityAvg (energyCellMass (some ⟨Pi.single a 1, bkrem_vecNorm_single a⟩) (μ ω)) q hq 0 (-2) n hn
        ∂M.P.toMeasure ≤
      ∫⁻ ω, cellDensityAvg (energyCellMass none (μ ω)) q hq 0 (-2) n hn ∂M.P.toMeasure := by
  refine lintegral_mono_ae (hμ.mono fun ω hω ↦ ?_)
  refine ENNReal.div_le_div_right (Finset.sum_le_sum fun Q hQ ↦ ?_) _
  have hQm : MeasurableSet Q := by
    obtain ⟨y, -, rfl⟩ := mem_cubeCells.1 hQ
    exact measurableSet_cube _ _
  refine ENNReal.rpow_le_rpow (ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal ?_) _) hq.le
  have h : vecDot (Pi.single a 1) (matVecMul (μ ω Q) (Pi.single a 1)) = μ ω Q a a := by
    simp [vecDot, matVecMul, Pi.single_apply]
  rw [h]
  exact Finset.single_le_sum (f := fun i ↦ μ ω Q i i) (fun i _ ↦ (hω Q hQm).diag_nonneg) (Finset.mem_univ a)

/-- Absorbing half of the left side: from `c F ≤ K E + R`, `S ≤ F` and `R ≤ (c/2) S` one gets `(c/2) K⁻¹ S ≤ E`. -/
private theorem absorb {c K : ℝ} (hc : 0 < c) (hK : 0 < K) {F S E R : ℝ≥0∞} (hS : S ≠ ⊤) (hSF : S ≤ F)
    (h : ENNReal.ofReal c * F ≤ ENNReal.ofReal K * E + R) (hR : R ≤ ENNReal.ofReal (c / 2) * S) :
    ENNReal.ofReal (c / 2 * K⁻¹) * S ≤ E := by
  have h1 : ENNReal.ofReal (c / 2) * S + ENNReal.ofReal (c / 2) * S ≤
      ENNReal.ofReal K * E + ENNReal.ofReal (c / 2) * S := by
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    exact (mul_le_mul_right hSF _).trans (h.trans (add_le_add_right hR _))
  have h2 := (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS)).1 h1
  have h3 := mul_le_mul_right h2 (ENNReal.ofReal K)⁻¹
  rw [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hK).ne' ENNReal.ofReal_ne_top,
    one_mul, ← ENNReal.ofReal_inv_of_pos hK, ← ENNReal.ofReal_mul (inv_nonneg.2 hK.le)] at h3
  rwa [mul_comm (c / 2)]

/-- **Lower bound for the annealed energy** (Step 3 of Theorem 3.6(a)). For every `N ≥ 2` and `1 ≤ p ≤ P`, the mean of
`E_N(p/2)`, for the trace and for every direction `ξ`, is at least
`c (N+3)^{-12(p/2)} 3^{-γ(p/2)N} 𝒮_p(N)`, with `c > 0` depending on `d, c⋆, P` only. -/
theorem exists_le_mean_energy (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (P : ℝ) :
    ∃ γ0 c : ℝ, 0 < γ0 ∧ 0 < c ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ (s : Option {ξ : Vec d // vecNorm ξ = 1}) (e' : Vec d), vecNorm e' = 1 →
      ∀ (p : ℝ) (hp : 1 ≤ p), p ≤ P → ∀ (N : ℤ) (hN : 2 ≤ N),
        ENNReal.ofReal (c * ((N : ℝ) + 3) ^ (-(12 * (p / 2))) * (3 : ℝ) ^ (-(γ * (p / 2) * N))) *
            inviscidStructureFn M e' p N hN ≤
          ∫⁻ ω, cellDensityAvg (energyCellMass s (μ ω)) (p / 2) (by linarith) 0 (-2) (-N) (by omega)
            ∂M.P.toMeasure := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ1, h1, H1⟩ := exists_mean_gradient_le d hd cstar hcstar
  obtain ⟨γ2, h2, H2⟩ := Growth.exists_inviscidStructureFn_directions d hd cstar hcstar P
  obtain ⟨γ3, h3, H3⟩ := Growth.exists_inviscidStructureFn_monotone d hd cstar hcstar
  obtain ⟨_, γ4, -, h4, H4⟩ := isEnergyMeasure_properties d hd cstar hcstar
  set c0 : ℝ := min (1 / (d : ℝ)) ((d : ℝ) ^ (-P / 2)) with hc0
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hc0' : 0 < c0 := lt_min (by positivity) (by positivity)
  obtain ⟨C, hC, HC⟩ := H1 P 0 (c0 / 2 * (3 / 4) ^ P) (by positivity)
  refine ⟨min (min γ1 γ2) (min γ3 γ4), c0 / 2 * C⁻¹, by positivity, by positivity,
    fun γ hγ hle M hM hrot μ hμ s e' he' p hp hpP N hN ↦ ?_⟩
  have hγ1 := hle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγ2 := hle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγ3 := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγ4 := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hp0 : 0 < p := by linarith
  have hdir (ξ : {ξ : Vec d // vecNorm ξ = 1}) :
      ENNReal.ofReal (c0 / 2 * C⁻¹ * ((N : ℝ) + 3) ^ (-(12 * (p / 2))) * (3 : ℝ) ^ (-(γ * (p / 2) * N))) *
          inviscidStructureFn M e' p N hN ≤
        ∫⁻ ω, cellDensityAvg (energyCellMass (some ξ) (μ ω)) (p / 2) (by linarith) 0 (-2) (-N) (by omega)
          ∂M.P.toMeasure := by
    obtain ⟨-, -, -, hF, -, hrow, -, -⟩ := H2 γ hγ hγ2 M hM hrot p hp hpP e' he' N hN
    obtain ⟨-, -, -, -, -, -, hcol, -⟩ := H2 γ hγ hγ2 M hM hrot p hp hpP ξ.1 ξ.2 N hN
    have hS := (H3 γ hγ hγ3 M hM hrot p hp e' he').2 N hN
    have h := absorb (K := C * ((N : ℝ) + 3) ^ (12 * (p / 2)) * (3 : ℝ) ^ (γ * (p / 2) * N)) hc0'
      (by positivity) (hrow.trans_lt hF).ne hrow
      (hcol.trans (HC γ hγ hγ1 M hM hrot μ hμ ξ p hp0 hpP N hN)) (by
        refine le_trans ?_ (mul_le_mul_right hS _)
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [zero_mul, neg_zero, Real.rpow_zero, mul_one]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hpP) (by positivity))
    refine le_trans (le_of_eq ?_) h
    congr 2
    rw [Real.rpow_neg (by positivity), Real.rpow_neg three_pos.le, mul_inv, mul_inv]
    ring
  cases s with
  | some ξ => exact hdir ξ
  | none =>
    exact (hdir ⟨Pi.single 0 1, bkrem_vecNorm_single 0⟩).trans
      (lintegral_direction_le_trace (H4 γ hγ hγ4 M hM hrot μ hμ).1 0 (by linarith) (-N) (by omega))

end ScalarMultifractal.Pressure.Energy
