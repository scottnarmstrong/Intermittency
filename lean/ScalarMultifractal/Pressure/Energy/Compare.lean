module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.energyTensor
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import ScalarMultifractal.Frozen.Defs.energyCellMass
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.Defs.Box
import IntermittentField.Equipartition.EnergyMean
import IntermittentField.Equipartition.Measurable
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Frozen.isEnergyMeasure_properties
import IntermittentField.Frozen.tendsto_cubeMatrix_inviscidCellMatrix
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Inviscid.Limit.Dict

/-!
# Moments of one cell at zero and at small positive viscosity

For a cube `Q ⊆ D`, a unit vector `ξ` and every order `q > 0`, the moments of order `q` of `ξ·𝕐_Q ξ` and
`ξ·𝕐^ν_Q ξ`, and those of `|𝔹_Q ξ|` and `|𝔹^ν_Q ξ|`, agree up to the factor `2^q` and an error which tends to zero as
`ν ↓ 0` (*The intermittent field*, Theorem 3.1(b),(d)). This is the passage `ν ↓ 0` of Step 3 of the proof of Theorem
3.6(a) of *The multifractal structure* (`sections/06-pressure.tex:140`), at all orders at once: below the order one
the moments are not norms, and the factor `2^q` is harmless there.
-/

public section

open MeasureTheory Filter Topology Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.Pressure.Energy

variable {d : ℕ}

/-- The moments of `f ≤ g + e` at every order `q ≥ 0`. -/
private theorem lintegral_rpow_le_of_le_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g e : Ω → ℝ≥0∞} (h : ∀ ω, f ω ≤ g ω + e ω) (hg : AEMeasurable g P) {q : ℝ} (hq : 0 ≤ q) :
    ∫⁻ ω, f ω ^ q ∂P ≤ 2 ^ q * (∫⁻ ω, g ω ^ q ∂P + ∫⁻ ω, e ω ^ q ∂P) := by
  rw [← lintegral_add_left' (hg.pow_const q),
    ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq ENNReal.ofNat_ne_top)]
  refine lintegral_mono fun ω ↦ ?_
  have h1 : f ω ≤ 2 * max (g ω) (e ω) := by
    rw [two_mul]
    exact (h ω).trans (add_le_add (le_max_left _ _) (le_max_right _ _))
  refine (ENNReal.rpow_le_rpow h1 hq).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq]
  refine mul_le_mul_right ?_ _
  rcases max_cases (g ω) (e ω) with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h2]
  · exact le_self_add
  · exact le_add_self

/-- A bound with an error which tends to zero as `ν ↓ 0` is a bound without error. -/
theorem le_const_mul_of_tendsto_zero {e : {v : ℝ // 0 < v} → ℝ≥0∞}
    (he : Tendsto e (comap Subtype.val (𝓝[>] 0)) (𝓝 0)) {x b K : ℝ≥0∞} (hK : K ≠ ⊤)
    (h : ∀ᶠ ν in comap Subtype.val (𝓝[>] 0), x ≤ K * (b + e ν)) : x ≤ K * b := by
  have := ivlim_neBot
  have h1 : Tendsto (fun ν ↦ K * (b + e ν)) (comap Subtype.val (𝓝[>] 0)) (𝓝 (K * (b + 0))) :=
    ENNReal.Tendsto.const_mul (tendsto_const_nhds.add he) (Or.inr hK)
  rw [add_zero] at h1
  exact ge_of_tendsto h1 h

/-- The density `ξ·𝕐_Q ξ` of the energy measure on a cube, as a real number. -/
theorem energyCellMass_div_volume (ξ : {ξ : Vec d // vecNorm ξ = 1})
    (A : VectorMeasure (Vec d) (Mat d)) (c : Vec d) (n : ℤ) :
    energyCellMass (some ξ) A (cube c n) / volume (cube c n) =
      ENNReal.ofReal ((volume (cube c n)).toReal⁻¹ * vecDot ξ.1 (matVecMul (A (cube c n)) ξ.1)) := by
  have hv : 0 < (volume (cube c n)).toReal := by
    rw [TwoLevel.chain_volume_cube]
    positivity
  rw [ENNReal.ofReal_mul (inv_nonneg.2 hv.le), ENNReal.ofReal_inv_of_pos hv,
    ENNReal.ofReal_toReal (volume_cube_lt_top c n).ne, mul_comm]
  rfl

/-- The mass of a Borel set is measurable in the shells. -/
theorem measurable_energyCellMass {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)}
    (hμ : ∀ E, MeasurableSet E → Measurable fun ω ↦ μ ω E)
    (s : Option {ξ : Vec d // vecNorm ξ = 1}) {E : Set (Vec d)} (hE : MeasurableSet E) :
    Measurable fun ω ↦ energyCellMass s (μ ω) E := by
  cases s with
  | none =>
    have h : Continuous fun A : Mat d ↦ Matrix.trace A := continuous_id.matrix_trace
    exact (h.measurable.comp (hμ E hE)).ennreal_ofReal
  | some ξ =>
    have h : Continuous fun A : Mat d ↦ vecDot ξ.1 (matVecMul A ξ.1) := by
      unfold vecDot matVecMul
      fun_prop
    exact (h.measurable.comp (hμ E hE)).ennreal_ofReal

/-- The quadratic forms of `𝕐^ν_Q` and `|Q|⁻¹ 𝓜(Q)` differ by at most `|Q|⁻¹` times the error of
`isEnergyMeasure_properties`. -/
private theorem abs_quad_energyTensor_sub_le [NeZero d] (M : ABKModel d) (A : Mat d) (ω : ℤ → ShellField d)
    {ξ : Vec d} (hξ : vecNorm ξ = 1) (Q : Set (Vec d)) :
    |vecDot ξ (matVecMul (energyTensor M 0 Q ω) ξ) - (volume Q).toReal⁻¹ * vecDot ξ (matVecMul A ξ)| ≤
      (volume Q).toReal⁻¹ * matrixOperatorNorm
        ((M.nu / sigmaBar M 0) • (Matrix.of fun a b ↦ ∫ x in Q,
          ((gradMatrix M.nu_pos 0 ω x).transpose * gradMatrix M.nu_pos 0 ω x) a b) - A) := by
  set G : Mat d := (M.nu / sigmaBar M 0) • (Matrix.of fun a b ↦ ∫ x in Q,
    ((gradMatrix M.nu_pos 0 ω x).transpose * gradMatrix M.nu_pos 0 ω x) a b) with hG
  have h1 : energyTensor M 0 Q ω = (volume Q).toReal⁻¹ • G := by
    ext a b
    simp only [hG, energyTensor, volumeAverageMat, volumeAverage, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply]
    ring
  have h2 : vecDot ξ (matVecMul (energyTensor M 0 Q ω) ξ) -
      (volume Q).toReal⁻¹ * vecDot ξ (matVecMul A ξ) =
      (volume Q).toReal⁻¹ * vecDot ξ (matVecMul (G - A) ξ) := by
    rw [h1]
    simp only [vecDot, matVecMul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_mul,
      Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h3 := abs_vecDot_matVecMul_le_matrixOperatorNorm_mul_vecNormSq (G - A) ξ
  rw [← vecNorm_sq_eq_vecNormSq, hξ, one_pow, mul_one] at h3
  rw [h2, abs_mul, abs_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)]
  exact mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 ENNReal.toReal_nonneg)

/-- **The energy of one cube at zero and at positive viscosity.** For `Q ⊆ D`, a unit vector `ξ` and `q > 0`, the
moments of order `q` of `ξ·𝕐_Q ξ` and of `ξ·𝕐^ν_Q ξ` bound each other up to the factor `2^q` and an error `e ν → 0`. -/
theorem exists_energy_moment_compare (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ (ξ : {ξ : Vec d // vecNorm ξ = 1}) (c : Vec d) (n : ℤ), cube c n ⊆ cube 0 0 → ∀ q : ℝ, 0 < q →
      ∃ e : {v : ℝ // 0 < v} → ℝ≥0∞, Tendsto e (comap Subtype.val (𝓝[>] 0)) (𝓝 0) ∧
        ∀ ν : {v : ℝ // 0 < v},
          ∫⁻ ω, (energyCellMass (some ξ) (μ ω) (cube c n) / volume (cube c n)) ^ q ∂M.P.toMeasure ≤
            2 ^ q * (∫⁻ ω, ENNReal.ofReal (vecDot ξ.1 (matVecMul (energyTensor
              { M with nu := ν.1, nu_pos := ν.2 } 0 (cube c n) ω) ξ.1) ^ q) ∂M.P.toMeasure + e ν) ∧
          ∫⁻ ω, ENNReal.ofReal (vecDot ξ.1 (matVecMul (energyTensor
              { M with nu := ν.1, nu_pos := ν.2 } 0 (cube c n) ω) ξ.1) ^ q) ∂M.P.toMeasure ≤
            2 ^ q * (∫⁻ ω, (energyCellMass (some ξ) (μ ω) (cube c n) / volume (cube c n)) ^ q
              ∂M.P.toMeasure + e ν) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨_, γA, -, hγA, H⟩ := isEnergyMeasure_properties d hd cstar hcstar
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot μ hμ ξ c n hQ q hq ↦ ?_⟩
  have hball := Dimension.cube_eq_ball c n
  have hlim := ((H γ hγ hle M hM hrot μ hμ).2.1 c ((3 : ℝ) ^ n / 2) (by positivity)
    (hball ▸ hQ.trans subset_closure)).1 q hq
  rw [← hball] at hlim
  set v : ℝ := (volume (cube c n)).toReal⁻¹ with hv
  have hv0 : 0 ≤ v := inv_nonneg.2 ENNReal.toReal_nonneg
  let Mν : {v : ℝ // 0 < v} → ABKModel d := fun ν ↦ { M with nu := ν.1, nu_pos := ν.2 }
  let E : {v : ℝ // 0 < v} → (ℤ → ShellField d) → ℝ := fun ν ω ↦ matrixOperatorNorm
    ((ν.1 / sigmaBar (Mν ν) 0) • (Matrix.of fun a b ↦ ∫ x in cube c n,
      ((gradMatrix ν.2 0 ω x).transpose * gradMatrix ν.2 0 ω x) a b) - μ ω (cube c n))
  let Y : {v : ℝ // 0 < v} → (ℤ → ShellField d) → ℝ := fun ν ω ↦
    vecDot ξ.1 (matVecMul (energyTensor (Mν ν) 0 (cube c n) ω) ξ.1)
  have hY0 (ν ω) : 0 ≤ Y ν ω := equi_energy_nonneg (Mν ν) 0 n c ξ.1 hQ ω
  have hYm (ν) : Measurable (Y ν) := equi_measurable_energyTensor (Mν ν) 0 n c ξ.1 hQ
  have hE0 (ν ω) : 0 ≤ E ν ω := matrixOperatorNorm_nonneg _
  have hdiff (ν ω) : |Y ν ω - v * vecDot ξ.1 (matVecMul (μ ω (cube c n)) ξ.1)| ≤ v * E ν ω :=
    abs_quad_energyTensor_sub_le (Mν ν) (μ ω (cube c n)) ω ξ.2 (cube c n)
  have hYq (ν) : ∫⁻ ω, ENNReal.ofReal (Y ν ω) ^ q ∂M.P.toMeasure =
      ∫⁻ ω, ENNReal.ofReal (Y ν ω ^ q) ∂M.P.toMeasure :=
    lintegral_congr fun ω ↦ ENNReal.ofReal_rpow_of_nonneg (hY0 ν ω) hq.le
  have hmm := (measurable_energyCellMass hμ.2.1 (some ξ) (measurableSet_cube c n)).div_const
    (volume (cube c n))
  refine ⟨fun ν ↦ ∫⁻ ω, ENNReal.ofReal (v * E ν ω) ^ q ∂M.P.toMeasure, ?_, fun ν ↦ ⟨?_, ?_⟩⟩
  · have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (v ^ q)) hlim (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h1
    refine h1.congr fun ν ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ω ↦ ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hv0 (hE0 ν ω)) hq.le, Real.mul_rpow hv0 (hE0 ν ω),
      ENNReal.ofReal_mul (Real.rpow_nonneg hv0 _)]
  · refine (lintegral_rpow_le_of_le_add (fun ω ↦ ?_) (hYm ν).ennreal_ofReal.aemeasurable hq.le).trans_eq
      (congrArg (fun x ↦ 2 ^ q * (x + _)) (hYq ν))
    rw [energyCellMass_div_volume, ← ENNReal.ofReal_add (hY0 ν ω) (mul_nonneg hv0 (hE0 ν ω))]
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 (hdiff ν ω)).1])
  · refine (hYq ν).symm.trans_le (lintegral_rpow_le_of_le_add (fun ω ↦ ?_) hmm.aemeasurable hq.le)
    rw [energyCellMass_div_volume]
    refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
    linarith [(abs_le.1 (hdiff ν ω)).2]

/-- **The mean gradient of one cell at zero and at positive viscosity.** For `Q ⊆ D`, a unit vector `ξ` and `p > 0`, the
moment of order `p` of `|𝔹_Q ξ|` is at most `2^p` times that of `|𝔹^ν_Q ξ|`, up to an error `e ν → 0`. -/
theorem exists_gradient_moment_compare (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ ξ : Vec d, vecNorm ξ = 1 → ∀ (n : ℤ) (y : Fin d → ℤ), cube (latticePt n y) n ⊆ cube 0 0 →
      ∀ p : ℝ, 0 < p →
      ∃ e : {v : ℝ // 0 < v} → ℝ≥0∞, Tendsto e (comap Subtype.val (𝓝[>] 0)) (𝓝 0) ∧
        ∀ ν : {v : ℝ // 0 < v},
          ∫⁻ ω, ENNReal.ofReal (vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt n y) n ω) ξ) ^ p)
              ∂M.P.toMeasure ≤
            2 ^ p * (∫⁻ ω, ENNReal.ofReal (vecNorm (matVecMul
              (cubeMatrix ν.2 0 0 (cube (latticePt n y) n) ω) ξ) ^ p) ∂M.P.toMeasure + e ν) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γA, hγA, H⟩ := tendsto_cubeMatrix_inviscidCellMatrix d hd cstar hcstar
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot ξ hξ n y hQ p hp ↦ ?_⟩
  refine ⟨_, (H γ hγ hle M hM hrot 0 n y hQ).2 p hp, fun ν ↦ ?_⟩
  simp only [← ENNReal.ofReal_rpow_of_nonneg (vecNorm_nonneg _) hp.le,
    ← ENNReal.ofReal_rpow_of_nonneg (matrixOperatorNorm_nonneg _) hp.le]
  have hc : Continuous fun A : Mat d ↦ vecNorm (matVecMul A ξ) := by
    unfold vecNorm matVecMul
    fun_prop
  refine lintegral_rpow_le_of_le_add (fun ω ↦ ?_) (hc.measurable.comp_aemeasurable
    (gndesc_aemeasurable_cubeMatrix { M with nu := ν.1, nu_pos := ν.2 } 0 0 (measurableSet_cube _ _)
      hQ)).ennreal_ofReal hp.le
  set B := inviscidCellMatrix 0 (latticePt n y) n ω
  set B' := cubeMatrix ν.2 0 0 (cube (latticePt n y) n) ω
  change _ ≤ ENNReal.ofReal (vecNorm (matVecMul B' ξ)) + _
  rw [← ENNReal.ofReal_add (vecNorm_nonneg _) (matrixOperatorNorm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : matVecMul B ξ = matVecMul B' ξ + (-1 : ℝ) • matVecMul (B' - B) ξ := by
    ext i
    simp [matVecMul, sub_mul, Finset.sum_sub_distrib]
  have h2 := vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm (B' - B) ξ
  rw [hξ, mul_one] at h2
  rw [h1]
  refine (norm_add_le (WithLp.toLp 2 (matVecMul B' ξ) : EuclideanSpace ℝ (Fin d)) _).trans
    (add_le_add_right ?_ _)
  refine le_trans (le_of_eq ?_) h2
  simp [vecNorm]

end ScalarMultifractal.Pressure.Energy
