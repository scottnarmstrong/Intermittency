module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Block.Remainders.Columns
public import IntermittentField.Frozen.Defs.energyTensor
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.dissipation
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Proof.Recurrence.Observations
import IntermittentField.Equipartition.EnergyMean
import IntermittentField.Equipartition.Measurable
import IntermittentField.Exponents.Quenched.Trace
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Genealogy.Split.Main.Scales
import LagrangianIntermittency.Cubes.Oscillation.Measurable
import LagrangianIntermittency.Frozen.dissipation_eq_sigmaBar_mul_vecDot_energyTensor
import ScalarMultifractal.Typical.Height.Direction
import ScalarMultifractal.Typical.Height.Gradient

/-! # From the directions to the trace (Proposition 10.8, Step 6)

Source: `sections/10b-heights.tex:52,77`. The energy density `Y` of a cell is `ξ·𝕐ξ` for a unit vector `ξ`, or `tr 𝕐/d`. With
`Y_a` that of the direction `e_a`, `Y ≥ Y_1/d` and `Y^q ≤ ∑_a Y_a^q`, so the bounds for the directions give those for the trace. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField LagrangianIntermittency
open scoped ENNReal

namespace ScalarMultifractal.Typical.Height

variable {d : ℕ}

/-- The energy density of a tensor: `ξ·A ξ` for a unit vector `ξ`, and `tr A/d` for `none`. -/
@[expose] noncomputable def cellDensity (s : Option {ξ : Vec d // vecNorm ξ = 1}) (A : Mat d) : ℝ :=
  match s with
  | none => (d : ℝ)⁻¹ * Matrix.trace A
  | some ξ => vecDot ξ.1 (matVecMul A ξ.1)

/-- The coordinate direction `e_a`. -/
@[expose] def coordDirection (a : Fin d) : {ξ : Vec d // vecNorm ξ = 1} := ⟨Pi.single a 1, bkrem_vecNorm_single a⟩

/-- `tr A/d` is the average of `e_a·A e_a`. -/
theorem cellDensity_none (A : Mat d) :
    cellDensity none A = (d : ℝ)⁻¹ * ∑ a : Fin d, cellDensity (some (coordDirection a)) A := by
  refine congrArg _ (Finset.sum_congr rfl fun a _ ↦ ?_)
  simp [cellDensity, coordDirection, vecDot, matVecMul, Pi.single_apply]

/-- A tensor with nonnegative quadratic form has nonnegative densities. -/
theorem cellDensity_nonneg {A : Mat d} (h : ∀ ξ : Vec d, 0 ≤ vecDot ξ (matVecMul A ξ))
    (s : Option {ξ : Vec d // vecNorm ξ = 1}) : 0 ≤ cellDensity s A := by
  cases s with
  | none =>
    rw [cellDensity_none]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ ↦ h _)
  | some ξ => exact h _

/-- The densities of a random tensor with measurable quadratic forms are measurable. -/
theorem measurable_cellDensity {Ω : Type*} [MeasurableSpace Ω] {A : Ω → Mat d}
    (h : ∀ ξ : Vec d, Measurable fun ω ↦ vecDot ξ (matVecMul (A ω) ξ))
    (s : Option {ξ : Vec d // vecNorm ξ = 1}) : Measurable fun ω ↦ cellDensity s (A ω) := by
  cases s with
  | none =>
    simp only [cellDensity_none]
    exact (Finset.measurable_fun_sum _ fun a _ ↦ h _).const_mul _
  | some ξ => exact h _

/-- A cell average of measurable functions is measurable. -/
theorem measurable_cellAvg {Ω : Type*} [MeasurableSpace Ω] {I : Set (Fin d → ℤ)} (hI : I.Finite) {f : I → Ω → ℝ}
    (hf : ∀ y, Measurable (f y)) : Measurable fun ω ↦ cellAvg I fun y ↦ f y ω :=
  quenched_measurable_cellAvg hI hf

/-- The two bounds of the power of the density of the trace. -/
private theorem cellDensity_none_rpow_mem (hd : 1 ≤ d) {A : Mat d} (h : ∀ ξ : Vec d, 0 ≤ vecDot ξ (matVecMul A ξ)) {q : ℝ}
    (hq : 0 ≤ q) (hq2 : q ≤ 2) (b : Fin d) :
    ((d : ℝ) ^ 2)⁻¹ * cellDensity (some (coordDirection b)) A ^ q ≤ cellDensity none A ^ q ∧
      cellDensity none A ^ q ≤ ∑ a : Fin d, cellDensity (some (coordDirection a)) A ^ q := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h0 (a : Fin d) : 0 ≤ cellDensity (some (coordDirection a)) A := cellDensity_nonneg h _
  constructor
  · have h1 : (d : ℝ)⁻¹ * cellDensity (some (coordDirection b)) A ≤ cellDensity none A := by
      rw [cellDensity_none]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun a _ ↦ h0 a) (Finset.mem_univ b)) (by positivity)
    refine le_trans ?_ (Real.rpow_le_rpow (mul_nonneg (by positivity) (h0 b)) h1 hq)
    rw [Real.mul_rpow (by positivity) (h0 b), Real.inv_rpow (by positivity)]
    refine mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) ?_) (Real.rpow_nonneg (h0 b) _)
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hd1 hq2
  · obtain ⟨c, -, hc⟩ := Finset.exists_max_image Finset.univ (fun a ↦ cellDensity (some (coordDirection a)) A) ⟨b, Finset.mem_univ b⟩
    have h1 : cellDensity none A ≤ cellDensity (some (coordDirection c)) A := by
      rw [cellDensity_none, inv_mul_le_iff₀ (by positivity)]
      refine (Finset.sum_le_card_nsmul _ _ _ fun a ha ↦ hc a ha).trans_eq ?_
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (Real.rpow_le_rpow (cellDensity_nonneg h _) h1 hq).trans
      (Finset.single_le_sum (f := fun a ↦ cellDensity (some (coordDirection a)) A ^ q)
        (fun a _ ↦ Real.rpow_nonneg (h0 a) _) (Finset.mem_univ c))

/-- **From the directions to the trace.** Bounds for the moments of all directions give bounds for all densities. -/
theorem lintegral_cellAvg_cellDensity_mem {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (hd : 1 ≤ d)
    {I : Set (Fin d → ℤ)} (hI : I.Finite) {A : I → Ω → Mat d}
    (hA : ∀ y, ∀ ξ : Vec d, Measurable fun ω ↦ vecDot ξ (matVecMul (A y ω) ξ))
    (h0 : ∀ᵐ ω ∂P, ∀ y, ∀ ξ : Vec d, 0 ≤ vecDot ξ (matVecMul (A y ω) ξ)) {q a b : ℝ} (hq : 0 ≤ q) (hq2 : q ≤ 2)
    (H : ∀ ξ : {ξ : Vec d // vecNorm ξ = 1},
      (∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ cellDensity (some ξ) (A y ω) ^ q) ∂P) ∈
        Set.Icc (ENNReal.ofReal (Real.exp a)) (ENNReal.ofReal (Real.exp b)))
    (s : Option {ξ : Vec d // vecNorm ξ = 1}) :
    (∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ cellDensity s (A y ω) ^ q) ∂P) ∈
      Set.Icc (ENNReal.ofReal (Real.exp (a - 2 * Real.log d))) (ENNReal.ofReal (Real.exp (b + 2 * Real.log d))) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hl : 0 ≤ Real.log d := Real.log_nonneg hd1
  have hfin := hI.fintype
  cases s with
  | some ξ =>
    exact Set.Icc_subset_Icc (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith)))
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))) (H ξ)
  | none =>
    constructor
    · let b₀ : Fin d := ⟨0, hd⟩
      calc ENNReal.ofReal (Real.exp (a - 2 * Real.log d))
          = ENNReal.ofReal ((d : ℝ) ^ 2)⁻¹ * ENNReal.ofReal (Real.exp a) := by
            rw [← ENNReal.ofReal_mul (by positivity), Real.exp_sub, two_mul, Real.exp_add, Real.exp_log hd0]
            congr 1
            field_simp
        _ ≤ ENNReal.ofReal ((d : ℝ) ^ 2)⁻¹ * _ := mul_le_mul' le_rfl (H (coordDirection b₀)).1
        _ = ∫⁻ ω, ENNReal.ofReal (((d : ℝ) ^ 2)⁻¹ *
              cellAvg I fun y ↦ cellDensity (some (coordDirection b₀)) (A y ω) ^ q) ∂P := by
            simp only [ENNReal.ofReal_mul (show 0 ≤ ((d : ℝ) ^ 2)⁻¹ by positivity)]
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ _ := by
            refine lintegral_mono_ae (h0.mono fun ω hω ↦ ENNReal.ofReal_le_ofReal ?_)
            refine le_trans (le_of_eq ?_) (gndesc_cellAvg_mono hI fun y ↦ (cellDensity_none_rpow_mem hd (hω y) hq hq2 b₀).1)
            simp only [cellAvg, finsum_eq_sum_of_fintype]
            rw [← mul_div_assoc, Finset.mul_sum]
    · calc _ ≤ ∫⁻ ω, ∑ a : Fin d, ENNReal.ofReal (cellAvg I fun y ↦ cellDensity (some (coordDirection a)) (A y ω) ^ q) ∂P := by
            refine lintegral_mono_ae (h0.mono fun ω hω ↦ ?_)
            refine (ENNReal.ofReal_le_ofReal ((gndesc_cellAvg_mono hI fun y ↦
              (cellDensity_none_rpow_mem hd (hω y) hq hq2 ⟨0, hd⟩).2).trans_eq (gndesc_cellAvg_sum hI Finset.univ
                fun a y ↦ cellDensity (some (coordDirection a)) (A y ω) ^ q))).trans ?_
            exact Finset.le_sum_of_subadditive _ ENNReal.ofReal_zero.le (fun _ _ ↦ ENNReal.ofReal_add_le) _ _
        _ = ∑ a : Fin d, ∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ cellDensity (some (coordDirection a)) (A y ω) ^ q) ∂P :=
            lintegral_finsetSum _ fun a _ ↦ (measurable_cellAvg hI fun y ↦ (hA y _).pow_const q).ennreal_ofReal
        _ ≤ d * ENNReal.ofReal (Real.exp b) := by
            refine (Finset.sum_le_card_nsmul _ _ _ fun a _ ↦ (H (coordDirection a)).2).trans_eq ?_
            rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ _ := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hd0.le]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [Real.exp_add, two_mul, Real.exp_add, Real.exp_log hd0, mul_comm]
            exact mul_le_mul_of_nonneg_left (by nlinarith) (Real.exp_pos _).le

/-- The quadratic forms of the energy tensors of the cells of `□_{m-2}` are measurable and nonnegative. -/
theorem measurable_nonneg_energyTensor (M : ABKModel d) {n m : ℤ} (hnm : n + 2 ≤ m) (y : cellIndex d n (m - 2))
    (ξ : Vec d) :
    (Measurable fun ω ↦ vecDot ξ (matVecMul (energyTensor M m (cube (latticePt n y) n) ω) ξ)) ∧
      ∀ ω, 0 ≤ vecDot ξ (matVecMul (energyTensor M m (cube (latticePt n y) n) ω) ξ) :=
  have hQ := liosc_cube_subset (j := n) (by omega : n ≤ m - 2) y.2
  ⟨equi_measurable_energyTensor M m n _ ξ hQ, equi_energy_nonneg M m n _ ξ hQ⟩

/-- For a unit vector `ξ` the density of a cell `Q` is `ν ⨍_Q |∇u_m[ξ]|²/σ̄_m(ν)`. -/
theorem cellDensity_energyTensor_eq (M : ABKModel d) {n m : ℤ} (hnm : n + 2 ≤ m) (y : cellIndex d n (m - 2))
    (ξ : {ξ : Vec d // vecNorm ξ = 1}) (ω : ℤ → ShellField d) :
    cellDensity (some ξ) (energyTensor M m (cube (latticePt n y) n) ω) =
      dissipation M m (cube (latticePt n y) n) ξ.1 ω / sigmaBar M m := by
  have hσ : sigmaBar M m ≠ 0 := (Annealed.sigmaBar M m).2.ne'
  rw [dissipation_eq_sigmaBar_mul_vecDot_energyTensor M m _ n (liosc_cube_subset (j := n) (by omega) y.2),
    mul_div_cancel_left₀ _ hσ]
  rfl

/-- **The moments of the energy of the cells at positive viscosity** (the first bound of Proposition 10.8, in
cell-average form), for every direction and for the trace. -/
theorem exists_viscous_moment (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ s : Option {ξ : Vec d // vecNorm ξ = 1}, ∀ n m : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ 1 →
      ∀ q : ℝ, 3 / 4 ≤ q → q ≤ 5 / 4 →
      let H := height M.nu γ cstar m n
      (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
          cellDensity s (energyTensor M m (cube (latticePt n y) n) ω) ^ q) ∂M.P.toMeasure) ∈
        Set.Icc (ENNReal.ofReal (Real.exp (2 / ((d : ℝ) + 2) * (q * (q - 1)) * H - C * (1 + H / blockLength κ γ))))
          (ENNReal.ofReal (Real.exp (2 / ((d : ℝ) + 2) * (q * (q - 1)) * H + C * (1 + H / blockLength κ γ)))) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C, γ₁, hC, hγ₁, H1⟩ := exists_direction_moment d hd cstar hcstar κ hκ
  obtain ⟨γ₂, hγ₂, -, H2⟩ := exists_threshold hκ.1 1 1 one_pos
  have hl : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  refine ⟨C + 2 * Real.log d, min γ₁ γ₂, by positivity, by positivity,
    fun γ hγ hle M hM hrot s n m hnm hρ q hq hqP ↦ ?_⟩
  obtain ⟨hh, -, -⟩ := H2 γ hγ (hle.trans (min_le_right _ _))
  intro H
  have hH0 : 0 ≤ H := gnsplit_height_nonneg hγ hcstar.1 (by omega)
  have hHh : 0 ≤ Real.log d * (H / blockLength κ γ) := by positivity
  have key (ξ : {ξ : Vec d // vecNorm ξ = 1}) := H1 γ hγ (hle.trans (min_le_left _ _)) M hM hrot q hq hqP ξ.1 ξ.2 n m hnm hρ
  have e (ξ : {ξ : Vec d // vecNorm ξ = 1}) (y : cellIndex d n (m - 2)) (ω : ℤ → ShellField d) :=
    (cellDensity_energyTensor_eq M hnm y ξ ω).symm
  simp only [e] at key
  refine Set.Icc_subset_Icc ?_ ?_ (lintegral_cellAvg_cellDensity_mem (P := M.P.toMeasure) (by omega)
    (finite_cellIndex d n (m - 2)) (A := fun y ω ↦ energyTensor M m (cube (latticePt n y) n) ω)
    (fun y ξ ↦ (measurable_nonneg_energyTensor M hnm y ξ).1)
    (.of_forall fun ω y ξ ↦ (measurable_nonneg_energyTensor M hnm y ξ).2 ω) (by linarith) (by linarith) key s)
  all_goals
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    linarith

end ScalarMultifractal.Typical.Height
