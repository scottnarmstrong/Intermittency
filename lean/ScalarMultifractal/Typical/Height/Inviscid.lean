module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import ScalarMultifractal.Typical.Height.Trace
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Dissipation.Moments.Osc.Averages
import IntermittentField.Exponents.Joining.Main.Limit
import IntermittentField.Exponents.Second.Pass2.Integrate
import IntermittentField.Frozen.isEnergyMeasure_properties
import IntermittentField.Inviscid.Cells.Structure
import IntermittentField.Inviscid.Limit.Dict
import ScalarMultifractal.OrderOne.Inviscid.Transfer
import ScalarMultifractal.Pressure.Energy.Compare
import ScalarMultifractal.Typical.Height.Gradient

/-! # The energy moments of the cells at zero viscosity (Proposition 10.8, Step 6)

Source: `sections/10b-heights.tex:77`. At `ν = 0`, `m = 0`, `n = -N` the density `μ(Q)/|Q|` of a cell of `A_*` satisfies the
bounds at positive viscosity, with `H = (N - 2) γ log 3`: at fixed `γ` and `N` let `ν ↓ 0`. -/

public section

open MeasureTheory Filter Topology Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.Typical.Height

variable {d : ℕ}

/-- The density tensor `|Q|⁻¹ 𝓜(Q)` of the cell `Q = 3^n y + □_n` for the energy measure `μ`. -/
@[expose] noncomputable def cellTensor (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)) (n : ℤ) (y : Fin d → ℤ)
    (ω : ℤ → ShellField d) : Mat d :=
  (volume (cube (latticePt n y) n)).toReal⁻¹ • μ ω (cube (latticePt n y) n)

/-- The mean of a cell average, for functions which are nonnegative almost surely. -/
theorem lintegral_cellAvg_eq_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {I : Set (Fin d → ℤ)} [Fintype I]
    {f : I → Ω → ℝ} (hf : ∀ y, Measurable (f y)) (h0 : ∀ᵐ ω ∂P, ∀ y, 0 ≤ f y ω) :
    ∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ f y ω) ∂P =
      ENNReal.ofReal ((Nat.card I : ℝ)⁻¹) * ∑ y, ∫⁻ ω, ENNReal.ofReal (f y ω) ∂P := by
  have h1 := osc_lintegral_cellAvg P I (fun y ω ↦ max (f y ω) 0) (fun y ↦ (hf y).max measurable_const)
    fun y ω ↦ le_max_right _ _
  have e (x : ℝ) : ENNReal.ofReal (max x 0) = ENNReal.ofReal x := by simp [ENNReal.ofReal_max]
  simp only [e] at h1
  rw [← h1]
  refine lintegral_congr_ae (h0.mono fun ω hω ↦ ?_)
  simp only [max_eq_left (hω _)]

private theorem quad_smul (c : ℝ) (A : Mat d) (ξ : Vec d) :
    vecDot ξ (matVecMul (c • A) ξ) = c * vecDot ξ (matVecMul A ξ) := by
  simp only [vecDot, matVecMul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The quadratic forms of the density tensors are measurable. -/
theorem measurable_cellTensor {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)}
    (hμ : ∀ E, MeasurableSet E → Measurable fun ω ↦ μ ω E) (n : ℤ) (y : Fin d → ℤ) (ξ : Vec d) :
    Measurable fun ω ↦ vecDot ξ (matVecMul (cellTensor μ n y ω) ξ) := by
  have h : Continuous fun A : Mat d ↦ vecDot ξ (matVecMul A ξ) := by
    unfold vecDot matVecMul
    fun_prop
  simp only [cellTensor, quad_smul]
  exact (h.measurable.comp (hμ _ (measurableSet_cube _ _))).const_mul _

/-- The quadratic forms of the density tensors are nonnegative for a positive semidefinite measure. -/
theorem cellTensor_quad_nonneg {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)} {ω : ℤ → ShellField d}
    (h : ∀ E, MeasurableSet E → (μ ω E).PosSemidef) (n : ℤ) (y : Fin d → ℤ) (ξ : Vec d) :
    0 ≤ vecDot ξ (matVecMul (cellTensor μ n y ω) ξ) := by
  rw [cellTensor, quad_smul]
  exact mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (extwo_quad_nonneg (h _ (measurableSet_cube _ _)) ξ)

private theorem moment_eq_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {I : Set (Fin d → ℤ)} [Fintype I]
    (A : I → Ω → Mat d) {ξ : {ξ : Vec d // vecNorm ξ = 1}}
    (hA : ∀ y, Measurable fun ω ↦ vecDot ξ.1 (matVecMul (A y ω) ξ.1))
    (h0 : ∀ᵐ ω ∂P, ∀ y, 0 ≤ vecDot ξ.1 (matVecMul (A y ω) ξ.1)) (q : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ cellDensity (some ξ) (A y ω) ^ q) ∂P =
      ENNReal.ofReal ((Nat.card I : ℝ)⁻¹) * ∑ y, ∫⁻ ω, ENNReal.ofReal (cellDensity (some ξ) (A y ω) ^ q) ∂P :=
  lintegral_cellAvg_eq_sum (f := fun y ω ↦ cellDensity (some ξ) (A y ω) ^ q) (fun y ↦ (hA y).pow_const q)
    (h0.mono fun _ hω y ↦ Real.rpow_nonneg (hω y) q)

private theorem cell_moment_eq {P : Measure (ℤ → ShellField d)} {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)}
    (hpsd : ∀ᵐ ω ∂P, ∀ E, MeasurableSet E → (μ ω E).PosSemidef) (ξ : {ξ : Vec d // vecNorm ξ = 1}) (n : ℤ)
    (y : Fin d → ℤ) {q : ℝ} (hq : 0 < q) :
    ∫⁻ ω, ENNReal.ofReal (cellDensity (some ξ) (cellTensor μ n y ω) ^ q) ∂P =
      ∫⁻ ω, (energyCellMass (some ξ) (μ ω) (cube (latticePt n y) n) / volume (cube (latticePt n y) n)) ^ q ∂P := by
  refine lintegral_congr_ae (hpsd.mono fun ω hω ↦ ?_)
  have h0 : 0 ≤ cellDensity (some ξ) (cellTensor μ n y ω) := cellTensor_quad_nonneg hω n y ξ.1
  have h1 : energyCellMass (some ξ) (μ ω) (cube (latticePt n y) n) / volume (cube (latticePt n y) n) =
      ENNReal.ofReal (cellDensity (some ξ) (cellTensor μ n y ω)) := by
    rw [Pressure.Energy.energyCellMass_div_volume, ← quad_smul]
    rfl
  simp only [h1]
  exact (ENNReal.ofReal_rpow_of_nonneg h0 hq.le).symm

/-- One direction: the moments at `ν = 0` and at `ν > 0` agree up to the factor `2^q` and an error which tends to zero. -/
private theorem exists_compare (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ (ξ : {ξ : Vec d // vecNorm ξ = 1}) (n : ℤ), n ≤ -2 → ∀ q : ℝ, 0 < q →
      ∃ e : {v : ℝ // 0 < v} → ℝ≥0∞, Tendsto e (comap Subtype.val (𝓝[>] 0)) (𝓝 0) ∧
        ∀ ν : {v : ℝ // 0 < v},
          let S₀ := ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (-2)) fun y ↦
            cellDensity (some ξ) (cellTensor μ n y ω) ^ q) ∂M.P.toMeasure
          let S := ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (-2)) fun y ↦ cellDensity (some ξ)
            (energyTensor { M with nu := ν.1, nu_pos := ν.2 } 0 (cube (latticePt n y) n) ω) ^ q) ∂M.P.toMeasure
          S₀ ≤ 2 ^ q * (S + e ν) ∧ S ≤ 2 ^ q * (S₀ + e ν) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, hγ₁, H1⟩ := Pressure.Energy.exists_energy_moment_compare d hd cstar hcstar
  obtain ⟨_, γ₂, -, hγ₂, H2⟩ := isEnergyMeasure_properties d hd cstar hcstar
  refine ⟨min γ₁ γ₂, by positivity, fun γ hγ hle M hM hrot μ hμ ξ n hn q hq ↦ ?_⟩
  have hpsd := (H2 γ hγ (hle.trans (min_le_right _ _)) M hM hrot μ hμ).1
  have : Fintype (cellIndex d n (-2)) := (finite_cellIndex d n (-2)).fintype
  choose e he H using fun y : cellIndex d n (-2) ↦ H1 γ hγ (hle.trans (min_le_left _ _)) M hM hrot μ hμ ξ
    (latticePt n y) n (ivcells_cell_subset hn y.2) q hq
  set w : ℝ≥0∞ := ENNReal.ofReal ((Nat.card (cellIndex d n (-2)) : ℝ)⁻¹)
  refine ⟨fun ν ↦ w * ∑ y, e y ν, ?_, fun ν ↦ ?_⟩
  · have h := ENNReal.Tendsto.const_mul (a := w) (tendsto_finsetSum Finset.univ fun y _ ↦ he y)
      (Or.inr ENNReal.ofReal_ne_top)
    simpa using h
  intro S₀ S
  let Mν : ABKModel d := { M with nu := ν.1, nu_pos := ν.2 }
  have hv (y : cellIndex d n (-2)) := measurable_nonneg_energyTensor Mν (n := n) (m := 0) (by omega)
    ⟨y.1, by simp⟩ ξ.1
  have hS₀ : S₀ = w * ∑ y, _ := moment_eq_sum (fun y ω ↦ cellTensor μ n y ω)
    (fun y ↦ measurable_cellTensor hμ.2.1 n y ξ.1) (hpsd.mono fun ω hω y ↦ cellTensor_quad_nonneg hω n y ξ.1) q
  have hS : S = w * ∑ y, _ := moment_eq_sum (fun y ω ↦ energyTensor Mν 0 (cube (latticePt n y) n) ω)
    (fun y ↦ (hv y).1) (.of_forall fun ω y ↦ (hv y).2 ω) q
  have hc (y : cellIndex d n (-2)) :
      ∫⁻ ω, ENNReal.ofReal (cellDensity (some ξ) (cellTensor μ n y ω) ^ q) ∂M.P.toMeasure =
        ∫⁻ ω, (energyCellMass (some ξ) (μ ω) (cube (latticePt n y.1) n) / volume (cube (latticePt n y.1) n)) ^ q
          ∂M.P.toMeasure := cell_moment_eq hpsd ξ n y.1 hq
  simp only [hc] at hS₀
  have hlin (a b : cellIndex d n (-2) → ℝ≥0∞) : w * ∑ y, 2 ^ q * (a y + b y) = 2 ^ q * (w * ∑ y, a y + w * ∑ y, b y) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    ring
  rw [hS₀, hS, ← hlin, ← hlin]
  exact ⟨mul_le_mul' le_rfl (Finset.sum_le_sum fun y _ ↦ (H y ν).1),
    mul_le_mul' le_rfl (Finset.sum_le_sum fun y _ ↦ (H y ν).2)⟩

/-- **The moments of the energy of the cells at zero viscosity** (the first bound of Proposition 10.8 at `ν = 0`, in
cell-average form), for every direction and for the trace. -/
theorem exists_inviscid_moment (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ s : Option {ξ : Vec d // vecNorm ξ = 1}, ∀ N : ℕ, 2 ≤ N → ∀ q : ℝ, 3 / 4 ≤ q → q ≤ 5 / 4 →
      let H : ℝ := ((N : ℝ) - 2) * γ * Real.log 3
      (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (-(N : ℤ)) (-2)) fun y ↦
          cellDensity s (cellTensor μ (-(N : ℤ)) y ω) ^ q) ∂M.P.toMeasure) ∈
        Set.Icc (ENNReal.ofReal (Real.exp (2 / ((d : ℝ) + 2) * (q * (q - 1)) * H - C * (1 + H / blockLength κ γ))))
          (ENNReal.ofReal (Real.exp (2 / ((d : ℝ) + 2) * (q * (q - 1)) * H + C * (1 + H / blockLength κ γ)))) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C, γ₁, hC, hγ₁, H1⟩ := exists_viscous_moment d hd cstar hcstar κ hκ
  obtain ⟨γ₂, hγ₂, H2⟩ := exists_compare d hd cstar hcstar
  obtain ⟨_, γ₃, -, hγ₃, H3⟩ := isEnergyMeasure_properties d hd cstar hcstar
  obtain ⟨γ₄, hγ₄, -, H4⟩ := exists_threshold hκ.1 1 1 one_pos
  have hl : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  refine ⟨C + Real.log 4 + 2 * Real.log d, min γ₁ (min γ₂ (min γ₃ γ₄)), by positivity, by positivity,
    fun γ hγ hle M hM hrot μ hμ s N hN q hq hqP ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨hh, -, -⟩ := H4 γ hγ hle.2.2.2
  intro H
  set h : ℝ := (blockLength κ γ : ℝ)
  have hN2 : (0 : ℝ) ≤ (N : ℝ) - 2 := sub_nonneg.2 (by exact_mod_cast hN)
  have hH0 : 0 ≤ H := by positivity
  have hHh : 0 ≤ H / h := by positivity
  have hq0 : 0 < q := by linarith
  have hpsd := (H3 γ hγ hle.2.2.1 M hM hrot μ hμ).1
  have h2q : (2 : ℝ≥0∞) ^ q ≤ ENNReal.ofReal 4 := by
    calc (2 : ℝ≥0∞) ^ q ≤ 2 ^ (2 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = _ := by rw [ENNReal.rpow_two]; norm_num
  have hK : (2 : ℝ≥0∞) ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofNat_ne_top
  have hlim := OrderOne.Inviscid.tendsto_height_nu γ cstar (m := 0) (l := -(N : ℤ)) (by omega)
  have hH : γ * (((0 : ℤ) : ℝ) - ((-(N : ℤ) : ℤ) : ℝ) - 2) * Real.log 3 = H := by push_cast; ring
  rw [hH] at hlim
  set G : ℝ → ℝ := fun x ↦ 2 / ((d : ℝ) + 2) * (q * (q - 1)) * x
  have hbd (B : ℝ) : Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ENNReal.ofReal (Real.exp
      (G (height ν.1 γ cstar 0 (-(N : ℤ))) + B * (1 + height ν.1 γ cstar 0 (-(N : ℤ)) / h))))
      (comap Subtype.val (𝓝[>] 0)) (𝓝 (ENNReal.ofReal (Real.exp (G H + B * (1 + H / h))))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp
      ((hlim.const_mul _).add (((hlim.div_const h).const_add 1).const_mul B)))
  have := ivlim_neBot
  have key (ξ : {ξ : Vec d // vecNorm ξ = 1}) : (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (-(N : ℤ)) (-2)) fun y ↦
      cellDensity (some ξ) (cellTensor μ (-(N : ℤ)) y ω) ^ q) ∂M.P.toMeasure) ∈
      Set.Icc (ENNReal.ofReal (Real.exp (G H + -C * (1 + H / h) - Real.log 4)))
        (ENNReal.ofReal (Real.exp (G H + C * (1 + H / h) + Real.log 4))) := by
    obtain ⟨e, he, H2⟩ := H2 γ hγ hle.2.1 M hM hrot μ hμ ξ (-(N : ℤ)) (by omega) q hq0
    set S₀ := ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (-(N : ℤ)) (-2)) fun y ↦
      cellDensity (some ξ) (cellTensor μ (-(N : ℤ)) y ω) ^ q) ∂M.P.toMeasure
    have hev : ∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] 0), _ :=
      (exjmain_eventually_molecular γ cstar (-(N : ℤ) + 2) one_pos).mono fun ν hν ↦
        H1 γ hγ hle.1 { M with nu := ν.1, nu_pos := ν.2 } hM hrot (some ξ) (-(N : ℤ)) 0 (by omega) hν q hq hqP
    simp only at hev
    have hup : S₀ ≤ 2 ^ q * ENNReal.ofReal (Real.exp (G H + C * (1 + H / h))) := by
      have hT := ENNReal.Tendsto.const_mul (a := 2 ^ q) ((hbd C).add he) (Or.inr hK)
      rw [add_zero] at hT
      exact ge_of_tendsto hT (hev.mono fun ν hν ↦ (H2 ν).1.trans (mul_le_mul' le_rfl (add_le_add hν.2 le_rfl)))
    have hlow : ENNReal.ofReal (Real.exp (G H + -C * (1 + H / h))) ≤ 2 ^ q * S₀ := by
      have hT := ENNReal.Tendsto.const_mul (a := 2 ^ q) (he.const_add S₀) (Or.inr hK)
      rw [add_zero] at hT
      refine le_of_tendsto_of_tendsto (hbd (-C)) hT (hev.mono fun ν hν ↦ le_trans (le_of_eq ?_) (hν.1.trans (H2 ν).2))
      refine congrArg ENNReal.ofReal (congrArg Real.exp ?_)
      change G _ + -C * _ = G _ - C * _
      ring
    constructor
    · rw [Real.exp_sub, Real.exp_log (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]
      exact ENNReal.div_le_of_le_mul ((hlow.trans (mul_le_mul' h2q le_rfl)).trans_eq (mul_comm _ _))
    · rw [Real.exp_add _ (Real.log 4), Real.exp_log (by norm_num), mul_comm, ENNReal.ofReal_mul (by norm_num)]
      exact hup.trans (mul_le_mul' h2q le_rfl)
  have hl4 : 0 ≤ Real.log 4 * (H / h) := by positivity
  have hld : 0 ≤ Real.log d * (H / h) := by positivity
  refine Set.Icc_subset_Icc ?_ ?_ (lintegral_cellAvg_cellDensity_mem (P := M.P.toMeasure) (by omega)
    (finite_cellIndex d (-(N : ℤ)) (-2)) (A := fun y ω ↦ cellTensor μ (-(N : ℤ)) y ω)
    (fun y ξ ↦ measurable_cellTensor hμ.2.1 _ y ξ)
    (hpsd.mono fun ω hω y ξ ↦ cellTensor_quad_nonneg hω _ y ξ) hq0.le (by linarith) key s)
  all_goals
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    simp only [G]
    linarith

end ScalarMultifractal.Typical.Height
