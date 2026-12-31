module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.height
public import ScalarMultifractal.Typical.Height.Inviscid
public import ScalarMultifractal.Typical.Height.SampledLaw
public import ScalarMultifractal.Typical.Height.Trace
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Proof.Recurrence.Observations
import IntermittentField.Frozen.isEnergyMeasure_properties
import IntermittentField.Genealogy.Split.Main.Scales
import ScalarMultifractal.Typical.Height.Gradient
import ScalarMultifractal.Typical.Height.LogMoment
import ScalarMultifractal.Typical.Height.Mean

/-! # The weighted logarithm and the joint limit (Proposition 10.8, Steps 7 and 8)

Source: `sections/10b-heights.tex:79-87`. The bound of `E [Y |log Y - c_d H|]`, in cell-average form, and the convergence in
probability of the sampled log density and of the relative entropy of the energy-sampled cell. -/

public section

open MeasureTheory Filter Topology InformationTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.Typical.Height

variable {d : ℕ}

private theorem two_div_le_one (d : ℕ) : 2 / ((d : ℝ) + 2) ≤ 1 := by
  rw [div_le_one (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) d]

/-- **The weighted logarithm at positive viscosity** (the second bound of Proposition 10.8, in cell-average form). -/
theorem exists_viscous_log (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ s : Option {ξ : Vec d // vecNorm ξ = 1}, ∀ n m : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ 1 →
      let H := height M.nu γ cstar m n
      let Y := fun (y : cellIndex d n (m - 2)) (ω : ℤ → ShellField d) ↦
        cellDensity s (energyTensor M m (cube (latticePt n y) n) ω)
      ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
          Y y ω * |Real.log (Y y ω) - 2 / ((d : ℝ) + 2) * H|) ∂M.P.toMeasure ≤
        ENNReal.ofReal (C * (1 + Real.sqrt H + H / Real.sqrt (blockLength κ γ))) *
          ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦ Y y ω) ∂M.P.toMeasure := by
  obtain ⟨C, γ₁, hC, hγ₁, H1⟩ := exists_viscous_moment d hd cstar hcstar κ hκ
  obtain ⟨γ₂, hγ₂, -, H2⟩ := exists_threshold hκ.1 1 1 one_pos
  refine ⟨8 * C + 12, min γ₁ γ₂, by positivity, by positivity, fun γ hγ hle M hM hrot s n m hnm hρ ↦ ?_⟩
  exact lintegral_cellAvg_mul_abs_log_le (finite_cellIndex d n (m - 2))
    (fun y ↦ measurable_cellDensity (fun ξ ↦ (measurable_nonneg_energyTensor M hnm y ξ).1) s)
    (.of_forall fun ω y ↦ cellDensity_nonneg (fun ξ ↦ (measurable_nonneg_energyTensor M hnm y ξ).2 ω) s)
    (two_div_le_one d) hC.le (gnsplit_height_nonneg hγ hcstar.1 (by omega)) (H2 γ hγ (hle.trans (min_le_right _ _))).1
    (H1 γ hγ (hle.trans (min_le_left _ _)) M hM hrot s n m hnm hρ)

/-- The densities of the cells for the energy measure are measurable, and nonnegative almost surely. -/
theorem exists_inviscid_measurable_nonneg (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ s : Option {ξ : Vec d // vecNorm ξ = 1},
        (∀ (n : ℤ) (y : Fin d → ℤ), Measurable fun ω ↦ cellDensity s (cellTensor μ n y ω)) ∧
          ∀ᵐ ω ∂M.P.toMeasure, ∀ (n : ℤ) (y : Fin d → ℤ), 0 ≤ cellDensity s (cellTensor μ n y ω) := by
  obtain ⟨_, γ₀, -, hγ₀, H⟩ := isEnergyMeasure_properties d hd cstar hcstar
  refine ⟨γ₀, hγ₀, fun γ hγ hle M hM hrot μ hμ s ↦ ⟨fun n y ↦ ?_, ?_⟩⟩
  · exact measurable_cellDensity (fun ξ ↦ measurable_cellTensor hμ.2.1 n y ξ) s
  · exact (H γ hγ hle M hM hrot μ hμ).1.mono fun ω hω n y ↦ cellDensity_nonneg (fun ξ ↦ cellTensor_quad_nonneg hω n y ξ) s

/-- **The weighted logarithm at zero viscosity** (the second bound of Proposition 10.8, in cell-average form). -/
theorem exists_inviscid_log (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ s : Option {ξ : Vec d // vecNorm ξ = 1}, ∀ N : ℕ, 2 ≤ N →
      let H : ℝ := ((N : ℝ) - 2) * γ * Real.log 3
      let Y := fun (y : cellIndex d (-(N : ℤ)) (-2)) (ω : ℤ → ShellField d) ↦ cellDensity s (cellTensor μ (-(N : ℤ)) y ω)
      ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (-(N : ℤ)) (-2)) fun y ↦
          Y y ω * |Real.log (Y y ω) - 2 / ((d : ℝ) + 2) * H|) ∂M.P.toMeasure ≤
        ENNReal.ofReal (C * (1 + Real.sqrt H + H / Real.sqrt (blockLength κ γ))) *
          ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (-(N : ℤ)) (-2)) fun y ↦ Y y ω) ∂M.P.toMeasure := by
  obtain ⟨C, γ₁, hC, hγ₁, H1⟩ := exists_inviscid_moment d hd cstar hcstar κ hκ
  obtain ⟨γ₂, hγ₂, -, H2⟩ := exists_threshold hκ.1 1 1 one_pos
  obtain ⟨γ₃, hγ₃, H3⟩ := exists_inviscid_measurable_nonneg d hd cstar hcstar
  refine ⟨8 * C + 12, min γ₁ (min γ₂ γ₃), by positivity, by positivity, fun γ hγ hle M hM hrot μ hμ s N hN ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨hm, h0⟩ := H3 γ hγ hle.2.2 M hM hrot μ hμ s
  have hN2 : (0 : ℝ) ≤ (N : ℝ) - 2 := sub_nonneg.2 (by exact_mod_cast hN)
  exact lintegral_cellAvg_mul_abs_log_le (finite_cellIndex d (-(N : ℤ)) (-2)) (fun y ↦ hm _ y)
    (h0.mono fun ω hω y ↦ hω _ y) (two_div_le_one d) hC.le (by positivity) (H2 γ hγ hle.2.1).1
    (H1 γ hγ hle.1 M hM hrot μ hμ s N hN)

/-- The probability that a quantity controlled by the weighted logarithm is large. -/
private theorem measure_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A Z Q : Ω → ℝ} (hA : Measurable A)
    (hZ : Measurable Z) {H η : ℝ} (hH : 0 < H) (hη : 0 < η) (hHη : 1 / H ≤ η / 2)
    (hQ : ∀ᵐ ω ∂P, |A ω - 1| < 1 / 2 → Q ω ≤ 2 * Z ω / H + 1 / H) :
    P {ω | η ≤ Q ω} ≤ ENNReal.ofReal 2 * ∫⁻ ω, ENNReal.ofReal |A ω - 1| ∂P +
      ENNReal.ofReal (4 / (η * H)) * ∫⁻ ω, ENNReal.ofReal (Z ω) ∂P := by
  have mk {F : Ω → ℝ} (hF : Measurable F) {t : ℝ} (ht : 0 < t) :
      P {ω | t ≤ F ω} ≤ ENNReal.ofReal t⁻¹ * ∫⁻ ω, ENNReal.ofReal (F ω) ∂P := by
    have h1 := meas_ge_le_lintegral_div (μ := P) hF.ennreal_ofReal.aemeasurable (ENNReal.ofReal_pos.2 ht).ne'
      ENNReal.ofReal_ne_top
    rw [ENNReal.ofReal_inv_of_pos ht, mul_comm, ← div_eq_mul_inv]
    exact (measure_mono fun ω (hω : t ≤ F ω) ↦ ENNReal.ofReal_le_ofReal hω).trans h1
  have h2 := mk (continuous_abs.measurable.comp (hA.sub_const 1)) (t := 1 / 2) (by norm_num)
  have h3 := mk hZ (t := η * H / 4) (by positivity)
  rw [show ((1 : ℝ) / 2)⁻¹ = 2 by norm_num] at h2
  rw [inv_div] at h3
  refine le_trans ((measure_mono_ae ?_).trans (measure_union_le _ _)) (add_le_add h2 h3)
  filter_upwards [hQ] with ω hω (hηQ : η ≤ Q ω)
  change 1 / 2 ≤ |A ω - 1| ∨ η * H / 4 ≤ Z ω
  by_contra! hc
  have h4 := hω hc.1
  have h5 : 2 * Z ω / H < η / 2 := by
    rw [div_lt_iff₀ hH]
    linarith [hc.2]
  linarith

/-- The two quantities of the joint limit are controlled by the weighted logarithm. -/
private theorem sampled_le {I : Set (Fin d → ℤ)} [Fintype I] [Nonempty I] {Y : I → ℝ} (h0 : ∀ y, 0 ≤ Y y) {H c : ℝ} (hH : 0 < H)
    (hA : |cellAvg I Y - 1| < 1 / 2) :
    ∑ y, cellWeight Y y * |H⁻¹ * Real.log (Y y) - c| ≤
        2 * (cellAvg I fun y ↦ Y y * |Real.log (Y y) - c * H|) / H + 1 / H ∧
      |(klDiv (cellLaw (cellWeight Y)) (uniformCellLaw I)).toReal / H - c| ≤
        2 * (cellAvg I fun y ↦ Y y * |Real.log (Y y) - c * H|) / H + 1 / H := by
  rw [abs_lt] at hA
  have hY : 0 < cellAvg I Y := by linarith [hA.1]
  have hZ : 0 ≤ cellAvg I fun y ↦ Y y * |Real.log (Y y) - c * H| := by
    simp only [cellAvg, finsum_eq_sum_of_fintype]
    exact div_nonneg (Finset.sum_nonneg fun y _ ↦ mul_nonneg (h0 y) (abs_nonneg _)) (Nat.cast_nonneg _)
  have h1 : ∑ y, cellWeight Y y * |H⁻¹ * Real.log (Y y) - c| ≤
      2 * (cellAvg I fun y ↦ Y y * |Real.log (Y y) - c * H|) / H := by
    rw [sum_cellWeight_mul_abs hY hH, mul_inv, mul_comm 2, mul_div_assoc, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hZ
    rw [div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [inv_le_comm₀ hY two_pos]
    linarith [hA.1]
  have h2 : |Real.log (cellAvg I Y)| ≤ 1 := by
    rw [abs_le]
    constructor
    · have := Real.one_sub_inv_le_log_of_pos hY
      have h3 : (cellAvg I Y)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ hY two_pos]
        linarith [hA.1]
      linarith
    · linarith [Real.log_le_sub_one_of_pos hY, hA.2]
  have h4 : 0 ≤ 1 / H := by positivity
  exact ⟨by linarith, (abs_klDiv_div_sub_le h0 hY hH c).trans (add_le_add h1 (div_le_div_of_nonneg_right h2 hH.le))⟩

/-- The bounds of the probabilities tend to zero. -/
private theorem tendsto_bound {κ : ℝ} (hκ : 2 / 3 < κ) {γs H : ℕ → ℝ} (hγ : ∀ n, 0 < γs n) (h0 : Tendsto γs atTop (𝓝 0))
    (hH : Tendsto H atTop atTop) {C C' η : ℝ} (hC : 0 < C) :
    Tendsto (fun n ↦ C * γs n ^ (1 / 4 : ℝ) * |Real.log (γs n)| ^ (1 / 2 : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ 4 / (η * H n) * (C' * (1 + Real.sqrt (H n) + H n / Real.sqrt (blockLength κ (γs n))))) atTop
        (𝓝 0) := by
  have ev {γ₀ : ℝ} (h : 0 < γ₀) : ∀ᶠ n in atTop, γs n ≤ γ₀ := h0.eventually_le_const h
  constructor
  · refine tendsto_order.2 ⟨fun a ha ↦ .of_forall fun n ↦ ha.trans_le ?_, fun a ha ↦ ?_⟩
    · have := hγ n
      positivity
    · obtain ⟨γ₀, hγ₀, h⟩ := exists_rate_le hC (half_pos ha)
      exact (ev hγ₀).mono fun n hn ↦ (h _ (hγ n) hn).trans_lt (by linarith)
  · have hh : Tendsto (fun n ↦ (blockLength κ (γs n) : ℝ)) atTop atTop := tendsto_atTop.2 fun B ↦ by
      obtain ⟨γ₀, hγ₀, -, h⟩ := exists_threshold hκ B 1 one_pos
      exact (ev hγ₀).mono fun n hn ↦ (h _ (hγ n) hn).1
    have h1 : Tendsto (fun n ↦ (H n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hH
    have h2 : Tendsto (fun n ↦ (Real.sqrt (H n))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hH)
    have h3 : Tendsto (fun n ↦ (Real.sqrt (blockLength κ (γs n)))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hh)
    have h4 := ((h1.add h2).add h3).const_mul (4 / η * C')
    simp only [add_zero, mul_zero] at h4
    refine h4.congr' ((hH.eventually_gt_atTop 0).mono fun n hn ↦ ?_)
    have h5 : (Real.sqrt (H n))⁻¹ = Real.sqrt (H n) / H n := by
      rw [inv_eq_one_div, div_eq_div_iff (Real.sqrt_pos.2 hn).ne' hn.ne', one_mul, Real.mul_self_sqrt hn.le]
    rw [h5]
    field_simp

/-- **The joint limit** (Step 8): along every sequence of laws with the same data, `γ → 0` and `H → ∞`, at `ν = 0`. -/
theorem tendsto_sampled_log_and_entropy (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) (γs : ℕ → ℝ) (Ms : ℕ → ABKModel d) (Ns : ℕ → ℕ)
    (μs : ℕ → (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)) (hN : ∀ n, 2 ≤ Ns n) (hγ : ∀ n, 0 < γs n)
    (hM : ∀ n, IsShellModel (Ms n) (γs n) cstar) (hrot : ∀ n, IsRotationInvariant (Ms n))
    (hμ : ∀ n, IsEnergyMeasure (Ms n) 0 (μs n)) (h0 : Tendsto γs atTop (𝓝 0))
    (hH : Tendsto (fun n ↦ ((Ns n : ℝ) - 2) * γs n * Real.log 3) atTop atTop)
    (s : Option {ξ : Vec d // vecNorm ξ = 1}) :
    let H : ℕ → ℝ := fun n ↦ ((Ns n : ℝ) - 2) * γs n * Real.log 3
    let I := fun n ↦ cellIndex d (-(Ns n : ℤ)) (-2)
    let Y := fun (n : ℕ) (ω : ℤ → ShellField d) (y : I n) ↦ cellDensity s (cellTensor (μs n) (-(Ns n : ℤ)) y ω)
    ∀ η : ℝ, 0 < η →
      Tendsto (fun n ↦ (Ms n).P.toMeasure {ω | η ≤ ∑ᶠ y, cellWeight (Y n ω) y *
        |(H n)⁻¹ * Real.log (Y n ω y) - 2 / ((d : ℝ) + 2)|}) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (Ms n).P.toMeasure {ω | η ≤
        |(klDiv (cellLaw (cellWeight (Y n ω))) (uniformCellLaw (I n))).toReal / H n - 2 / ((d : ℝ) + 2)|}) atTop (𝓝 0) := by
  intro H I Y η hη
  obtain ⟨C₁, γ₁, hC₁, hγ₁, H1⟩ := exists_inviscid_log d hd cstar hcstar κ hκ
  obtain ⟨C₂, γ₂, hC₂, hγ₂, H2⟩ := exists_inviscid_mean d hd cstar hcstar
  obtain ⟨γ₃, hγ₃, H3⟩ := exists_inviscid_measurable_nonneg d hd cstar hcstar
  obtain ⟨γ₄, hγ₄, H4⟩ := exists_rate_le hC₂ one_pos
  obtain ⟨t1, t2⟩ := tendsto_bound hκ.1 hγ h0 hH (C := C₂) (C' := 2 * C₁) (η := η) hC₂
  set ε : ℕ → ℝ := fun n ↦ C₂ * γs n ^ (1 / 4 : ℝ) * |Real.log (γs n)| ^ (1 / 2 : ℝ)
  set b : ℕ → ℝ := fun n ↦ 1 + Real.sqrt (H n) + H n / Real.sqrt (blockLength κ (γs n))
  have hlim : Tendsto (fun n ↦ ENNReal.ofReal 2 * ENNReal.ofReal (ε n) + ENNReal.ofReal (4 / (η * H n) * (2 * C₁ * b n)))
      atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal 2) ((ENNReal.continuous_ofReal.tendsto _).comp t1)
      (Or.inr ENNReal.ofReal_ne_top)
    have h2 := h1.add ((ENNReal.continuous_ofReal.tendsto _).comp t2)
    rw [ENNReal.ofReal_zero, mul_zero, add_zero] at h2
    exact h2
  have key : ∀ᶠ n in atTop, ∀ Q : (ℤ → ShellField d) → ℝ, (∀ ω, (∀ y, 0 ≤ Y n ω y) → |cellAvg (I n) (Y n ω) - 1| < 1 / 2 →
      Q ω ≤ 2 * (cellAvg (I n) fun y ↦ Y n ω y * |Real.log (Y n ω y) - 2 / ((d : ℝ) + 2) * H n|) / H n + 1 / H n) →
      (Ms n).P.toMeasure {ω | η ≤ Q ω} ≤
        ENNReal.ofReal 2 * ENNReal.ofReal (ε n) + ENNReal.ofReal (4 / (η * H n) * (2 * C₁ * b n)) := by
    filter_upwards [hH.eventually_ge_atTop (2 / η), hH.eventually_gt_atTop 0,
      h0.eventually_le_const (show 0 < min γ₁ (min γ₂ (min γ₃ γ₄)) by positivity)] with n hn1 hn2 hn3 Q hQ
    simp only [le_min_iff] at hn3
    obtain ⟨hm, hnn⟩ := H3 _ (hγ n) hn3.2.2.1 (Ms n) (hM n) (hrot n) (μs n) (hμ n) s
    have hfin := finite_cellIndex d (-(Ns n : ℤ)) (-2)
    have hA : Measurable fun ω ↦ cellAvg (I n) (Y n ω) := measurable_cellAvg hfin fun y ↦ hm _ y
    have hZ : Measurable fun ω ↦ cellAvg (I n) fun y ↦ Y n ω y * |Real.log (Y n ω y) - 2 / ((d : ℝ) + 2) * H n| :=
      measurable_cellAvg hfin fun y ↦ (hm _ y).mul (continuous_abs.measurable.comp
        ((Real.measurable_log.comp (hm _ y)).sub_const _))
    have hηH : 1 / H n ≤ η / 2 := by
      rw [div_le_div_iff₀ hn2 two_pos]
      rw [div_le_iff₀ hη] at hn1
      change 2 ≤ H n * η at hn1
      linarith
    refine (measure_ge_le hA hZ hn2 hη hηH (hnn.mono fun ω hω ↦ hQ ω fun y ↦ hω _ y)).trans ?_
    have e1 := H2 _ (hγ n) hn3.2.1 (Ms n) (hM n) (hrot n) (μs n) (hμ n) s (-(Ns n : ℤ)) (by have := hN n; omega)
    have hb0 : 0 ≤ b n := add_nonneg (add_nonneg zero_le_one (Real.sqrt_nonneg _)) (div_nonneg hn2.le (Real.sqrt_nonneg _))
    have e2 : ∫⁻ ω, ENNReal.ofReal (cellAvg (I n) (Y n ω)) ∂(Ms n).P.toMeasure ≤ ENNReal.ofReal 2 := by
      calc _ ≤ ∫⁻ ω, (1 + ENNReal.ofReal |cellAvg (I n) (Y n ω) - 1|) ∂(Ms n).P.toMeasure := by
            refine lintegral_mono fun ω ↦ ?_
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (abs_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (cellAvg (I n) (Y n ω) - 1)])
        _ ≤ 1 + ENNReal.ofReal 1 := by
            rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
            exact add_le_add le_rfl (e1.trans (ENNReal.ofReal_le_ofReal (H4 _ (hγ n) hn3.2.2.2)))
        _ = _ := by rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one zero_le_one]; norm_num
    have e3 := (H1 _ (hγ n) hn3.1 (Ms n) (hM n) (hrot n) (μs n) (hμ n) s (Ns n) (hN n)).trans (mul_le_mul' le_rfl e2)
    refine add_le_add (mul_le_mul' le_rfl e1) ((mul_le_mul' le_rfl e3).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (mul_nonneg hC₁.le hb0), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hI (n : ℕ) : Nonempty (I n) := ⟨⟨0, Proof.recurrence_zero_mem_cellIndex d _ _⟩⟩
  constructor
  all_goals
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [key, hH.eventually_gt_atTop 0] with n hn hn2
    have := (finite_cellIndex d (-(Ns n : ℤ)) (-2)).fintype
    refine hn _ fun ω h1 h2 ↦ ?_
  · rw [finsum_eq_sum_of_fintype]
    exact (sampled_le h1 hn2 h2).1
  · exact (sampled_le h1 hn2 h2).2

end ScalarMultifractal.Typical.Height
