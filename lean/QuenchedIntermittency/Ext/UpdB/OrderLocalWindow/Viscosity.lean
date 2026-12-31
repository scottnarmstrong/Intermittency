module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.sigmaLE
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import QuenchedIntermittency.Ext.UpdB.OrderLocalWindow.WindowDepth
public import QuenchedIntermittency.Lower.Cells.Good
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Frozen.Defs.molecularRatio
import AnomalousScaling.Root.Defs.Expansion
import IntermittentField.Exponents.Conventions.Limit
import IntermittentField.Exponents.Existence.Seq
import IntermittentField.Inviscid.Limit.Scale
import QuenchedIntermittency.Ext.UpdB.OrderLimits.Viscous
import QuenchedIntermittency.Ext.UpdB.OrderLocalWindow.NetWindow
import QuenchedIntermittency.Ext.UpdB.OrderLocalWindow.SlopeTests
import QuenchedIntermittency.Ext.UpdB.OrderLocalWindow.UnitTest

/-! # The lower window bound at small viscosity, from tests on the unit cube

`sections/12-order.tex:494-513` (Step 8.4). The abstract form which serves both cases of Step 8: a family of
nonnegative tests on the unit cube, at most the spatial averages, which converges as `ν ↓ 0` to variables
whose first moment is at least `(3/4) d ^ (-p/2) 𝒮⁰` and whose second moment is at most `C₅ ^ p (𝒮⁰) ^ 2`. The
scale inequality and the floor at the order two are those of Step 8.1. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency.OrderLocalWindow

/-- A property of all small viscosities holds below a positive viscosity. -/
private theorem exists_viscosity_of_eventually {Q : {v : ℝ // 0 < v} → Prop}
    (h : ∀ᶠ ν in comap Subtype.val (𝓝[>] (0 : ℝ)), Q ν) :
    ∃ ν₂ : ℝ, 0 < ν₂ ∧ ∀ (ν : ℝ) (hν : 0 < ν), ν ≤ ν₂ → Q ⟨ν, hν⟩ := by
  obtain ⟨ν₂, hν₂, H⟩ := (nhdsGT_basis_Ioc (0 : ℝ)).eventually_iff.1 (eventually_comap.1 h)
  exact ⟨ν₂, hν₂, fun ν hν hle ↦ H ⟨hν, hle⟩ ⟨ν, hν⟩ rfl⟩

/-- The molecular ratio at a fixed scale tends to zero with the viscosity. -/
private theorem eventually_molecularRatio_le (γ cstar : ℝ) (m : ℤ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] 0), molecularRatio ν.1 γ cstar m ≤ r := by
  have hv : Tendsto (Subtype.val : {v : ℝ // 0 < v} → ℝ) (comap Subtype.val (𝓝[>] 0)) (𝓝 0) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  have h : Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ν.1 ^ 2 * γ / (cstar * (3 : ℝ) ^ (2 * γ * m)))
      (comap Subtype.val (𝓝[>] 0)) (𝓝 (0 ^ 2 * γ / (cstar * (3 : ℝ) ^ (2 * γ * m)))) :=
    ((hv.pow 2).mul_const γ).div_const _
  rw [zero_pow two_ne_zero, zero_mul, zero_div] at h
  exact (h.eventually_lt_const hr).mono fun ν hν ↦ hν.le

/-- A strict change of the constant is kept near the limits. -/
private theorem eventually_le_mul {ι : Type*} {F : Filter ι} {f g : ι → ℝ≥0∞} {x y : ℝ≥0∞} {A B : ℝ}
    (hf : Tendsto f F (𝓝 x)) (hg : Tendsto g F (𝓝 y)) (hy₀ : y ≠ 0) (hy : y ≠ ⊤) (hA : 0 ≤ A) (hAB : A < B)
    (h : x ≤ ENNReal.ofReal A * y) : ∀ᶠ i in F, f i ≤ ENNReal.ofReal B * g i := by
  have h' : x < ENNReal.ofReal B * y := h.trans_lt
    ((ENNReal.mul_lt_mul_iff_left hy₀ hy).2 ((ENNReal.ofReal_lt_ofReal_iff (hA.trans_lt hAB)).2 hAB))
  exact (hf.eventually_lt (ENNReal.Tendsto.const_mul hg (Or.inr ENNReal.ofReal_ne_top)) h').mono fun i hi ↦ hi.le

/-- The lower counterpart. -/
private theorem eventually_mul_le {ι : Type*} {F : Filter ι} {f g : ι → ℝ≥0∞} {x y : ℝ≥0∞} {A B : ℝ}
    (hf : Tendsto f F (𝓝 x)) (hg : Tendsto g F (𝓝 y)) (hy₀ : y ≠ 0) (hy : y ≠ ⊤) (hA : 0 ≤ A) (hAB : A < B)
    (h : ENNReal.ofReal B * y ≤ x) : ∀ᶠ i in F, ENNReal.ofReal A * g i ≤ f i := by
  have h' : ENNReal.ofReal A * y < x := lt_of_lt_of_le
    ((ENNReal.mul_lt_mul_iff_left hy₀ hy).2 ((ENNReal.ofReal_lt_ofReal_iff (hA.trans_lt hAB)).2 hAB)) h
  exact ((ENNReal.Tendsto.const_mul hg (Or.inr ENNReal.ofReal_ne_top)).eventually_lt hf h').mono fun i hi ↦ hi.le

/-- **The moments of a test at the rescaled viscosity**, in units of the structure function of the local
window. -/
private theorem eventually_test_moments {d : ℕ} (hd : 1 ≤ d) {P : Measure (ℤ → ShellField d)}
    [IsProbabilityMeasure P] {γ C₅ p : ℝ} (hC₅ : 1 ≤ C₅) (k : ℤ) {Y : {v : ℝ // 0 < v} → (ℤ → ShellField d) → ℝ}
    {Y₀ : (ℤ → ShellField d) → ℝ} {B : ℝ} (hY : ∀ ν, AEMeasurable (Y ν) P) (hB : ∀ ν ω, Y ν ω ≤ B)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun ν ↦ Y ν ω) (comap Subtype.val (𝓝[>] 0)) (𝓝 (Y₀ ω)))
    {T : {v : ℝ // 0 < v} → ℝ≥0∞} {S : ℝ≥0∞} (hT : Tendsto T (comap Subtype.val (𝓝[>] 0)) (𝓝 S))
    (hS₀ : S ≠ 0) (hS : S ≠ ⊤)
    (h₁ : ENNReal.ofReal (3 / 4 * (d : ℝ) ^ (-p / 2)) * S ≤ ∫⁻ ω, ENNReal.ofReal (Y₀ ω) ∂P)
    (h₂ : ∫⁻ ω, ENNReal.ofReal (Y₀ ω) ^ 2 ∂P ≤ ENNReal.ofReal (C₅ ^ p) * S ^ 2) :
    ∀ᶠ ν in comap Subtype.val (𝓝[>] 0),
      ENNReal.ofReal ((d : ℝ) ^ (-p / 2) / 2) * T ν ≤
          ∫⁻ ω, ENNReal.ofReal (Y (ivscale_viscosity γ k ν) ω) ∂P ∧
        ∫⁻ ω, ENNReal.ofReal (Y (ivscale_viscosity γ k ν) ω) ^ 2 ∂P ≤ ENNReal.ofReal (2 * C₅ ^ p) * T ν ^ 2 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hD : 0 < (d : ℝ) ^ (-p / 2) := Real.rpow_pos_of_pos hd0 _
  have hC : 0 < C₅ ^ p := Real.rpow_pos_of_pos (zero_lt_one.trans_le hC₅) _
  obtain ⟨hm₁, hm₂⟩ := tendsto_unit_test_moments hY hB hlim
  exact (eventually_mul_le (hm₁.comp (ivlim_tendsto_viscosity γ k)) hT hS₀ hS (by positivity)
    (by linarith only [hD]) h₁).and (eventually_le_mul (hm₂.comp (ivlim_tendsto_viscosity γ k))
      (((ENNReal.continuous_pow 2).tendsto S).comp hT) (pow_ne_zero 2 hS₀) (ENNReal.pow_ne_top hS) hC.le
        (by linarith only [hC]) h₂)

/-- The local variables of a test, with the moments in the form of the abstract window bound. -/
private theorem exists_family_of_moments {d : ℕ} [NeZero d] (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    (hγ : 0 < γ) (hc : 0 < cstar) (hR : IsRotationInvariant M) {n lp N : ℤ} (hN : 2 ≤ N) (hn : n = lp + 2 - N)
    {p C₅ B : ℝ} (hp : 0 ≤ p) (hC₅ : 0 ≤ C₅) (ζ : Vec d) {T : ℝ≥0∞} (hT : T ≠ ⊤) {Y : (ℤ → ShellField d) → ℝ}
    (hY : Measurable[sigmaLE M 0 (closure (cube 0 0))] Y) (hY0 : ∀ ω, 0 ≤ Y ω) (hB : ∀ ω, Y ω ≤ B)
    (hYle : ∀ ω, Y ω ≤ cellAvg (cellIndex d (-N) (-2)) fun y ↦ vecNorm (matVecMul
      (cubeMatrix (ivscale_viscosity γ (lp + 2) ⟨M.nu, M.nu_pos⟩).2 0 0 (cube (latticePt (-N) y) (-N)) ω) ζ) ^ p)
    (h₁ : ENNReal.ofReal ((d : ℝ) ^ (-p / 2) / 2) * T ≤ ∫⁻ ω, ENNReal.ofReal (Y ω) ∂M.P.toMeasure)
    (h₂ : ∫⁻ ω, ENNReal.ofReal (Y ω) ^ 2 ∂M.P.toMeasure ≤ ENNReal.ofReal (2 * C₅ ^ p) * T ^ 2) :
    ∃ (Z : (Fin d → ℤ) → (ℤ → ShellField d) → ℝ) (a : ℝ),
      (∀ z, Measurable[sigmaLE M (lp + 2) (cube (latticePt lp z) (lp + 2))] (Z z)) ∧
      (∀ z ω, 0 ≤ Z z ω) ∧
      (∀ z ω, Z z ω ≤ lowCellMoment M.nu_pos (lp + 2) (latticePt lp z) n p (cube (latticePt lp z) lp) ω ζ) ∧
      (∀ z, ∫⁻ ω, ENNReal.ofReal (Z z ω) ∂M.P.toMeasure = ENNReal.ofReal a) ∧
      (d : ℝ) ^ (-p / 2) / 2 * T.toReal ≤ a ∧
      ∀ z, ∫⁻ ω, ENNReal.ofReal (Z z ω) ^ 2 ∂M.P.toMeasure ≤ ENNReal.ofReal (2 * C₅ ^ p * T.toReal ^ 2) := by
  obtain ⟨Z, hZm, hZ0, hZle, hZ₁, hZ₂⟩ := exists_local_variables_of_unit_test M hM hγ hc hR hN hn hp ζ hY hY0 hYle
  have hfin : ∫⁻ ω, ENNReal.ofReal (Y ω) ∂M.P.toMeasure ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := B))
      ((lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hB ω)).trans_eq ?_)
    rw [lintegral_const, measure_univ, mul_one]
  refine ⟨Z, (∫⁻ ω, ENNReal.ofReal (Y ω) ∂M.P.toMeasure).toReal, hZm, hZ0, hZle,
    fun z ↦ (hZ₁ z).trans (ENNReal.ofReal_toReal hfin).symm, ?_, fun z ↦ (hZ₂ z).trans_le (h₂.trans_eq ?_)⟩
  · have h := ENNReal.toReal_mono hfin h₁
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
  · rw [ENNReal.ofReal_mul (show 0 ≤ 2 * C₅ ^ p by positivity), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hT]

/-- The bounds for the depth `K = max (2 h) ⌈C₆ p⌉`. -/
private theorem depth_bounds {γ Λ C₆ p h : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hC₆ : 0 ≤ C₆) (hp : 0 ≤ p) (hh : 0 ≤ h)
    (hpΛ : p ≤ Λ * γ ^ (-(1 / 2 : ℝ))) (hhγ : γ ^ (1 / 2 : ℝ) * h ≤ 1) {H : ℤ} (hH : (H : ℝ) = h) :
    2 * h ≤ (max (2 * H) ⌈C₆ * p⌉ : ℤ) ∧ C₆ * p ≤ (max (2 * H) ⌈C₆ * p⌉ : ℤ) ∧
      Real.sqrt γ * (max (2 * H) ⌈C₆ * p⌉ : ℤ) ≤ 3 + C₆ * Λ := by
  have e₁ : ((2 * H : ℤ) : ℝ) ≤ (max (2 * H) ⌈C₆ * p⌉ : ℤ) := by exact_mod_cast le_max_left _ _
  have e₂ : ((⌈C₆ * p⌉ : ℤ) : ℝ) ≤ (max (2 * H) ⌈C₆ * p⌉ : ℤ) := by exact_mod_cast le_max_right _ _
  refine ⟨by push_cast [hH] at e₁ ⊢; exact e₁, (Int.le_ceil _).trans e₂, ?_⟩
  have hs : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg γ
  have hs1 : Real.sqrt γ ≤ 1 := Real.sqrt_le_one.2 hγ1
  have hsp : Real.sqrt γ * p ≤ Λ := by
    refine (mul_le_mul_of_nonneg_left hpΛ hs).trans_eq ?_
    rw [Real.sqrt_eq_rpow, mul_left_comm, ← Real.rpow_add hγ]
    norm_num
  rw [← Real.sqrt_eq_rpow] at hhγ
  have hc := (Int.ceil_lt_add_one (C₆ * p)).le
  have hle : ((max (2 * H) ⌈C₆ * p⌉ : ℤ) : ℝ) ≤ 2 * h + (C₆ * p + 1) := by
    have hp' : 0 ≤ C₆ * p := by positivity
    rw [Int.cast_max]
    refine max_le ?_ (by linarith only [hc, hh])
    push_cast
    rw [hH]
    linarith only [hp']
  have h₁ := mul_le_mul_of_nonneg_left hle hs
  have h₂ := mul_le_mul_of_nonneg_left hsp hC₆
  linarith only [h₁, h₂, hhγ, hs1]

/-- **The lower window bound without the molecular condition**, abstract form. For the tests `Y` on the unit
cube, with limit `Y₀` at zero viscosity, the window constant `cw` depends only on the data, `Λ` and `C₅`. With
`k_in = max (2 h) ⌈C₆ p⌉ + 2`, for every `N` there is `ν₂ > 0` such that for `ν ≤ ν₂` and every window of scale
`l + 2`, `-N + k_in ≤ l + 2 ≤ 0`, the far-cell moment of every distinguished cell `J` (of scale `l - 5`) is at
least `cw ^ p` times the structure function for all unit slopes, with probability at least `1 - 1/500`. -/
theorem exists_window_le_of_unit_tests (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {κ : ℝ} (hκ : 2 / 3 < κ ∧ κ < 1) {Λ C₅ : ℝ} (hΛ : 0 < Λ) (hC₅ : 1 ≤ C₅) :
    ∃ cw ∈ Set.Ioc (0 : ℝ) 1, ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d,
      IsShellModel M γ cstar → IsRotationInvariant M → ∀ p ∈ Set.Icc (2 : ℝ) (Λ * γ ^ (-(1 / 2 : ℝ))),
      ∀ e' : Vec d, vecNorm e' = 1 →
      ∀ (Y : {v : ℝ // 0 < v} → ℤ → Vec d → (ℤ → ShellField d) → ℝ) (Y₀ : ℤ → Vec d → (ℤ → ShellField d) → ℝ),
      (∀ ν (N : ℤ), 2 ≤ N → ∀ ζ : Vec d, vecNorm ζ = 1 →
        Measurable[sigmaLE M 0 (closure (cube 0 0))] (Y ν N ζ)) →
      (∀ ν N ζ ω, 0 ≤ Y ν N ζ ω) →
      (∀ ν (N : ℤ), 2 ≤ N → ∀ ζ ω, Y ν N ζ ω ≤ cellAvg (cellIndex d (-N) (-2)) fun y ↦
        vecNorm (matVecMul (cubeMatrix ν.2 0 0 (cube (latticePt (-N) y) (-N)) ω) ζ) ^ p) →
      (∀ N : ℤ, 2 ≤ N → ∀ ζ : Vec d, vecNorm ζ = 1 → ∀ᵐ ω ∂M.P.toMeasure,
        Tendsto (fun ν ↦ Y ν N ζ ω) (comap Subtype.val (𝓝[>] 0)) (𝓝 (Y₀ N ζ ω))) →
      (∀ (N : ℤ) (hN : 2 ≤ N) (ζ : Vec d), vecNorm ζ = 1 →
        ENNReal.ofReal (3 / 4 * (d : ℝ) ^ (-p / 2)) * inviscidStructureFn M e' p N hN ≤
          ∫⁻ ω, ENNReal.ofReal (Y₀ N ζ ω) ∂M.P.toMeasure ∧
        ∫⁻ ω, ENNReal.ofReal (Y₀ N ζ ω) ^ 2 ∂M.P.toMeasure ≤
          ENNReal.ofReal (C₅ ^ p) * inviscidStructureFn M e' p N hN ^ 2) →
      let kin : ℤ := max (2 * blockLength κ γ) ⌈windowDepthConst d C₅ * p⌉ + 2
      ∀ N : ℕ, ∃ ν₂ : ℝ, 0 < ν₂ ∧ ∀ (ν : ℝ) (hν : 0 < ν), ν ≤ ν₂ → ∀ (l : ℤ) (hnl : -(N : ℤ) ≤ l),
        -(N : ℤ) + kin ≤ l + 2 → l + 2 ≤ 0 → ∀ uJ : Fin d → ℤ,
          M.P.toMeasure {ω | ¬ LowBottomOne { M with nu := ν, nu_pos := hν } ω e' p (-(N : ℤ)) cw l
            hnl 0 uJ} ≤ ENNReal.ofReal (1 / 500) := by
  have hC₆ := ten_le_windowDepthConst d C₅
  obtain ⟨C₆, hC₆def⟩ : ∃ C₆, C₆ = windowDepthConst d C₅ := ⟨_, rfl⟩
  rw [← hC₆def] at hC₆ ⊢
  have hC₆0 : 0 ≤ C₆ := by linarith only [hC₆]
  have hKB : 0 ≤ 3 + C₆ * Λ := by positivity
  obtain ⟨C₁, γ₁, hC₁, hγ₁, Hjump⟩ := exists_inviscid_jump_le d hd hcstar hΛ hKB
  have hC₁0 : 0 < C₁ := zero_lt_one.trans_le hC₁
  obtain ⟨cw, hcw, 𝒩, hunit, Hwin⟩ := exists_window_le_of_local_variables d hd hcstar hκ
    (show 1 ≤ 2 * C₁ by linarith only [hC₁])
  obtain ⟨Cf, γ₂, hCf, hγ₂, Hfloor⟩ := exists_structureFn_two_floor d hd hcstar
  obtain ⟨X, G, γ₃, hX, hγ₃, Hwin⟩ := Hwin C₅ Cf (3 + C₆ * Λ) Λ hC₅ hCf hKB
  obtain ⟨γ₄, hγ₄, Hpos⟩ := order_inviscid_inputs d hd cstar hcstar hΛ
  obtain ⟨γ₅, hγ₅, Hvisc⟩ := order_viscous_structure d hd cstar hcstar hΛ
  obtain ⟨γ₆, hγ₆, Hlim⟩ := exconv_limit d hd cstar hcstar
  obtain ⟨γ₇, hγ₇, hγ₇', Hlen⟩ := Range.exists_block_length_threshold hκ.1 (max 1 (max (Real.logb 3 X) G))
    (a := 1 / 2) (by norm_num) 1 one_pos
  refine ⟨cw, hcw, min (min (min γ₁ γ₂) (min γ₃ γ₄)) (min γ₅ (min γ₆ γ₇)), by positivity, ?_⟩
  intro γ hγ hle M hM hR p hp e' he Y Y₀ hYm hY0 hYle hYlim hYmom kin N
  simp only [le_min_iff] at hle
  obtain ⟨⟨⟨h₁, h₂⟩, h₃, h₄⟩, h₅, h₆, h₇⟩ := hle
  have hp0 : 0 ≤ p := zero_le_two.trans hp.1
  obtain ⟨H, hHdef⟩ : ∃ H, H = blockLength κ γ := ⟨_, rfl⟩
  have hH0 : 0 ≤ H := hHdef ▸ Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _))
  have hHcast : (H.toNat : ℤ) = H := Int.toNat_of_nonneg hH0
  obtain ⟨hlen, hlenγ⟩ := Hlen γ hγ h₇ H.toNat (hHcast.trans hHdef)
  have hHreal : (H.toNat : ℝ) = H := by exact_mod_cast hHcast
  rw [hHreal] at hlen hlenγ
  rw [Real.rpow_one] at hlenγ
  have hH1 : (1 : ℝ) ≤ H := (le_max_left _ _).trans hlen
  have hHX : Real.logb 3 X ≤ H := (le_max_left _ _).trans ((le_max_right _ _).trans hlen)
  have hHG : (G : ℤ) ≤ H := by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hlen)
  obtain ⟨hK₁, hK₂, hK₃⟩ := depth_bounds hγ (h₇.trans (hγ₇'.trans (by norm_num))) hC₆0 hp0
    (zero_le_one.trans hH1) hp.2 hlenγ (H := H) rfl
  obtain ⟨K, hKdef⟩ : ∃ K : ℤ, K = max (2 * H) ⌈C₆ * p⌉ := ⟨_, rfl⟩
  rw [← hKdef] at hK₁ hK₂ hK₃
  have hkin : kin = K + 2 := by rw [hKdef, hHdef]
  have hKH : 2 * H ≤ K := hKdef ▸ le_max_left _ _
  have hcount := windowDepth_count (by omega : 1 ≤ d) hC₅ hX (zero_le_one.trans hH1) hp0 hHX hK₁ (hC₆def ▸ hK₂)
  have key : ∀ l ∈ Set.Icc (-(N : ℤ) + K) (-2), ∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] 0),
      ∀ (hnl : -(N : ℤ) ≤ l) (uJ : Fin d → ℤ), M.P.toMeasure {ω | ¬ LowBottomOne
        { M with nu := ν.1, nu_pos := ν.2 } ω e' p (-(N : ℤ)) cw l hnl 0 uJ} ≤ ENNReal.ofReal (1 / 500) := by
    intro l hl
    obtain ⟨lp, hlp⟩ : ∃ lp : ℤ, lp = l - K := ⟨_, rfl⟩
    obtain ⟨hl₁, hl₂⟩ := Set.mem_Icc.1 hl
    have hN' : 2 ≤ lp + 2 + N := by omega
    have hT := Hlim γ hγ h₆ M hM hR e' he p hp.1 (lp + 2) (-(N : ℤ)) (by omega)
    have hS := Hlim γ hγ h₆ M hM hR e' he p hp.1 (l + 2) (-(N : ℤ)) (by omega)
    rw [exexist_inv_congr M e' p (show lp + 2 - -(N : ℤ) = lp + 2 + N by ring) _ hN'] at hT
    rw [exexist_inv_congr M e' p (show l + 2 - -(N : ℤ) = l + 2 + N by ring) _ (by omega)] at hS
    have hj := Hjump γ hγ h₁ M hM hR e' he p hp (l + 2 + N) (by omega) K (by omega) (by omega) hK₃
    rw [exexist_inv_congr M e' p (show l + 2 + N - K = lp + 2 + N by omega) _ hN'] at hj
    obtain ⟨_, _, -, -, Hpos⟩ := Hpos γ hγ h₄ p hp
    obtain ⟨hT0, hTt, -⟩ := Hpos M hM hR e' he (lp + 2 + N) _ hN' le_rfl
    obtain ⟨B, -, hB⟩ := exists_unit_average_le d hp0 hN'
    have hjump := eventually_le_mul hS hT hT0.ne' hTt.ne (Real.rpow_nonneg hC₁0.le p)
      (Real.rpow_lt_rpow hC₁0.le (show C₁ < 2 * C₁ by linarith only [hC₁0]) (by linarith only [hp.1])) hj
    have hmom := (Finset.eventually_all 𝒩).2 fun ζ hζ ↦ eventually_test_moments (γ := γ) (by omega : 1 ≤ d) hC₅
      (lp + 2) (Y := fun ν ↦ Y ν (lp + 2 + N) ζ)
      (fun ν ↦ aemeasurable_of_sigmaLE M (hYm ν _ hN' ζ (hunit ζ hζ)))
      (fun ν ω ↦ (hYle ν _ hN' ζ ω).trans (hB ν ζ (hunit ζ hζ) ω)) (hYlim _ hN' ζ (hunit ζ hζ)) hT hT0.ne' hTt.ne
      (hYmom _ hN' ζ (hunit ζ hζ)).1 (hYmom _ hN' ζ (hunit ζ hζ)).2
    obtain ⟨b, E, -, -, Hv⟩ := Hvisc γ hγ h₅ p hp
    filter_upwards [Hv M hM hR e' he (-(N : ℤ)) (lp + 2), hjump, hmom,
      eventually_molecularRatio_le γ cstar (lp - slopeDepth γ) (show 0 < 1 / (blockLength κ γ : ℝ) by
        rw [← hHdef]; positivity)] with ν hv hjν hmν hmol hnl uJ
    obtain ⟨hTν, hvmax, -⟩ := hv
    exact Hwin γ hγ h₃ { M with nu := ν.1, nu_pos := ν.2 } hM hR p hp.1 hp.2 (-(N : ℤ)) lp l (by omega)
      (by omega) (by rwa [show l - lp = K by omega]) (by rwa [show l - lp = K by omega]) hmol e' he
      (hTν _ (by omega) le_rfl).1 (hTν _ (by omega) le_rfl).2 hjν
      (fun k hk hk' ↦ hvmax k (lp + 2) hk hk' le_rfl)
      (fun ζ hζ k hk ↦ Hfloor γ hγ h₂ { M with nu := ν.1, nu_pos := ν.2 } hM hR ζ (hunit ζ hζ) (l + 2) k hk)
      (fun ζ hζ ↦ exists_family_of_moments { M with nu := ν.1, nu_pos := ν.2 } hM hγ hcstar.1 hR hN' (by omega)
        hp0 (zero_le_one.trans hC₅) ζ (hTν _ (by omega) le_rfl).2 (hYm _ _ hN' ζ (hunit ζ hζ)) (hY0 _ _ ζ)
        (fun ω ↦ (hYle _ _ hN' ζ ω).trans (hB _ ζ (hunit ζ hζ) ω)) (hYle _ _ hN' ζ) (hmν ζ hζ).1 (hmν ζ hζ).2) uJ
  obtain ⟨ν₂, hν₂, Hν⟩ := exists_viscosity_of_eventually ((eventually_all_finite (Set.finite_Icc _ _)).2 key)
  exact ⟨ν₂, hν₂, fun ν hν hνle l hnl hl hl0 uJ ↦
    Hν ν hν hνle l ⟨by rw [hkin] at hl; omega, by omega⟩ hnl uJ⟩

end QuenchedIntermittency.OrderLocalWindow
