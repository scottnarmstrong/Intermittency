module

public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.dissipationMoment
public import QuenchedIntermittency.Ext.UpdB.Extended.Root
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Exponents.Dimension.Sphere
import IntermittentField.Exponents.Second.Lower
import IntermittentField.Exponents.Second.Pass2.Limit
import IntermittentField.Exponents.Second.Pass2.Lower
import IntermittentField.Exponents.Second.Pass2.UpperBound
import IntermittentField.Frozen.isEnergyMeasure_properties
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Inviscid.Limit.Dict
import QuenchedIntermittency.Common.Rates.LogRateMul
import QuenchedIntermittency.Ext.UpdB.Extended.Exponent
import QuenchedIntermittency.Ext.UpdB.Extended.Oscillation

/-!
# The dissipation exponent on the extended range

`sections/12-order.tex:67-115`. The dissipation moment `𝒟_q(N)` is finite and its samples are integrable; it
is at most `C (N + 3) ^ (24 q) 3 ^ (-γ q N) F(N) ^ (2 q)`. With the lower bound of *The intermittent field*
and the common rate of `𝒮⁰_{2q}(N)` and `F(N) ^ (2 q)` its rate is `ξ_{2q} - γ q`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField IntermittentField.Dimension
open QuenchedIntermittency.Common
open scoped ENNReal

namespace QuenchedIntermittency

variable {d : ℕ}

/-- `𝒟_q(N) < ∞` for all `q ≥ 1` and `N ≥ 2`. -/
theorem order_dissipationMoment_lt_top (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ q : ℝ, 1 ≤ q → ∀ (N : ℤ) (hN : 2 ≤ N), dissipationMoment M μ q N hN < ⊤ := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, hγ₁, HL⟩ := extwo_avgY_lim d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, HI⟩ := extwo_integ_Y d hd cstar hcstar
  refine ⟨min γ₁ γ₂, by positivity, fun γ hγ hle M hM hrot μ hμ q hq N hN ↦ ?_⟩
  obtain ⟨B, hB, HL⟩ := HL γ hγ (hle.trans (min_le_left ..)) q hq
  have := isProbabilityMeasure_sphereProb (d := d) (by omega)
  have := ivlim_neBot
  rw [HI γ hγ (hle.trans (min_le_right ..)) M hM hrot μ hμ N hN q hq]
  have hle (ζ : USphere d) : extwoAvgY M μ N q (WithLp.ofLp ζ.1) ≤
      ENNReal.ofReal ((((3 : ℝ) ^ (-N)) ^ d)⁻¹ ^ q) * B := by
    have h := HL M hM hrot μ hμ _ (extwo_vecNorm_sphere ζ) N hN
    exact le_of_tendsto' h.1 h.2
  refine (lintegral_mono hle).trans_lt ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB) (measure_lt_top _ _)

/-- The samples of the dissipation moment are integrable. -/
theorem order_integrable_dissipation (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ q : ℝ, 1 ≤ q → ∀ (N : ℤ), 2 ≤ N →
        Integrable (fun ω ↦ cellAvg (cellIndex d (-N) (-2)) fun y ↦
          ∫ ξ, vecDot (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d)))
            (matVecMul (((volume (cube (latticePt (-N) (y : Fin d → ℤ)) (-N))).toReal)⁻¹ •
              μ ω (cube (latticePt (-N) (y : Fin d → ℤ)) (-N)))
              (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d)))) ^ q ∂sphereProb d) M.P.toMeasure := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, hγ₁, HF⟩ := order_dissipationMoment_lt_top d hd cstar hcstar
  obtain ⟨_, γ₂, -, hγ₂, HP⟩ := isEnergyMeasure_properties d hd cstar hcstar
  refine ⟨min γ₁ γ₂, by positivity, fun γ hγ hle M hM hrot μ hμ q hq N hN ↦ ?_⟩
  have := isProbabilityMeasure_sphereProb (d := d) (by omega)
  have hq₀ : 0 ≤ q := zero_le_one.trans hq
  have hf : Continuous (Function.uncurry fun (A : Mat d) (v : Vec d) ↦ vecDot v (matVecMul A v) ^ q) := by
    refine Continuous.rpow_const ?_ fun _ ↦ Or.inr hq₀
    unfold vecDot matVecMul
    fun_prop
  have hmeas := gndesc_aemeasurable_cellAvg (μ := M.P.toMeasure) (finite_cellIndex d (-N) (-2))
    fun y ↦ ((extwo_joint_aemeasurable (P := M.P.toMeasure) (extwo_energyMeasure_meas hμ.2.1 _
      (measurableSet_cube (latticePt (-N) (y : Fin d → ℤ)) (-N))).aemeasurable
        hf).aestronglyMeasurable.integral_prod_right').aemeasurable
  refine (lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable ?_).1
    (HF γ hγ (hle.trans (min_le_left ..)) M hM hrot μ hμ q hq N hN).ne
  filter_upwards [(HP γ hγ (hle.trans (min_le_right ..)) M hM hrot μ hμ).1] with ω hω
  refine div_nonneg (finsum_nonneg fun y ↦ integral_nonneg fun ζ ↦ Real.rpow_nonneg ?_ q)
    (Nat.cast_nonneg _)
  exact extwo_quad_nonneg ((hω _ (measurableSet_cube _ _)).smul (inv_nonneg.2 ENNReal.toReal_nonneg)) _

/-- The upper bound for `𝒟_q(N)` by the smoothed majorant. -/
theorem order_dissipation_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∀ q : ℝ, 1 ≤ q → 2 * q ≤ γ ^ (-1 + δ) →
      ∃ C : ℝ, 0 < C ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, vecNorm e' = 1 → (∀ N : ℕ, 3 / 4 ≤ orderF M e' (2 * q) N) →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ (N : ℕ) (hN : 3 ≤ N), dissipationMoment M μ q N (by omega) ≤
        ENNReal.ofReal (C * ((N : ℝ) + 3) ^ (24 * q) * (3 : ℝ) ^ (-(γ * q) * N) *
          orderF M e' (2 * q) N ^ (2 * q)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, C₂, Y, hγ₁, hC₂, hY, HY⟩ := extwo_avg_Y d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, HI⟩ := extwo_integ_Y d hd cstar hcstar
  obtain ⟨γ₃, hγ₃, HO⟩ := order_oscillation_sum d hd cstar hcstar hδ
  refine ⟨min (min γ₁ γ₂) (min γ₃ 1), by positivity, fun γ hγ hle q hq hq₂ ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨hle₁, hle₂⟩, hle₃, hγ₁'⟩ := hle
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  obtain ⟨B, hB, HY⟩ := HY γ hγ hle₁ q hq
  obtain ⟨C₁, hC₁, HO⟩ := HO γ hγ hle₃ (2 * q) ⟨by linarith only [hq], hq₂⟩
  obtain ⟨Cos, hCos⟩ : ∃ Cos : ℝ, Cos = C₁ * 3 ^ (2 * d) := ⟨_, rfl⟩
  have hCos₀ : 0 < Cos := by rw [hCos]; positivity
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = 4 * (d + 1) * q := ⟨_, rfl⟩
  have hτ₀ : 0 < τ := by rw [hτ]; positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 4 * C₂ * Y ^ 4 * (2 + τ) ^ (6 * 4) := ⟨_, rfl⟩
  have hK₀ : 0 < K := by rw [hK]; positivity
  obtain ⟨Bh, hBh, hBB⟩ : ∃ Bh : ℝ, 0 ≤ Bh ∧ B ^ (1 / 2 : ℝ) = ENNReal.ofReal Bh :=
    ⟨_, ENNReal.toReal_nonneg,
      (ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hB.ne)).symm⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (3 / 4 : ℝ) ^ (2 * q) := ⟨_, rfl⟩
  have hs₀ : 0 < s := by rw [hs]; positivity
  refine ⟨Cos * K ^ q * 3 ^ (2 * q) + Bh * Real.sqrt Y / s, by positivity, ?_⟩
  intro M hM hrot e' he hF μ hμ N hN
  have := isProbabilityMeasure_sphereProb (d := d) (by omega)
  have hN₀ : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hFs : ENNReal.ofReal s ≤ ENNReal.ofReal (orderF M e' (2 * q) N ^ (2 * q)) := by
    rw [hs]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by norm_num) (hF N) (by positivity))
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = τ * ((N : ℤ) : ℝ) + 1 := ⟨_, rfl⟩
  have ht₁ : 1 ≤ t := by rw [ht]; push_cast; nlinarith only [hτ₀, hN₀]
  have hu : 1 + t ≤ (2 + τ) * (((N : ℤ) : ℝ) + 3) := by
    rw [ht]; push_cast; nlinarith only [hτ₀, hN₀]
  have hmain := extwo_main_le (N := N) hq₀ hγ₁' (by omega) hY hC₂ hCos₀ (by positivity)
    (by linarith only [ht₁]) hu hK
  have herr := extwo_err_le (Y := Y) (Bh := Bh) (N := N) d hq₀ (by omega) hγ₁' hY hBh hτ ht
  have hpoly : 1 ≤ (((N : ℤ) : ℝ) + 3) ^ (24 * q) :=
    Real.one_le_rpow (by push_cast; linarith only [hN₀]) (by positivity)
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (((N : ℤ) : ℝ) + 3) ^ (24 * q) *
    (3 : ℝ) ^ (-(γ * q * ((N : ℤ) : ℝ))) := ⟨_, rfl⟩
  have hW₀ : 0 < W := by
    have : (0 : ℝ) < ((N : ℤ) : ℝ) + 3 := by push_cast; positivity
    rw [hW]; positivity
  have hW₁ : (3 : ℝ) ^ (-(γ * q * ((N : ℤ) : ℝ))) ≤ W := by
    rw [hW]; exact le_mul_of_one_le_left (by positivity) hpoly
  rw [← hW] at hmain
  have hdir (ζ : USphere d) : extwoAvgY M μ N q (WithLp.ofLp ζ.1) ≤
      ENNReal.ofReal ((Cos * K ^ q * 3 ^ (2 * q)) * W + Bh * Real.sqrt Y * W / s) *
        ENNReal.ofReal (orderF M e' (2 * q) N ^ (2 * q)) := by
    have hζ := extwo_vecNorm_sphere ζ
    have hosc := HO M hM hrot e' _ he hζ 2 (3 ^ (2 * d)) (by positivity) N (by omega)
      (finite_cellIndex d (-(N : ℤ)) (0 - 2)).toFinset
      (fun _ ↦ (Nat.card (cellIndex d (-(N : ℤ)) (0 - 2)) : ℝ)⁻¹)
      (fun m hm ↦ extwo_weights (by omega) hm)
    rw [← hCos, ENNReal.ofReal_mul hCos₀.le,
      show ((2 : ℕ) : ℤ) - N = -(N : ℤ) + 2 by push_cast; ring] at hosc
    have hkey := HY M hM hrot μ hμ _ hζ N (by omega) t ht₁
    rw [hBB, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at hkey
    exact extwo_upper_comb (by positivity) (by positivity) hs₀ (by positivity) hkey hosc hmain
      (herr.trans (mul_le_mul_of_nonneg_left hW₁ (by positivity))) hFs
  rw [HI γ hγ hle₂ M hM hrot μ hμ N (by omega) q hq]
  refine (lintegral_mono hdir).trans (le_of_eq ?_)
  rw [lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_mul (by positivity), hW]
  push_cast
  congr 2
  rw [neg_mul]
  ring

/-- The rate of `𝒟_q(N)` is `ξ_{2q} - γ q` when `𝒮⁰_{2q}(N)` and `F(N) ^ (2 q)` have the rate
`ξ_{2q}`. -/
theorem order_dissipation_rate (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∀ q : ℝ, 1 ≤ q → 2 * q ≤ γ ^ (-1 + δ) →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ x : ℝ, (∀ e' : Vec d, vecNorm e' = 1 →
        (∀ N : ℕ, 3 / 4 ≤ orderRoot M e' (2 * q) N ∧
          orderRoot M e' (2 * q) N ≤ orderF M e' (2 * q) N ∧
          exexistSeq M e' (2 * q) N = ENNReal.ofReal (orderRoot M e' (2 * q) N ^ (2 * q))) ∧
        Tendsto (fun k : ℕ ↦ Real.logb 3 (orderRoot M e' (2 * q) (k + 2) ^ (2 * q)) /
          ((k : ℝ) + 2)) atTop (𝓝 x) ∧
        Tendsto (fun k : ℕ ↦ Real.logb 3 (orderF M e' (2 * q) (k + 2) ^ (2 * q)) /
          ((k : ℝ) + 2)) atTop (𝓝 x)) →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      (∀ k : ℕ, 0 < dissipationMoment M μ q ((k : ℤ) + 2) (by omega) ∧
        dissipationMoment M μ q ((k : ℤ) + 2) (by omega) < ⊤) ∧
      Tendsto (fun k : ℕ ↦ Real.logb 3 (dissipationMoment M μ q ((k : ℤ) + 2) (by omega)).toReal /
        ((k : ℝ) + 2)) atTop (𝓝 (x - γ * q)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, hγ₁, HL⟩ := extwo_core_lower d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, HU⟩ := order_dissipation_le d hd cstar hcstar hδ
  obtain ⟨γ₃, hγ₃, HT⟩ := order_dissipationMoment_lt_top d hd cstar hcstar
  refine ⟨min γ₁ (min γ₂ γ₃), by positivity, fun γ hγ hle q hq hq₂ M hM hrot x hx μ hμ ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨hle₁, hle₂, hle₃⟩ := hle
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  obtain ⟨c, hc, HL⟩ := HL γ hγ hle₁ q hq
  obtain ⟨C, hC, HU⟩ := HU γ hγ hle₂ q hq hq₂
  have he : vecNorm (Pi.single 0 1 : Vec d) = 1 := by simp [vecNorm]
  obtain ⟨hR, hR₁, hR₂⟩ := hx _ he
  obtain ⟨e', he'⟩ : ∃ e' : Vec d, e' = Pi.single 0 1 := ⟨_, rfl⟩
  rw [← he'] at he hR hR₁ hR₂
  have hroot (k : ℕ) : 0 < orderRoot M e' (2 * q) (k + 2) ^ (2 * q) :=
    Real.rpow_pos_of_pos ((by norm_num : (0 : ℝ) < 3 / 4).trans_le (hR _).1) _
  have hF (k : ℕ) : 0 < orderF M e' (2 * q) (k + 2) ^ (2 * q) :=
    Real.rpow_pos_of_pos ((by norm_num : (0 : ℝ) < 3 / 4).trans_le ((hR _).1.trans (hR _).2.1)) _
  have hlow (k : ℕ) : ENNReal.ofReal (c * ((k : ℝ) + 2 + 3) ^ (-12 * q) *
      (3 : ℝ) ^ (-(γ * q) * ((k : ℝ) + 2)) * orderRoot M e' (2 * q) (k + 2) ^ (2 * q)) ≤
      dissipationMoment M μ q ((k : ℤ) + 2) (by omega) := by
    have h := HL M hM hrot (fun e'' he'' N hN ↦ by
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ N)
      obtain ⟨h₁, -, h₃⟩ := (hx e'' he'').1 n
      rw [exexistSeq_eq M e'' _ hN rfl, h₃]
      exact ⟨ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by norm_num) h₁ (by positivity)),
        ENNReal.ofReal_lt_top⟩) μ hμ e' he ((k : ℤ) + 2) (by omega)
    rw [exexistSeq_eq M e' _ (n := k + 2) _ (by push_cast; rfl), (hR _).2.2,
      ← ENNReal.ofReal_mul (by push_cast; positivity)] at h
    push_cast at h
    rwa [← neg_mul] at h
  have hpos (k : ℕ) : 0 < dissipationMoment M μ q ((k : ℤ) + 2) (by omega) :=
    (ENNReal.ofReal_pos.2 (mul_pos (by positivity) (hroot k))).trans_le (hlow k)
  have hfin (k : ℕ) := HT γ hγ hle₃ M hM hrot μ hμ q hq ((k : ℤ) + 2) (by omega)
  refine ⟨fun k ↦ ⟨hpos k, hfin k⟩, ?_⟩
  have hD {k : ℕ} {a : ℝ} (ha : 0 < a) :
      Real.logb 3 a / ((k : ℝ) + 2) ≤
        Real.logb 3 (dissipationMoment M μ q ((k : ℤ) + 2) (by omega)).toReal / ((k : ℝ) + 2) ↔
      ENNReal.ofReal a ≤ dissipationMoment M μ q ((k : ℤ) + 2) (by omega) := by
    rw [div_le_div_iff_of_pos_right (by positivity), Real.logb_le_logb (by norm_num) ha
      (ENNReal.toReal_pos (hpos k).ne' (hfin k).ne), ENNReal.ofReal_le_iff_le_toReal (hfin k).ne]
  have hx₅ (k : ℕ) : (k : ℝ) + 2 + 3 ≤ 3 * ((k : ℝ) + 3) := by
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith only [this]
  have hrate {b s : ℝ} {u : ℕ → ℝ} (hb : 0 < b) (hu : ∀ k, 0 < u k)
      (h : Tendsto (fun k : ℕ ↦ Real.logb 3 (u k) / ((k : ℝ) + 2)) atTop (𝓝 x)) :
      Tendsto (fun k : ℕ ↦ Real.logb 3 (b * ((k : ℝ) + 3) ^ s *
        (3 : ℝ) ^ (-(γ * q) * ((k : ℝ) + 2)) * u k) / ((k : ℝ) + 2)) atTop (𝓝 (x - γ * q)) := by
    have := (qicommon_tendsto_logb_polyExp hb s (-(γ * q))).add h
    rw [neg_add_eq_sub] at this
    refine this.congr fun k ↦ ?_
    rw [Real.logb_mul (by positivity) (hu k).ne', add_div]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hrate (b := c * 3 ^ (-12 * q)) (s := -12 * q) (by positivity) hroot hR₁)
    (hrate (b := C * 3 ^ (24 * q)) (s := 24 * q) (by positivity) hF hR₂)
    (Eventually.of_forall fun k ↦ ?_) ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
  · refine (hD (mul_pos (by positivity) (hroot k))).2 ((ENNReal.ofReal_le_ofReal ?_).trans (hlow k))
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (hroot k).le
    rw [mul_assoc, ← Real.mul_rpow (by norm_num) (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) (hx₅ k)
      (by linarith only [hq₀])) hc.le
  · have h := HU M hM hrot e' he (fun N ↦ (hR N).1.trans (hR N).2.1) μ hμ (k + 2) (by omega)
    refine div_le_div_of_nonneg_right (Real.logb_le_logb_of_le (by norm_num)
      (ENNReal.toReal_pos (hpos k).ne' (hfin k).ne) ?_) (by positivity)
    refine ENNReal.toReal_le_of_le_ofReal (mul_pos (by positivity) (hF k)).le
      (h.trans (ENNReal.ofReal_le_ofReal ?_))
    push_cast
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (hF k).le
    rw [mul_assoc C, ← Real.mul_rpow (by norm_num) (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (hx₅ k)
      (by positivity)) hC.le

end QuenchedIntermittency
