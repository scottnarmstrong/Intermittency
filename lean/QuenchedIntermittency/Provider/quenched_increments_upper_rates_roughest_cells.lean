module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidIncrement
public import IntermittentField.Frozen.Defs.radialDisplacement
public import IntermittentField.Frozen.Defs.sphereProb
public import IntermittentField.Frozen.Defs.structureFn
public import QuenchedIntermittency.Frozen.Defs.holderExponent
public import QuenchedIntermittency.Frozen.Defs.inviscidExponent
public import QuenchedIntermittency.Frozen.Defs.inviscidSpatialAvg
public import QuenchedIntermittency.Frozen.Defs.roughestExponent
public import QuenchedIntermittency.Frozen.Defs.spatialAvg
public import QuenchedIntermittency.Frozen.Defs.upperLogRate
import QuenchedIntermittency.Ext.Upd.Mixing.Main
import QuenchedIntermittency.Ext.Upd.Rates.Increments
import QuenchedIntermittency.Ext.Upd.Roughest.HolderReverse
import QuenchedIntermittency.Ext.Upd.Roughest.Secant

/-! Proof of `QuenchedIntermittency.quenched_increments_upper_rates_roughest_cells` (Theorems 3.13–3.15).

The four theorems are joined in the order of the constants: the common threshold `γ_A` and regularity constant come
first; for each `κ`, the coefficient `c_♭` is chosen below the ceilings of the positive-viscosity and secant clauses,
and the secant threshold `γ₅` is chosen last. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace QuenchedIntermittency.Provider

noncomputable section

/-- Theorems 3.13–3.15 with shared admissible ranges and regularity constant. The outputs give
exponent and energy-measure existence and the quenched increment rates (Theorem 3.13), upper-rate equality at positive
viscosity, with the common rate in `[0, p]` (Theorem 3.14, `11-large.tex:4`), the large-order limit and Hölder
characterization (Theorem 3.15(a),(b)), and the positive-energy secant bracket at the smallest threshold (Theorem
3.15(c)). The pathwise increment is *The intermittent field*'s `inviscidIncrement hd p hp e z ω` at the displacement
`radialDisplacement r hr v` (*The intermittent field*), called on Euclidean unit sphere points `ξ, v`, radii
`r ∈ (0, 3^{−4}]`, and the order windows `[2, p_*]` in (a) and `[2, p_♭]` in (b). The sphere average uses the ordinary
integral with an integrability certificate. -/
theorem quenched_increments_upper_rates_roughest_cells (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA Creg : ℝ, 0 < γA ∧ 1 ≤ Creg ∧
    ∀ (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1),
    let Sph := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
    let R : Set ℝ := Set.Ioc 0 ((3 : ℝ) ^ (-4 : ℤ))
    let rZero : Filter R := comap Subtype.val (𝓝[>] (0 : ℝ))
    let axis (a : Fin d) : Sph := ⟨(EuclideanSpace.basisFun (Fin d) ℝ) a, by
      exact mem_sphere_zero_iff_norm.mpr ((EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one a)⟩
    ∃ γB γq γ₅ crg cflat C : ℝ, ∃ hcFlat : cflat ≤ crg,
      0 < γ₅ ∧ γ₅ ≤ γq ∧ γq ≤ γB ∧ γB ≤ γA ∧
      0 < cflat ∧ cflat ≤ 1 ∧ 0 < C ∧
      (∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γB →
        let h : ℝ := blockLength κ γ
        let pstar : ℝ := crg * (γ * h) ^ (-(1 / 2 : ℝ))
        let pflat : ℝ := cflat * (γ * h) ^ (-(1 / 2 : ℝ))
        have hh : 0 ≤ blockLength κ γ :=
          Int.ceil_nonneg (mul_nonneg (by linarith [hκ.1]) (abs_nonneg _))
        have hpFlat : pflat ≤ pstar :=
          mul_le_mul_of_nonneg_right hcFlat
            (Real.rpow_nonneg (mul_nonneg hγ.le (by dsimp [h]; exact_mod_cast hh)) _)
        4 ≤ pstar ∧ (γ ≤ γq → 2 ≤ pflat) ∧
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∃ hξ : ∀ p : ℝ, 2 ≤ p → p ≤ pstar → ∃! x : ℝ, IsInviscidExponent M p x,
        (∃ μ, IsEnergyMeasure M 0 μ) ∧
        (γ ≤ γq →
        ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
        ∀ᵐ ω ∂M.P.toMeasure,
          (∀ (p : ℝ) (hp : 2 ≤ p) (hps : p ≤ pstar) (ξ v : Sph),
          ((p - inviscidExponent M p (hξ p hp hps) : ℝ) : EReal) ≤
            liminf (fun r : R ↦
              ENNReal.log (ENNReal.ofReal
                  (inviscidIncrement hd p (zero_lt_two.trans_le hp) ξ (radialDisplacement r.1 r.2 v) ω)) *
                (((Real.log r.1)⁻¹ : ℝ) : EReal)) rZero) ∧
          (∀ (p : ℝ) (hp : 2 ≤ p) (hpf : p ≤ pflat), ∀ ξ : Sph,
          have hps : p ≤ pstar := hpf.trans hpFlat
          let e := WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d))
          0 < vecDot e (matVecMul (μ ω (cube 0 (-2))) e) →
          (∀ r : R, Integrable
            (fun v : Sph ↦ inviscidIncrement hd p (zero_lt_two.trans_le hp) ξ (radialDisplacement r.1 r.2 v) ω)
            (sphereProb d)) ∧
          Tendsto (fun r : R ↦
            ENNReal.log (ENNReal.ofReal (∫ v : Sph,
              inviscidIncrement hd p (zero_lt_two.trans_le hp) ξ (radialDisplacement r.1 r.2 v) ω ∂sphereProb d)) *
              (((Real.log r.1)⁻¹ : ℝ) : EReal))
            rZero (𝓝 ((p - inviscidExponent M p (hξ p hp hps) : ℝ) : EReal)) ∧
          Tendsto (fun r : R ↦ ENNReal.log (ENNReal.ofReal ((d : ℝ)⁻¹ *
            ∑ a : Fin d, inviscidIncrement hd p (zero_lt_two.trans_le hp) ξ (radialDisplacement r.1 r.2 (axis a)) ω)) *
              (((Real.log r.1)⁻¹ : ℝ) : EReal))
            rZero (𝓝 ((p - inviscidExponent M p (hξ p hp hps) : ℝ) : EReal))))) ∧
      (∀ Cmol : ℝ, 0 ≤ Cmol → ∃ γ₂ : ℝ, 0 < γ₂ ∧ γ₂ ≤ γA ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ γ₂ →
        let h : ℝ := blockLength κ γ
        let pflat : ℝ := cflat * (γ * h) ^ (-(1 / 2 : ℝ))
        2 ≤ pflat ∧
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / h →
        ∀ e' ξ : Vec d, Book.Ch02.vecNorm e' = 1 → Book.Ch02.vecNorm ξ = 1 →
        ∀ p : ℝ, 2 ≤ p → p ≤ pflat →
          let a := upperLogRate (fun k ↦ structureFn M e' p (n + 2 + k) n (by omega))
          0 ≤ a ∧ a ≤ (p : EReal) ∧
          upperLogRate (fun k ↦ ENNReal.ofReal (spatialAvg M p (n + 2 + k) n (by omega) ξ ω)) = a) ∧
      (∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1),
        0 ≤ roughestExponent ξ hξ ω ∧
        (∀ p : ℝ, 2 ≤ p →
          (p : EReal) * roughestExponent ξ hξ ω ≤ (p : EReal) - upperLogRate (fun k ↦
            ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) ∧
          (p : EReal) - upperLogRate (fun k ↦
            ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) ≤
            (p : EReal) * roughestExponent ξ hξ ω + ((d : ℝ) : EReal)) ∧
        Tendsto (fun p : ℝ ↦ upperLogRate (fun k ↦
            ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) *
            ((p⁻¹ : ℝ) : EReal)) atTop (𝓝 (1 - roughestExponent ξ hξ ω)) ∧
        ((1 - Creg * Real.sqrt γ : ℝ) : EReal) ≤ roughestExponent ξ hξ ω ∧
        ((∃ a : ℝ, ∀ x ∈ cube 0 (-2), inviscidSolution 0 ξ ω x = a) →
          roughestExponent ξ hξ ω = ⊤) ∧
        (∀ _hnc : ¬ ∃ a : ℝ, ∀ x ∈ cube 0 (-2), inviscidSolution 0 ξ ω x = a,
          ∃ hH : ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∃ K : ℝ≥0,
            HolderOnWith K α.toNNReal (inviscidSolution 0 ξ ω) (closure (cube 0 (-2))),
          roughestExponent ξ hξ ω = (holderExponent ξ hξ ω hH : EReal) ∧
          holderExponent ξ hξ ω hH ≤ 1)) ∧
      (∀ γ : ℝ, 0 < γ → γ ≤ γ₅ →
        let h : ℝ := blockLength κ γ
        let P : ℝ := cflat * (γ * h) ^ (-(1 / 2 : ℝ))
        let t : ℝ := (1 - h ^ (-(1 / 2 : ℝ))) * P
        3 ≤ P ∧ 2 ≤ t ∧ t < P ∧
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∃ (ξP ξt : ℝ), IsInviscidExponent M P ξP ∧ IsInviscidExponent M t ξt ∧
        let b : ℝ := (ξP - ξt) / (P - t)
        γ * P / (d + 2) * (1 - C / Real.sqrt h) ≤ b ∧
        1 - b ≤ 1 - cflat / (d + 2) * (1 - C / Real.sqrt h) * Real.sqrt (γ / h) ∧
        ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
        ∀ᵐ ω ∂M.P.toMeasure, ∀ (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1),
          0 < vecDot ξ (matVecMul (μ ω (cube 0 (-2))) ξ) →
          ((1 - Creg * Real.sqrt γ : ℝ) : EReal) ≤ roughestExponent ξ hξ ω ∧
          roughestExponent ξ hξ ω ≤ ((1 - b : ℝ) : EReal)) :=
  by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γH, CH, hγH, hCH, HH⟩ := qirough_large_order_holder_ae d hd cstar hcstar
  obtain ⟨γS, CS, hγS, _, HS⟩ := qirough_secant_ae d hd cstar hcstar
  have hreg {C' γ : ℝ} {s : EReal} (hC' : C' ≤ max CH CS)
      (hs : ((1 - C' * Real.sqrt γ : ℝ) : EReal) ≤ s) :
      ((1 - max CH CS * Real.sqrt γ : ℝ) : EReal) ≤ s :=
    (EReal.coe_le_coe_iff.2 (sub_le_sub_left
      (mul_le_mul_of_nonneg_right hC' (Real.sqrt_nonneg γ)) 1)).trans hs
  have hγA : 0 < min γH γS := lt_min hγH hγS
  refine ⟨min γH γS, max CH CS, hγA, hCH.trans (le_max_left _ _), ?_⟩
  intro κ hκ Sph R rZero axis
  obtain ⟨_, c₀, C, _, _, hc₀, _, hC, HS⟩ := HS κ hκ
  obtain ⟨cU, hcU, _, HU⟩ :=
    quenched_upper_rates_positive_viscosity d hd cstar hcstar (min γH γS) hγA κ hκ
  obtain ⟨γB, γq, crg, cflat, hcFlat, hγq, hqB, hBA, hcf, hcf₁, hcap, HI⟩ :=
    quenched_increment_rates d hd cstar hcstar hγA κ hκ (lt_min hc₀ hcU)
  obtain ⟨γ₅, hγ₅, _, HS⟩ := HS cflat hcf (hcap.trans (min_le_left _ _))
  refine ⟨γB, γq, min γ₅ γq, crg, cflat, C, hcFlat, lt_min hγ₅ hγq, min_le_right _ _, hqB, hBA,
    hcf, hcf₁, hC, HI, HU cflat hcf (hcap.trans (min_le_right _ _)), ?_, ?_⟩
  · intro γ hγ hγA M hM hrot
    filter_upwards [HH γ hγ (hγA.trans (min_le_left _ _)) M hM hrot] with ω hω ξ hξ
    obtain ⟨hpos, horder, hlimit, hlow, hrest⟩ := hω ξ hξ
    exact ⟨hpos, horder, hlimit, hreg (le_max_left _ _) hlow, hrest⟩
  · intro γ hγ hγ₅ h P t
    obtain ⟨hP, ht, htP, HS⟩ := HS γ hγ (hγ₅.trans (min_le_left _ _))
    refine ⟨hP, ht, htP, fun M hM hrot ↦ ?_⟩
    obtain ⟨ξP, ξt, hξP, hξt, hb, hb', HS⟩ := HS M hM hrot
    refine ⟨ξP, ξt, hξP, hξt, hb, hb', fun μ hμ ↦ ?_⟩
    filter_upwards [HS μ hμ] with ω hω ξ hξ hActive
    exact ⟨hreg (le_max_right _ _) (hω ξ hξ hActive).1, (hω ξ hξ hActive).2⟩

end

end QuenchedIntermittency.Provider
