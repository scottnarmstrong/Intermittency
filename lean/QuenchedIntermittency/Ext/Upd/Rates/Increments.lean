module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidIncrement
public import IntermittentField.Frozen.Defs.radialDisplacement
public import IntermittentField.Frozen.Defs.sphereProb
public import QuenchedIntermittency.Frozen.Defs.inviscidExponent
import IntermittentField.Block.Factors.Scales
import IntermittentField.Inviscid.MeasureExists.Zero
import QuenchedIntermittency.Ext.Inc.Realization

/-! # Quenched increment rates

Theorem 3.13(a)–(b), *Quenched intermittency*, `sections/01-statements.tex:273–291`. One event of
full measure gives the two conclusions for the shared *The intermittent field* increment. The
increment thresholds and the flat range coefficient can be chosen below prescribed positive bounds
for use in the joint statement of Theorems 3.13–3.15.
-/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace QuenchedIntermittency

/-- The order windows, existence assertions and joint event of Theorem 3.13. -/
theorem quenched_increment_rates (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {γA : ℝ} (hγA : 0 < γA)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) {cMax : ℝ} (hcMax : 0 < cMax) :
    haveI : NeZero d := ⟨by omega⟩
    let Sph := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
    let R : Set ℝ := Set.Ioc 0 ((3 : ℝ) ^ (-4 : ℤ))
    let rZero : Filter R := comap Subtype.val (𝓝[>] (0 : ℝ))
    let axis (a : Fin d) : Sph := ⟨(EuclideanSpace.basisFun (Fin d) ℝ) a, by
      exact mem_sphere_zero_iff_norm.mpr ((EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one a)⟩
    ∃ γB γq crg cflat : ℝ, ∃ hcFlat : cflat ≤ crg,
      0 < γq ∧ γq ≤ γB ∧ γB ≤ γA ∧ 0 < cflat ∧ cflat ≤ 1 ∧ cflat ≤ cMax ∧
      ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γB →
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
            rZero (𝓝 ((p - inviscidExponent M p (hξ p hp hps) : ℝ) : EReal)))) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γB, γq, crg, c₀, hc₀rg, hq, hqB, hc₀, hc₁, HR⟩ :=
    Inc.qiinc_realization_ae d hd cstar hcstar κ hκ
  obtain ⟨γE, hE, HE⟩ := ivmex_exists_zero d hd cstar hcstar
  let cflat := min c₀ cMax
  have hcflat : 0 < cflat := lt_min hc₀ hcMax
  have hcflat₀ : cflat ≤ c₀ := min_le_left _ _
  obtain ⟨γW, hW, HW⟩ := bkfac_window hκ.1 hcflat
  let γB' := min γB (min γE γA)
  let γq' := min γq (min γW γB')
  have hq'B : γq' ≤ γB' := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨γB', γq', crg, cflat, hcflat₀.trans hc₀rg,
    lt_min hq (lt_min hW (lt_min (hq.trans_le hqB) (lt_min hE hγA))),
    hq'B, (min_le_right _ _).trans (min_le_right _ _), hcflat, hcflat₀.trans hc₁,
    min_le_right _ _, ?_⟩
  intro γ hγ hγB h pstar pflat hh hpFlat
  have hB : γ ≤ γB := hγB.trans (min_le_left _ _)
  have he : γ ≤ γE := hγB.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨hpstar, _, H⟩ := HR γ hγ hB
  refine ⟨hpstar, fun hγq ↦ HW γ hγ (hγq.trans ((min_le_right _ _).trans (min_le_left _ _))),
    fun M hM hrot ↦ ?_⟩
  obtain ⟨hξ, hRates⟩ := H M hM hrot
  obtain ⟨μ₀, hμ₀, _⟩ := HE γ hγ he M hM hrot
  refine ⟨hξ, ⟨μ₀, hμ₀⟩, fun hγq μ hμ ↦ ?_⟩
  have hh' : 0 ≤ h := by
    change (0 : ℝ) ≤ (blockLength κ γ : ℝ)
    exact_mod_cast hh
  have hFlat₀ : pflat ≤ c₀ * (γ * h) ^ (-(1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right hcflat₀ (Real.rpow_nonneg (mul_nonneg hγ.le hh') _)
  filter_upwards [hRates (hγq.trans (min_le_left _ _)) μ hμ] with ω hRate
  have hAxis (a : Fin d) : WithLp.ofLp ((EuclideanSpace.basisFun (Fin d) ℝ) a) = Pi.single a 1 := by
    rw [EuclideanSpace.basisFun_apply]
    rfl
  constructor
  · exact hRate.1
  · intro p hp hpf ξ _hps _e hActive
    simpa only [inviscidIncrement, radialDisplacement, WithLp.ofLp_smul, hAxis] using
      hRate.2 p hp (hpf.trans hFlat₀) ξ hActive

end QuenchedIntermittency
