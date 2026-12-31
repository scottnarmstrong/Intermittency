module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import IntermittentField.Exponents.Dimension.Sphere
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidSolution
public import QuenchedIntermittency.Frozen.Defs.inviscidExponent
import IntermittentField.Block.Factors.Scales
import IntermittentField.Exponents.Oscillation.Sum.Linear
import IntermittentField.Exponents.Second.Pass2.Integrate
import IntermittentField.Inviscid.Limit.Solution
import QuenchedIntermittency.Ext.Inc.CellRate
import QuenchedIntermittency.Ext.Inc.Outer
import QuenchedIntermittency.Frozen.exponents_one_realization
import QuenchedIntermittency.Zero.Limits.Matrix

/-! # Increment exponents of one realization

The outer-cube Frobenius bound and the active-slope cell limits from Theorem 3.3
hold on a common event. They give both parts of Theorem 3.13 (`sections/01-statements.tex:278–291`). -/

public section

open MeasureTheory Filter Set Homogenization Homogenization.Book.Ch02
open AnomalousScaling IntermittentField IntermittentField.Dimension
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Topology

namespace QuenchedIntermittency.Inc

/-- On one conull event, the lower log slope holds at every admissible order and
every pair of directions, and the spherical and coordinate log slopes converge
on the active slopes in the lower order range. -/
theorem qiinc_realization_ae (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γB γq crg cflat : ℝ, ∃ hcFlat : cflat ≤ crg,
      0 < γq ∧ γq ≤ γB ∧ 0 < cflat ∧ cflat ≤ 1 ∧
      ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γB →
      let h := (blockLength κ γ : ℝ)
      let pstar := crg * (γ * h) ^ (-(1 / 2 : ℝ))
      let pflat := cflat * (γ * h) ^ (-(1 / 2 : ℝ))
      have hpFlat : pflat ≤ pstar := mul_le_mul_of_nonneg_right hcFlat
        (Real.rpow_nonneg (mul_nonneg hγ.le (by
          change (0 : ℝ) ≤ (blockLength κ γ : ℝ)
          have hk : 0 ≤ κ := by linarith only [hκ.1]
          exact_mod_cast (show 0 ≤ blockLength κ γ from Int.ceil_nonneg (mul_nonneg hk (abs_nonneg _))))) _)
      4 ≤ pstar ∧ (γ ≤ γq → 2 ≤ pflat) ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ hξ : ∀ p : ℝ, 2 ≤ p → p ≤ pstar → ∃! x : ℝ, IsInviscidExponent M p x,
        γ ≤ γq →
        ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
        ∀ᵐ ω ∂M.P.toMeasure,
          let R := Ioc (0 : ℝ) ((3 : ℝ) ^ (-4 : ℤ))
          let l : Filter R := comap Subtype.val (𝓝[>] (0 : ℝ))
          let I (p : ℝ) (ξ : USphere d) (r : R) (v : Vec d) :=
            let u := inviscidSolution 0 (WithLp.ofLp ξ.1) ω
            volumeAverage (cube 0 (-2)) (fun x ↦ |u (x + r.val • v) - u x| ^ p)
          (∀ (p : ℝ) (hp : 2 ≤ p) (hps : p ≤ pstar) (ξ v : USphere d),
            ((p - inviscidExponent M p (hξ p hp hps) : ℝ) : EReal) ≤
              liminf (fun r : R ↦ ENNReal.log (ENNReal.ofReal (I p ξ r (WithLp.ofLp v.1))) *
                ((Real.log r.val)⁻¹ : ℝ)) l) ∧
          (∀ (p : ℝ) (hp : 2 ≤ p) (hpf : p ≤ pflat) (ξ : USphere d),
            let e := WithLp.ofLp ξ.1
            let a := inviscidExponent M p (hξ p hp (hpf.trans hpFlat))
            0 < vecDot e (matVecMul (μ ω (cube 0 (-2))) e) →
            (∀ r : R, Integrable (fun v : USphere d ↦ I p ξ r (WithLp.ofLp v.1)) (sphereProb d)) ∧
            Tendsto (fun r : R ↦ ENNReal.log (ENNReal.ofReal
              (∫ v : USphere d, I p ξ r (WithLp.ofLp v.1) ∂sphereProb d)) * ((Real.log r.val)⁻¹ : ℝ))
              l (𝓝 ((p - a : ℝ) : EReal)) ∧
            Tendsto (fun r : R ↦ ENNReal.log (ENNReal.ofReal
              ((d : ℝ)⁻¹ * ∑ i : Fin d, I p ξ r (Pi.single i 1))) * ((Real.log r.val)⁻¹ : ℝ))
              l (𝓝 ((p - a : ℝ) : EReal))) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γB, crg, hγB, hcrg, HO⟩ := qiinc_outer_frob_ae d hd cstar hcstar κ hκ
  obtain ⟨γ₁, c₁, hγ₁, hc₁, HE⟩ := exponents_one_realization d hd cstar hcstar κ hκ
  obtain ⟨γ₂, hγ₂, HL⟩ := ivlim_ae_inviscidSolution d hd cstar hcstar.1
  let cflat := min c₁ (min crg 1)
  have hcflat : 0 < cflat := lt_min hc₁ (lt_min hcrg one_pos)
  obtain ⟨γ₃, hγ₃, HR⟩ := bkfac_window hκ.1 hcflat
  let γq := min γB (min γ₁ (min γ₂ γ₃))
  refine ⟨γB, γq, crg, cflat, (min_le_right _ _).trans (min_le_left _ _),
    lt_min hγB (lt_min hγ₁ (lt_min hγ₂ hγ₃)), min_le_left _ _,
    hcflat, (min_le_right _ _).trans (min_le_right _ _), ?_⟩
  intro γ hγ hγle h pstar pflat hpFlat
  have hh : 0 ≤ (blockLength κ γ : ℝ) := by
    have hk : 0 ≤ κ := by linarith only [hκ.1]
    exact_mod_cast (show 0 ≤ blockLength κ γ from Int.ceil_nonneg (mul_nonneg hk (abs_nonneg _)))
  have ht : 0 ≤ (γ * h) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (mul_nonneg hγ.le hh) _
  have hq₃ (hq : γ ≤ γq) : γ ≤ γ₃ :=
    hq.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hps, H⟩ := HO γ hγ hγle
  refine ⟨hps, fun hq ↦ HR γ hγ (hq₃ hq), fun M hM hrot ↦ ?_⟩
  obtain ⟨hξ, hBounds, hOuter⟩ := H M hM hrot
  refine ⟨hξ, fun hq μ hμ ↦ ?_⟩
  have hpFlatOrig : pflat ≤ c₁ * (γ * h) ^ (-(1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) ht
  have hq₁ : γ ≤ γ₁ := hq.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hq₂ : γ ≤ γ₂ := hq.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hpf0 : 2 ≤ pflat := HR γ hγ (hq₃ hq)
  obtain ⟨_, _, hCell⟩ := HE γ hγ hq₁ M hM hrot
  obtain ⟨_, _, Hlin⟩ := HL γ hγ hq₂
  filter_upwards [hOuter, hCell μ hμ, (Hlin M hM hrot).2] with ω ho hcell hlin
  dsimp only
  have hsum (ξ : Vec d) : inviscidSolution 0 ξ ω =
      fun x ↦ ∑ i, ξ i * inviscidSolution 0 (Pi.single i 1) ω x :=
    exosc_linear_sum (U := fun e ↦ inviscidSolution 0 e ω) (hlin 0) ξ
  constructor
  · intro p hp hps ξ v
    exact qiinc_inviscid_liminf_logSlope hd hp (hBounds p hp hps).1.le (hBounds p hp hps).2 hsum
      (ho p hp hps) _ _ (extwo_vecNorm_sphere ξ) (extwo_vecNorm_sphere v)
  · intro p hp hpf ξ hActive
    have hps := hpf.trans hpFlat
    have hξn := extwo_vecNorm_sphere ξ
    have hX := (hcell p 1 hp (hpf.trans hpFlatOrig) le_rfl (by linarith [hpf0.trans hpFlatOrig])
      _ hξn hActive).1
    refine qiinc_inviscid_averaged_logSlope hd hp (hBounds p hp hps).1 (hBounds p hp hps).2
      (hsum _) hX (fun ε hε ↦ (ho p hp hps ε hε).mono fun N hN ↦ ?_)
    exact (Zero.qizero_cellAvg_rpow_le_matInner (finite_cellIndex d _ _)
      (fun y ↦ inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω) hξn (zero_lt_two.trans_le hp)).trans hN

end QuenchedIntermittency.Inc
