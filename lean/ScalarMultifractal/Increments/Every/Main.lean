module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidIncrement
public import IntermittentField.Frozen.Defs.radialDisplacement
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
import IntermittentField.Exponents.Oscillation.Sum.Linear
import IntermittentField.Exponents.Second.Pass2.Integrate
import IntermittentField.Inviscid.Limit.Solution
import QuenchedIntermittency.Common.Rates.LogRate
import QuenchedIntermittency.Ext.Inc.CellRate
import QuenchedIntermittency.Ext.Inc.Outer
import QuenchedIntermittency.Frozen.exponents_one_realization
import ScalarMultifractal.Increments.Every.Cells
import ScalarMultifractal.Increments.Every.Radius

/-! # The increments of one realization in every direction

`sections/11-increments.tex`, "Increments" in the proof of Theorem 3.18. The lower limit is Theorem 3.13(a) of
*Quenched intermittency*. The upper limit follows from the lower rate of the cells in the direction `v` (`Cells`), the
exponent of the cells of `A_*` (Theorem 3.3 of *Quenched intermittency*) and the comparison of `Radius`, at every real
order. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency
open scoped ENNReal NNReal

namespace ScalarMultifractal

/-- A bound of a logarithmic rate at the depth `k + 2`, as a power bound. -/
private theorem power_bounds_of_rate (x b : ℝ) (k : ℕ) :
    let q : EReal := ENNReal.log (ENNReal.ofReal x) * ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)
    ((b : EReal) < q → (3 : ℝ) ^ (((k : ℝ) + 2) * b) ≤ x) ∧ (q < (b : EReal) → x ≤ (3 : ℝ) ^ (((k : ℝ) + 2) * b)) := by
  have h0 : (0 : ℝ) < 3 ^ (((k : ℝ) + 2) * b) := by positivity
  have e := Common.qicommon_logRate_eq (ENNReal.ofReal_pos.2 h0) ENNReal.ofReal_lt_top ((k : ℝ) + 2)
  rw [ENNReal.toReal_ofReal h0.le, Real.logb_rpow three_pos (by norm_num), mul_div_cancel_left₀ _ (by positivity)] at e
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> by_contra! hx <;> refine h.not_ge ?_ <;> rw [← e]
  · exact Common.qicommon_logRate_mono (ENNReal.ofReal_le_ofReal hx.le) k
  · exact Common.qicommon_logRate_mono (ENNReal.ofReal_le_ofReal hx.le) k

/-- The depths `k + 2` are all large integers. -/
private theorem eventually_int_of_nat {P : ℤ → Prop} (h : ∀ᶠ k : ℕ in atTop, P ((k : ℤ) + 2)) : ∀ᶠ N : ℤ in atTop, P N := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop ((K : ℤ) + 2)] with N hN
  simpa [show ((N - 2).toNat : ℤ) = N - 2 by omega] using hK (N - 2).toNat (by omega)

/-- **The increments in every direction**: the content of Theorem 3.18, for the use of its corollary. -/
theorem Increments.exists_increment_limit (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    let Sph := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
    let R : Set ℝ := Set.Ioc 0 ((3 : ℝ) ^ (-4 : ℤ))
    let rZero : Filter R := comap Subtype.val (𝓝[>] (0 : ℝ))
    ∃ γdir cflat : ℝ, 0 < γdir ∧ 0 < cflat ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γdir →
      let pflat : ℝ := cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ))
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ ξe : ℝ → ℝ,
        (∀ p ∈ Set.Icc 2 pflat, IsInviscidExponent M p (ξe p) ∧
          ∀ x : ℝ, IsInviscidExponent M p x → x = ξe p) ∧
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (p : ℝ) (hp : p ∈ Set.Icc 2 pflat) (ξ v : Sph),
        0 < vecDot (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d)))
          (matVecMul (μ ω (cube 0 (-2))) (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d)))) →
        Tendsto (fun r : R ↦
            ENNReal.log (ENNReal.ofReal (inviscidIncrement hd p (zero_lt_two.trans_le hp.1) ξ
              (radialDisplacement r.1 r.2 v) ω)) * (((Real.log r.1)⁻¹ : ℝ) : EReal))
          rZero (𝓝 ((p - ξe p : ℝ) : EReal)) := by
  have : NeZero d := ⟨by omega⟩
  intro Sph R rZero
  obtain ⟨γ₁, c₁, hγ₁, hc₁, H₁⟩ := Increments.exists_ae_cells_lower_rate d hd cstar hcstar κ hκ
  obtain ⟨γ₂, c₂, hγ₂, hc₂, H₂⟩ := exponents_one_realization d hd cstar hcstar κ hκ
  obtain ⟨γ₃, c₃, hγ₃, hc₃, H₃⟩ := Inc.qiinc_outer_frob_ae d hd cstar hcstar κ hκ
  obtain ⟨γ₄, hγ₄, H₄⟩ := ivlim_ae_inviscidSolution d hd cstar hcstar.1
  have hc : 0 < min c₁ (min c₂ c₃) := by positivity
  refine ⟨min γ₁ (min γ₂ (min γ₃ γ₄)), min c₁ (min c₂ c₃), by positivity, hc, fun γ hγ hle ↦ ?_⟩
  simp only [le_min_iff] at hle
  intro pflat M hM hrot
  obtain ⟨ξe, hξe, H₁⟩ := H₁ γ hγ hle.1 M hM hrot
  obtain ⟨hξ₂, _, H₂⟩ := H₂ γ hγ hle.2.1 M hM hrot
  obtain ⟨-, H₃⟩ := H₃ γ hγ hle.2.2.1
  obtain ⟨hξ₃, hbd, H₃⟩ := H₃ M hM hrot
  obtain ⟨_, _, H₄⟩ := H₄ γ hγ hle.2.2.2
  have hpf {c : ℝ} (hle : min c₁ (min c₂ c₃) ≤ c) {p : ℝ} (hp : p ∈ Set.Icc 2 pflat) :
      p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) := hp.2.trans (mul_le_mul_of_nonneg_right hle
    (pos_of_mul_pos_right (show 0 < pflat by linarith only [hp.1, hp.2]) hc.le).le)
  have hle₁ : min c₁ (min c₂ c₃) ≤ c₁ := min_le_left _ _
  have hle₂ : min c₁ (min c₂ c₃) ≤ c₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hle₃ : min c₁ (min c₂ c₃) ≤ c₃ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ξe, fun p hp ↦ hξe p ⟨hp.1, hpf hle₁ hp⟩, fun μ hμ ↦ ?_⟩
  filter_upwards [H₁ μ hμ, H₂ μ hμ, H₃, (H₄ M hM hrot).2] with ω hlow hcell hout hlin p hp ξ v hpos
  have hξ := extwo_vecNorm_sphere ξ
  have hv := extwo_vecNorm_sphere v
  have he {x : ℝ} (hx : IsInviscidExponent M p x) : x = ξe p := (hξe p ⟨hp.1, hpf hle₁ hp⟩).2 x hx
  have h₁ := hlow p ⟨hp.1, hpf hle₁ hp⟩ _ _ hξ hv hpos
  have h₂ := (hcell p 1 hp.1 (hpf hle₂ hp) le_rfl (by linarith only [hp.1, hpf hle₂ hp]) _ hξ hpos).1
  have h₃ := hout p hp.1 (hpf hle₃ hp)
  have hb := hbd p hp.1 (hpf hle₃ hp)
  have e {h : ∃! x : ℝ, IsInviscidExponent M p x} : inviscidExponent M p h = ξe p := he (Classical.choose_spec h.exists)
  rw [e] at h₂ h₃ hb
  have hsum (ζ : Vec d) : inviscidSolution 0 ζ ω = fun x ↦ ∑ i, ζ i * inviscidSolution 0 (Pi.single i 1) ω x :=
    exosc_linear_sum (U := fun e ↦ inviscidSolution 0 e ω) (hlin 0) ζ
  refine tendsto_of_le_liminf_of_limsup_le (Inc.qiinc_inviscid_liminf_logSlope hd hp.1 hb.1.le hb.2 hsum h₃ _ _ hξ hv) ?_
  refine le_of_forall_gt_imp_ge_of_dense fun b hb' ↦ ?_
  obtain ⟨b', hb₁, hb₂⟩ := EReal.lt_iff_exists_real_btwn.1 hb'
  refine le_trans (limsup_le_of_le (by isBoundedDefault) ?_) hb₂.le
  have hr := Increments.eventually_rpow_le_increment d hd (continuous_inviscidSolution 0 (WithLp.ofLp ξ.1) ω).continuousOn
    hp.1 hb.1 hb.2 hv (fun η hη ↦ eventually_int_of_nat ?_) (fun η hη ↦ eventually_int_of_nat ?_)
    (sub_pos.2 (EReal.coe_lt_coe_iff.1 hb₁))
  · filter_upwards [hr] with r hr
    rw [add_sub_cancel] at hr
    exact (Inc.qiinc_logSlope_bounds_iff r.2.1 (r.2.2.trans_lt (by norm_num))).2.2 (ENNReal.ofReal_le_ofReal hr)
  · filter_upwards [eventually_lt_of_lt_liminf ((EReal.coe_lt_coe_iff.2 (sub_lt_self (ξe p) hη)).trans_le h₁)] with k hk
    simp only [exosc_faceGrad_inviscid _ (hsum _)]
    push_cast
    exact (power_bounds_of_rate _ _ k).1 hk
  · filter_upwards [h₂.eventually (gt_mem_nhds (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right (ξe p) hη)))] with k hk
    simp only [exosc_faceGrad_inviscid _ (hsum _)]
    push_cast
    exact (power_bounds_of_rate _ _ k).2 hk

end ScalarMultifractal
