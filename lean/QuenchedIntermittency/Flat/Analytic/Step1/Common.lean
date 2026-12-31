module

public import QuenchedIntermittency.Flat.Analytic.Step1.Bound
public import IntermittentField.Inviscid.PreA.Parameters
import IntermittentField.Inviscid.PreB.Holder
import IntermittentField.Inviscid.Bridge.Diffusivity
import SpontaneousStochasticity.CutoffRegularity.DepthProperties
import SpontaneousStochasticity.CutoffRegularity.SignedGrid
import SpontaneousStochasticity.Holdercut.Stream

/-! # Forced and affine estimates at a common cutoff depth -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open SpontaneousStochasticity SpontaneousStochasticity.CutoffRegularity
open scoped ENNReal

namespace QuenchedIntermittency.Flat

/-- The forced and affine closed-cube estimates use the same literal depth and exponent.
The depth floors satisfy the hypotheses of the *intermittent field* moment theorem. The constant in
the exponent can be increased to meet further tail estimates before choosing the disorder threshold. -/
theorem qiflatE_common_regular (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ (C1 K : ℝ) (kC : ℕ) (Ctail : ℝ), 2 ≤ C1 ∧ 0 < K ∧ 11 ≤ kC ∧ 1 ≤ Ctail ∧
      ∀ Creg : ℝ, Ctail ≤ Creg → ∃ γA : ℝ, 0 < γA ∧ γA ≤ 1 / 32 ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∀ (M : ABKModel d) (hM : IsShellModel M γ cstar)
          (ν : {v : ℝ // 0 < v}),
          let D := cube (0 : Vec d) 0
          let hP := ivbridge_shellLaw M hM hc
          let α := ivpre_alpha Creg γ
          let X := ivpre_X M hP ν C1 α kC
          let s := (Annealed.sigmaBar {M with nu := ν.1, nu_pos := ν.2} 0 : ℝ)
          let a := fun ω ↦ coeffField ν.1 0 ω
          ∀ᵐ ω ∂M.P.toMeasure,
            QIS1Reg (a ω) s (K * (3 : ℝ) ^ ((1 - α) * (X ω : ℝ) / 2)) α D ∧
            ∀ ξ : Vec d, ∃ v : Vec d → ℝ, ContinuousOn v (closure D) ∧
              v =ᵐ[volume.restrict D] TwoLevel.solutionFun D (cube_isDomain 0 0) (a ω)
                (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) ξ 0 ∧
              (∀ x ∈ frontier D, v x = vecDot ξ x) ∧
              ∀ x ∈ closure D, ∀ y ∈ closure D,
                |v x - v y| ≤ K * (3 : ℝ) ^ ((1 - α) * (X ω : ℝ) / 2) *
                  vecNorm ξ * euclideanDist x y ^ α := by
  obtain ⟨fG, KG, kG, hfG, hKG, hkG, hgrid⟩ := literalCutoff_grid d
  obtain ⟨fH, KH, kH, hfH, hKH, hkH, hholder⟩ := ivpre_holder d hd cstar hc
  obtain ⟨Cs, hCs, hstream⟩ := Holdercut.holdercut_stream d
  let C1 := max fG fH
  let kC := max kG kH
  let K := max (Cs * KG) KH
  have hC1 : 2 ≤ C1 := hfG.trans (le_max_left _ _)
  have hkC : 11 ≤ kC := hkG.trans (le_max_left _ _)
  have hK : 0 < K := hKH.trans_le (le_max_right _ _)
  obtain ⟨CtH, hCtH, hH⟩ := hholder C1 (le_max_right _ _) kC (le_max_right _ _)
  obtain ⟨CtD, hCtD, hD⟩ := literalCutoffDepth_properties d cstar hc kC hkC C1 hC1
  refine ⟨C1, K, kC, max CtH CtD, hC1, hK, hkC, hCtH.trans (le_max_left _ _), ?_⟩
  intro Cr hCr
  have hCr1 : 1 ≤ Cr := hCtD.trans ((le_max_right _ _).trans hCr)
  obtain ⟨γG, hγG, HG⟩ := hgrid C1 (le_max_left _ _) cstar Cr hc (zero_lt_one.trans_le hCr1)
  obtain ⟨γH, hγH, _, HH⟩ := hH Cr ((le_max_left _ _).trans hCr)
  obtain ⟨γD, hγD, hγ32, hcap, HD⟩ := hD Cr ((le_max_right _ _).trans hCr)
  refine ⟨min γD (min γG γH), lt_min hγD (lt_min hγG hγH), (min_le_left _ _).trans hγ32, ?_⟩
  intro γ hγ hsmall M hM ν D hP α X s a
  have hγd : γ ≤ γD := hsmall.trans (min_le_left _ _)
  have hαlo : 0 < α := by
    have := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hγd) (zero_le_one.trans hCr1)).trans hcap
    change 0 < 1 - Cr * Real.sqrt γ
    linarith
  have hαhi : α < 1 := by
    have := mul_pos (zero_lt_one.trans_le hCr1) (Real.sqrt_pos.2 hγ)
    change 1 - Cr * Real.sqrt γ < 1
    linarith
  have hfull := (HD hP hγd ν α hαlo le_rfl 0 0).2.1
  have hG := HG hP (hsmall.trans ((min_le_right _ _).trans (min_le_left _ _)))
    ν α hαlo le_rfl kC (le_max_left _ _) 0 0 hfull
  have hH := HH γ hγ (hsmall.trans ((min_le_right _ _).trans (min_le_right _ _))) M hM ν α hαlo le_rfl
  filter_upwards [hG, hH] with ω ⟨hj, hgridω⟩ hHω
  refine ⟨?_, fun ξ ↦ ?_⟩
  · have hQ : D = openCube (0 : Vec d) ((3 : ℝ) ^ (0 : ℤ)) := qiflatS1_cube_eq_openCube
    rw [hQ]
    intro G hG ψ hψ
    have hγ' : 0 < γ ∧ γ ≤ 1 / 32 := ⟨hγ, hγd.trans hγ32⟩
    have hg : M.gamma = γ := hM.1
    have hjM : ω ∈ OmegaReg d M.gamma := hg ▸ hj
    have he : (a ω).toFun = fun x ↦ ν.1 • (1 : Mat d) +
        (1 : ℝ) • Cutoff.cutoff 0 (Gauge.cutoffSampleOfOmegaReg hγ ⟨ω, hj⟩) x := by
      funext x
      rw [one_smul]
      exact (ivbridge_coeffField_split ν.1 0 ω x).trans
        (congrArg _ (ivbridge_cutoff_eq M M.shellPrefix.gamma_pos hjM 0 x))
    rw [he] at hψ
    obtain ⟨v, hva, hvc, hvz, hvb⟩ := hstream 0 0 ν.1 s α ν.2 (Annealed.sigmaBar _ _).2
      ⟨hαlo, hαhi⟩ (X ω) KG hKG hγ' ⟨ω, hj⟩ 1
      (fun l hl ↦ by
        have hse : s = (effectiveDiffusivity M.P hP 0 ν : ℝ) := ivbridge_sigmaBar_eq M hP 0 ν
        rw [hse]
        have h := hgridω true l hl
        simp only [ite_true] at h
        exact h)
      (some 0) (by simp) G hG ψ.toH1Function hψ _ (Or.inr ⟨rfl, ψ, rfl⟩)
    rw [Set.inter_eq_right.2 subset_closure] at hva
    refine ⟨v, hva, hvc, hvz rfl, fun x hx y hy ↦ ?_⟩
    have hb := hvb x hx y hy
    simp only [Int.cast_zero, mul_zero, Real.rpow_zero, one_mul] at hb
    refine hb.trans ?_
    have hd0 : 0 ≤ Holdercut.holdercutEstimateDatum 0 0 s ψ.toFun G := by
      unfold Holdercut.holdercutEstimateDatum
      exact add_nonneg (Algsuperdiff.Section4.Support.normalizedL2On_nonneg _ _)
        (mul_nonneg (mul_nonneg (inv_nonneg.2 (Annealed.sigmaBar _ _).2.le)
          (Real.rpow_nonneg (by norm_num) _)) ENNReal.toReal_nonneg)
    gcongr
    · exact Real.rpow_nonneg (euclideanDist_nonneg _ _) _
    · exact le_max_left _ _
  · obtain ⟨v, hv, hva, hvz, hvb⟩ := hHω ξ
    refine ⟨v, hv, hva, hvz, fun x hx y hy ↦ (hvb x hx y hy).trans ?_⟩
    change KH * (3 : ℝ) ^ ((1 - α) * (X ω : ℝ) / 2) * vecNorm ξ * euclideanDist x y ^ α ≤ _
    have := vecNorm_nonneg ξ
    have := euclideanDist_nonneg x y
    gcongr
    exact le_max_right _ _

end QuenchedIntermittency.Flat
