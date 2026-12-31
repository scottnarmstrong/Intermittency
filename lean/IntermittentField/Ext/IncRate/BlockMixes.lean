module

public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
import IntermittentField.Ext.IncRate.ProjectionLimit
import IntermittentField.Ext.IncRate.Vectors
import IntermittentField.Frozen.inviscidStructureFn_eq
import IntermittentField.Exponents.Conventions.Limit
import IntermittentField.Ext.IncRate.Viscous
import IntermittentField.Exponents.Conventions.Growth
import IntermittentField.Exponents.Conventions.Real
import IntermittentField.Exponents.Joining.Main.Limit
import IntermittentField.Genealogy.Descent.Average
import AnomalousScaling.TwoLevel.Window.Objects
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Inviscid.Limit.Dict

/-!
# One block mixes

Proposition 11.8 of *The intermittent field* (08-exponents.tex:394–423). The order window is common
to the viscous estimate and the inviscid structure functions.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Filter Topology
open scoped ENNReal

namespace IntermittentField

/-- Proposition 11.8 (one block mixes), (11.34). One data-dependent `c > 0` works across
admissible block choices. On the proposition's order window and for `γ ≤ γmix ≤ γB`, the projected
cell moment at `ν = 0`, to the power `1/p`, is bounded below by
`c (γ h)^{1/2} 𝒮⁰_p(N − (j₀ + 1) h)^{1/p}`. The shifted-depth certificate follows from the
block geometry and the lower bound on `N`. -/
theorem block_mixes (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ (J₁ : ℕ) (c : ℝ), 0 < c ∧
    ∀ J j₀ j₁ : ℕ, J₁ ≤ J → 1 ≤ J → 2 * J + 2 ≤ j₀ → ∀ (hj : j₁ = j₀ + J + 1),
    ∃ crg γB γmix : ℝ, 0 < crg ∧ crg ≤ 1 ∧ 0 < γmix ∧ γmix ≤ γB ∧ γB ≤ 1 / 256 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      let h := blockLength κ γ
      let pstar : ℝ := crg * (γ * h) ^ (-(1 / 2 : ℝ))
      4 ≤ pstar ∧ (γ ≤ γmix →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p ∈ Set.Icc 2 pstar,
      ∀ e v e' : Vec d, Book.Ch02.vecNorm e = 1 → Book.Ch02.vecNorm v = 1 →
        Book.Ch02.vecNorm e' = 1 →
      ∀ (N : ℤ) (hN : ((j₁ : ℤ) + 1) * h + 2 ≤ N),
        have hN' : 2 ≤ N - ((j₀ : ℤ) + 1) * h := by
          have hh : 0 ≤ h := Int.ceil_nonneg
            (mul_nonneg (by linarith [hκ.1]) (abs_nonneg _))
          have h01 : (j₀ : ℤ) + 1 ≤ (j₁ : ℤ) + 1 := by omega
          have hprod := mul_le_mul_of_nonneg_right h01 hh
          omega
        let F : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦
          ENNReal.ofReal (cellAvg (cellIndex d (-N) (-2)) fun y ↦
            |vecDot v (matVecMul (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω) e)| ^ p)
        let D := N - ((j₀ : ℤ) + 1) * h
        AEMeasurable F M.P.toMeasure ∧ (∫⁻ ω, F ω ∂M.P.toMeasure) < ⊤ ∧
          AEMeasurable (fun ω ↦ ENNReal.ofReal (cellAvg (cellIndex d (-D) (-2)) fun y ↦
            Book.Ch02.vecNorm (matVecMul (matTranspose
              (inviscidCellMatrix 0 (latticePt (-D) y) (-D) ω)) e') ^ p)) M.P.toMeasure ∧
          0 < inviscidStructureFn M e' p D hN' ∧ inviscidStructureFn M e' p D hN' < ⊤ ∧
          ENNReal.ofReal (c * (γ * h) ^ (1 / 2 : ℝ)) *
              inviscidStructureFn M e' p D hN' ^ (1 / p) ≤
            (∫⁻ ω, F ω ∂M.P.toMeasure) ^ (1 / p)) := by
  let : NeZero d := ⟨by omega⟩
  let cbar := Real.sqrt (Real.log 3 / (16 * ((d : ℝ) + 2)))
  have hd₀ : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_neZero d
  have hcbar : 0 < cbar := Real.sqrt_pos.2 (div_pos (Real.log_pos (by norm_num)) (by positivity))
  obtain ⟨J₁, HV⟩ := incrate_block_viscous d hd cstar hcstar κ hκ
  obtain ⟨γP, hγP, HP⟩ := incrate_tendsto_projection d hd cstar hcstar
  obtain ⟨γL, hγL, HL⟩ := exconv_limit d hd cstar hcstar
  obtain ⟨γK, hγK, HK⟩ := incrate_vectors d hd cstar hcstar
  obtain ⟨γC, hγC, HC⟩ := exconv_tendsto_cell d hd cstar hcstar
  obtain ⟨γG, cg, _, hγG, hcg, _, HG⟩ := exconv_log_inviscidStructureFn_sub_le d hd cstar hcstar κ hκ
  obtain ⟨γE, hγE, HE⟩ := inviscidStructureFn_eq d hd cstar hcstar
  refine ⟨J₁, cbar / Real.sqrt d, div_pos hcbar (Real.sqrt_pos.2 hd₀), ?_⟩
  intro J j₀ j₁ hJ hJ₀ hj₀ hj₁
  obtain ⟨cv, γV, hcv, hcv₁, hγV, hγVmax, HV⟩ := HV J j₀ j₁ hJ hJ₀ hj₀ hj₁
  let crg := min cv cg
  have hcrg : 0 < crg := lt_min hcv hcg
  obtain ⟨γT, hγT, _, HT⟩ := exconv_blockLength_threshold hκ.1 1
    (c := (crg / 4) ^ 2) (by positivity)
  let γB := min γV (min γP (min γL (min γK (min γC (min γG (min γE γT))))))
  have hγB : 0 < γB := lt_min hγV (lt_min hγP (lt_min hγL (lt_min hγK (lt_min hγC (lt_min hγG (lt_min hγE hγT))))))
  refine ⟨crg, γB, γB, hcrg, (min_le_left _ _).trans hcv₁, hγB, le_rfl,
    (min_le_left _ _).trans hγVmax, ?_⟩
  intro γ hγ hγle h pstar
  have hsmall := hγle
  simp only [γB, le_min_iff] at hsmall
  obtain ⟨hV, hP, hL, hK, hC, hG, hE, hT⟩ := hsmall
  obtain ⟨hh, hγh⟩ := HT γ hγ hT
  have hγh₀ : 0 < γ * (h : ℝ) := mul_pos hγ (by change 0 < (blockLength κ γ : ℝ); linarith)
  refine ⟨?_, ?_⟩
  · have H := Real.sqrt_le_sqrt hγh
    rw [Real.sqrt_sq (show 0 ≤ crg / 4 by positivity)] at H
    dsimp only [pstar]
    rw [Real.rpow_neg hγh₀.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
      le_div_iff₀ (Real.sqrt_pos.2 hγh₀)]
    linarith
  intro _ M hM hR p hp e v e' he hv he' N hN hD F D
  have hn : 2 ≤ N := by
    have := mul_nonneg (show 0 ≤ (j₁ : ℤ) + 1 by positivity)
      (show 0 ≤ h by exact_mod_cast (show (0 : ℝ) ≤ h by linarith))
    omega
  obtain ⟨hFm, hFfin, hFconv⟩ := HP γ hγ hP M hM hR e v he hv p hp.1 N hn
  have hp₀ : 0 < p := by linarith [hp.1]
  have hpv : p ≤ cv * (γ * h) ^ (-(1 / 2 : ℝ)) :=
    hp.2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hγh₀.le _))
  have hpg : p ≤ cg * (γ * h) ^ (-(1 / 2 : ℝ)) :=
    hp.2.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hγh₀.le _))
  have hS := (HG γ hγ hG).2 M hM hR e' he' p hp.1 hpg D hD
  have hYm : AEMeasurable (fun ω ↦ ENNReal.ofReal (cellAvg (cellIndex d (-D) (-2)) fun y ↦
      vecNorm (matVecMul (matTranspose (inviscidCellMatrix 0 (latticePt (-D) y) (-D) ω)) e') ^ p))
      M.P.toMeasure := by
    refine (gndesc_aemeasurable_cellAvg (finite_cellIndex d _ _) fun y ↦ ?_).ennreal_ofReal
    have hsub : cube (latticePt (-D) y) (-D) ⊆ cube (0 : Vec d) 0 :=
      (TwoLevel.latticePt_zero (-D)) ▸
        (gndesc_cell_subset (x := 0) (by omega : -D + 2 ≤ (0 : ℤ))
          (by simpa only [sub_zero, zero_sub] using y.2)).2
    exact ((HC γ hγ hC M hM hR e' he' p (by linarith [hp.1]) 0 (-D) y hsub).1.pow_const _)
  refine ⟨hFm, hFfin, hYm, hS.1, hS.2.1, ?_⟩
  let L' := -((j₀ : ℤ) + 1) * h
  have hL' : -N + 2 ≤ L' := by
    change 2 ≤ N - ((j₀ : ℤ) + 1) * h at hD
    dsimp only [L']
    rw [neg_mul]
    linarith only [hD]
  let B : Filter {v : ℝ // 0 < v} := comap Subtype.val (𝓝[>] 0)
  have : B.NeBot := ivlim_neBot
  have hdiff : L' - -N = D := by dsimp [L', D]; ring
  have hSf := HL γ hγ hL M hM hR v hv p hp.1 L' (-N) hL'
  simp only [hdiff] at hSf
  let c₀ := cbar * Real.sqrt (γ * h)
  have hlim : ENNReal.ofReal c₀ * inviscidStructureFn M v p D hD ^ (1 / p) ≤
      (∫⁻ ω, F ω ∂M.P.toMeasure) ^ (1 / p) := by
    apply le_of_tendsto_of_tendsto
      (ENNReal.Tendsto.const_mul ((ENNReal.continuous_rpow_const.tendsto _).comp hSf) (Or.inr ENNReal.ofReal_ne_top))
      (((ENNReal.continuous_rpow_const.tendsto _).comp hFconv))
    filter_upwards [exjmain_eventually_molecular γ cstar (-N + 2) (r := 1) one_pos] with ν hmol
    let Mν : ABKModel d := { M with nu := ν.1, nu_pos := ν.2 }
    exact (HV γ hγ hV).2 Mν hM hR p ⟨hp.1, hpv⟩ e v he hv N hN hmol
  have hsV := (HK γ hγ hK M hM hR e' e v he' he hv p hp.1 D hD).1.1
  have hvs : ENNReal.ofReal ((d : ℝ) ^ (-p / 2)) * inviscidStructureFn M e' p D hD ≤
      inviscidStructureFn M v p D hD := by
    have hvEq := (HE γ hγ hE M hM hR v hv p hp.1 0 (-D) (by omega)).1
    simp only [show (0 : ℤ) - -D = D by ring] at hvEq
    exact hsV.trans_eq hvEq
  have hpow := ENNReal.rpow_le_rpow hvs (show 0 ≤ 1 / p by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hd₀.le _) (by positivity),
    ← Real.rpow_mul hd₀.le, show (-p / 2) * (1 / p) = -(1 / 2 : ℝ) by field_simp,
    Real.rpow_neg hd₀.le, ← Real.sqrt_eq_rpow] at hpow
  refine (le_trans ?_ hlim)
  have H := mul_le_mul_right hpow (ENNReal.ofReal c₀)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (show 0 ≤ c₀ by positivity)] at H
  have hc_eq : c₀ * (Real.sqrt d)⁻¹ = (cbar / Real.sqrt d) * (γ * h) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, div_eq_mul_inv]
    dsimp [c₀]
    ring
  simpa only [hc_eq] using H

end IntermittentField
