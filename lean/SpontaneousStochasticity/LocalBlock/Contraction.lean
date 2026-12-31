module

public import SpontaneousStochasticity.Interfaces.Localblock
import SpontaneousStochasticity.LocalBlock.BlockPointwise
import SpontaneousStochasticity.LocalBlock.BudgetAlgebra
import SpontaneousStochasticity.LocalBlock.ErrorBudget
import SpontaneousStochasticity.LocalBlock.BoundaryAverage
import SpontaneousStochasticity.LocalBlock.BadParentAverage
import SpontaneousStochasticity.LocalBlock.MainMatrixMoment
import SpontaneousStochasticity.LocalBlock.MatrixAverageBound
import SpontaneousStochasticity.LocalBlock.ParentFailure
import SpontaneousStochasticity.LocalBlock.ReferenceGeometry
import SpontaneousStochasticity.LocalBlock.ScoreFourPieces
import SpontaneousStochasticity.LocalBlock.AverageBound
import SpontaneousStochasticity.LocalBlock.BlockParameters
import SpontaneousStochasticity.LocalBlock.Choices
import SpontaneousStochasticity.LocalBlock.RemainingErrors
import SpontaneousStochasticity.LocalBlock.UpperEventScore
import SpontaneousStochasticity.Composite.ScalarComparison
import SpontaneousStochasticity.Dirmean.CellPotential
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli

/-! # The local pairing contraction across a block -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Interfaces.Localblock Interfaces.Dirmean Interfaces.Contract Pairing
open scoped ENNReal Matrix.Norms.L2Operator

/-- The signed local block contraction at sections/05-contraction.tex:386–393.
The estimates for the lower shells used by this proof are proved. -/
theorem localBlockStmt_cond : localBlockStmt := by
  classical
  intro d cstar hcstar hd
  let : NeZero d := ⟨by omega⟩
  intro Creg K1 cH hreg _hEnergy K
  have hCreg₁ : 1 ≤ Creg := by
    obtain ⟨_, _, _, _, _, h, _⟩ := hreg
    exact h
  have hCreg : 0 < Creg := zero_lt_one.trans_le hCreg₁
  obtain ⟨Cψ, hCψ, hψAll⟩ := Dirmean.dirichletMatrixMeanPotentials.1 d hd
  obtain ⟨gP, C', A, C, D, Cb, ε, hgP, _, hC', hA, hC, hD, hCb, hε, HP⟩ :=
    localBlock_blockPointwise d hd cstar Creg Cψ hcstar hCψ hreg
  obtain ⟨α, A₀, B₀, hα, hA₀, hB₀, HM⟩ := localBlock_mainMatrixMoment d hd cstar Creg Cψ hcstar hCψ hreg
  obtain ⟨gσ, hgσ, _, Hσ⟩ := Composite.cutoff_effectiveDiffusivity_comparison d cstar hcstar
  let cbar := min 1 (Real.log 2 / Real.log 3 / Creg)
  have hcbar : 0 < cbar := by dsimp only [cbar]; positivity
  let C₂ := max 1 (2 * C' ^ 2)
  let C₁ := (5 / 3) * C' ^ 2 * (3 : ℝ) ^ d
  have hC₁ : 0 < C₁ := by dsimp only [C₁]; positivity
  refine ⟨cbar, C₂, hcbar, min_le_left _ _, le_max_left _ _, ?_⟩
  intro c1 hc1 hc1K
  obtain ⟨k, hkmin, k1, hk1, hMatErr⟩ := localBlock_chooseMatrixErrors d (by omega)
    α (C₁ * A₀) (C₁ * B₀) hα (by positivity) (by positivity) (max 2 (dirichletCellMinScale d))
  have hk : 2 ≤ k := (le_max_left _ _).trans hkmin
  have hk' : dirichletCellMinScale d ≤ k := (le_max_right _ _).trans hkmin
  let E₁ := A * (3 : ℝ) ^ ((d : ℝ) / 2 * (k : ℝ))
  have hE₁ : 0 < E₁ := by dsimp only [E₁]; positivity
  obtain ⟨k2, hk2, δ₀, hδ₀, hδ₀₁, HE⟩ := localBlock_chooseGoodErrors d k k1 C E₁ D hC hE₁ hD
  let δ := min δ₀ (ε / 2)
  have hδ : 0 < δ := lt_min hδ₀ (half_pos hε)
  have hδ₁ : δ ≤ 1 := (min_le_left _ _).trans hδ₀₁
  have hδ₂ : δ + δ ≤ ε := by have := min_le_right δ₀ (ε / 2); linarith only [this]
  obtain ⟨gC, hgC, hgC32, hβcap, hgC₁, Hcap⟩ :=
    localBlock_parameterCaps hCreg hc1 (hc1K.trans (min_le_left _ _)) hδ k k1 k2
  obtain ⟨gU, _, CU, cU, hgU, _, _, hCU, hcU, HU⟩ :=
    localBlock_upperEventScore d hd cstar δ hcstar hδ hδ₁ k k1 k2 (by omega) (by omega) hk2
  obtain ⟨gM, CM, cM, hgM, _, hCM, hcM, HMat⟩ := HM k hk' δ hδ
  let sN := (k + k1 + k2).toNat
  let Ccount : ℕ := ((3 : ℕ) ^ (k1 + 1).toNat) ^ d
  obtain ⟨gB, CB, cB, hgB, _, hCB, hcB, HT⟩ :=
    localBlock_parentGood_tail d cstar Creg δ hcstar hreg hδ k hk sN Ccount
  let cLo := min cM (cB * (3 / 4))
  let CLo := C₁ * CM + Cb * CB ^ (3 / 4 : ℝ)
  let CGeo := Cb * (2 * d * (3 : ℝ) ^ (d - 1) + 4)
  have hcLo : 0 < cLo := by dsimp only [cLo]; positivity
  obtain ⟨gE, hgE, _, HR⟩ := localBlock_chooseRemainingErrors c1 CU CLo CGeo cU cLo hc1
    hCU.le (by dsimp only [CLo]; positivity) (by dsimp only [CGeo]; positivity) hcU hcLo (k + k1 + k2 + 4)
  let g := min gC (min (min gP gσ) (min (min gU gM) (min gB gE)))
  have hg : 0 < g := lt_min hgC (lt_min (lt_min hgP hgσ) (lt_min (lt_min hgU hgM) (lt_min hgB hgE)))
  have hgC' : g ≤ gC := min_le_left _ _
  have hβcap' : Creg * Real.sqrt g + g ≤ 1 / 4 :=
    (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hgC') hCreg.le) hgC').trans hβcap
  refine ⟨g, hg, hgC'.trans hgC32, hβcap',
    (mul_le_mul_of_nonneg_left hgC' (by norm_num)).trans hgC₁, ?_⟩
  intro γ hγ hsmall P hP ν m _hm
  let h := Blocks.blockWidth c1 γ
  have hhP : γ ≤ gP := hsmall.trans (min_le_of_right_le (min_le_of_left_le (min_le_left _ _)))
  have hhσ : γ ≤ gσ := hsmall.trans (min_le_of_right_le (min_le_of_left_le (min_le_right _ _)))
  have hhU : γ ≤ gU := hsmall.trans (min_le_of_right_le (min_le_of_right_le
    (min_le_of_left_le (min_le_left _ _))))
  have hhM : γ ≤ gM := hsmall.trans (min_le_of_right_le (min_le_of_right_le
    (min_le_of_left_le (min_le_right _ _))))
  have hhB : γ ≤ gB := hsmall.trans (min_le_of_right_le (min_le_of_right_le
    (min_le_of_right_le (min_le_left _ _))))
  have hhE : γ ≤ gE := hsmall.trans (min_le_of_right_le (min_le_of_right_le
    (min_le_of_right_le (min_le_right _ _))))
  obtain ⟨hh, hhcap, hβγ, hsmallE, hscale⟩ := Hcap γ hγ (hsmall.trans hgC')
  have hh₀ : 0 ≤ h := by omega
  have hcast : ((h.toNat : ℕ) : ℤ) = h := Int.toNat_of_nonneg hh₀
  obtain ⟨ht₀, ht⟩ := Hσ γ hγ hhσ P hP m ν h.toNat
  rw [hcast] at ht₀ ht
  rw [← Int.cast_natCast, hcast] at ht
  let n1 := m + k + k1
  let n2 := n1 + k2
  let β := Creg * Real.sqrt γ
  have hβ : 0 < β := mul_pos hCreg (Real.sqrt_pos.mpr hγ)
  have hβ₁ : β ≤ 1 / 4 := (le_add_of_nonneg_right hγ.le).trans hβγ
  have hβ' : β < 1 / 2 := hβ₁.trans_lt (by norm_num)
  let ρ := localPairingFourthMoment hP Creg m ν
  obtain ⟨M, hM⟩ := localBlock_exists_odd_triadic_ratio (k1 + 1) (by omega)
  obtain ⟨N, hN⟩ := localBlock_exists_odd_triadic_ratio (h - k - k1) (by omega)
  obtain ⟨ψ, hψ⟩ := (hψAll m k hk').1
  let L := (3 : ℝ) ^ (m + h)
  let b := (3 : ℝ) ^ (m + k - 1)
  let S := localBlock_parentGrid d N
  let T := localBlock_assignedGroups d M N b L
  let z (a : Fin d → ℤ) : Vec d := (3 : ℝ) ^ n1 • fun i => (a i : ℝ)
  let y (a : Fin d → ℤ) : Vec d := b • fun i => (a i : ℝ)
  let Z (a : Fin d → ℤ) := localBlock_groupCenters M b L a
  let Z₀ := (localBlock_parentGrid d M).image y
  let s := effectiveDiffusivity P hP m ν
  let Y (a : Fin d → ℤ) := localBlock_scoreAverage hP Creg m ν (localBlock_groupNeighbors m k (Z a))
  let G (a : Fin d → ℤ) := localBlock_parentGood hP ν Creg δ 40 m k hk n2 (z a) (Z a)
  let G₀ := localBlock_parentGood hP ν Creg δ 40 m k hk n2 0 Z₀
  let J := (localBlock_childGood hP ν Creg δ 40 m k hk 0).indicator
    (localBlock_cellMatrix m k ν s Cψ ψ hψ)
  let X (a : Fin d → ℤ) := localBlock_physicalMatrixAverage (Z a) J
  let E₂ := C * (3 : ℝ) ^ ((d : ℝ) / 2 * (k : ℝ)) *
    ((3 : ℝ) ^ (-k2) + (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((k1 + k2 : ℤ) : ℝ)) *
      (δ + (3 : ℝ) ^ (-(h : ℝ) / 2)) + δ)
  let Rg := Cb * (3 : ℝ) ^ (n1 - m - h) + D * (E₁ * E₂ + E₂ ^ 2)
  let Bu := CU * Real.exp (-cU / γ)
  let Geo := (3 : ℝ) ^ (k + k1 + k2 + 4 - h)
  let BOut := Cb * (2 * d * (3 : ℝ) ^ (d - 1)) * (3 : ℝ) ^ (n1 - m - h)
  let BBad := Cb * (CB ^ (3 / 4 : ℝ) * Real.exp (-(cB * (3 / 4)) / Real.sqrt γ) + 3 * Geo)
  let BMat := C₁ * (A₀ * (3 : ℝ) ^ (-α * (k : ℝ)) +
    B₀ * (3 : ℝ) ^ ((d : ℝ) * (k : ℝ)) * (3 : ℝ) ^ (-(d : ℝ) / 2 * ((k1 : ℝ) - 3)) +
    CM * Real.exp (-cM / Real.sqrt γ))
  let Csen := C₁ * (3 : ℝ) ^ (-(d : ℤ))
  obtain ⟨href, hcard, hZlat, _, _⟩ :=
    localBlock_referenceGeometry (d := d) m h k k1 k2 (by omega) (by omega) hk2 M N hM hN
  obtain ⟨E, hEraw, hParentTop, hFineTop, _, hUpper⟩ := HU hγ hhU hP ν Creg m h hh hhcap
    hβ.le hβ₁ (by linarith only [hβγ]) hscale (S.image z) (fun x hx => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      exact (href a ha).1)
  have hE : MeasurableSet E := Shell.restrictionSigma_le_ambient _ _ _ hEraw
  have hFull : ∀ᵐ ω ∂P.toMeasure, ω ∈ OmegaReg d γ :=
    (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet γ)).2 (Model.omegaReg_measure_eq_one P hP)
  let f₀ (ω : ShellSequence d) := Cb * ((S.card : ℝ)⁻¹ * ∑ a ∈ T \ S, Y a ω)
  let f₁ (ω : ShellSequence d) := Cb * ((S.card : ℝ)⁻¹ * ∑ a ∈ S, (G a)ᶜ.indicator (Y a) ω)
  let f₂ (ω : ShellSequence d) := C₁ * ((S.card : ℝ)⁻¹ * ∑ a ∈ S, matrixOperatorNorm (X a ω))
  let f₃ (ω : ShellSequence d) := Rg * ((S.card : ℝ)⁻¹ * ∑ a ∈ S, Y a ω)
  have hpoint : ∀ᵐ ω ∂P.toMeasure, ω ∈ E →
      (localPairingRandomScore hP Creg (m + h) ν 0 ω).toReal ≤ f₀ ω + f₁ ω + f₂ ω + f₃ ω := by
    filter_upwards [hFull, HP hγ hhP hP ν m] with ω hr hp
    intro he
    exact hp hr h k k1 k2 hk hk1 hk2 hh δ M N hM hN ψ hψ hβ hβγ hδ.le hδ₁ hscale ht₀ ht
      ((add_le_add le_rfl hsmallE).trans hδ₂)
      (fun a ha => hParentTop ω he (z a) (Finset.mem_image_of_mem z ha))
      (fun a ha => (hFineTop ω he a ha).trans (by linarith only [hδ₁]))
  have hOut : eLpNorm (E.indicator f₀) 4 P.toMeasure ≤ ENNReal.ofReal BOut * ρ := by
    have hh := localBlock_assignedGroups_exteriorFraction_le (d := d) (M := M) (b := b) (L := L)
      (m := m) (h := h) (n1 := n1) (by
        rw [show m + h - n1 = h - k - k1 by dsimp only [n1]; omega]
        exact hN)
    have h := localBlock_boundaryAverage_le hP Creg hβ.le hβ' m ν (T \ S)
      (fun a => localBlock_groupNeighbors m k (Z a)) S.card hh
    refine (localBlock_indicator_scaled_le P.toMeasure E hE _ Cb hCb.le _ h).trans_eq ?_
    dsimp only [BOut]
    rw [← mul_assoc, ← ENNReal.ofReal_mul hCb.le]
    congr 2
    ring
  have hBad : eLpNorm (E.indicator f₁) 4 P.toMeasure ≤ ENNReal.ofReal BBad * ρ := by
    have hT := HT hγ hhB hP ν m 0 Z₀ (by
      have hh : (Z₀.card : ℝ) ≤ (Ccount : ℝ) := by
        have hpow : (3 : ℝ) ^ (k1 + 1).toNat = (3 : ℝ) ^ (k1 + 1) := by
          calc
            _ = (3 : ℝ) ^ (((k1 + 1).toNat : ℕ) : ℤ) := (zpow_natCast _ _).symm
            _ = _ := by rw [Int.toNat_of_nonneg (by omega : 0 ≤ k1 + 1)]
        dsimp only [Ccount]
        rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, hpow]
        exact hcard
      exact_mod_cast hh) hZlat
    have hsn : (sN : ℤ) = k + k1 + k2 := Int.toNat_of_nonneg (by omega)
    have hn₂ : m + (sN : ℤ) = n2 := by
      rw [hsn]
      dsimp only [n2, n1]
      omega
    rw [hn₂] at hT
    have htail : P.toMeasure.real G₀ᶜ ≤ CB * Real.exp (-cB / Real.sqrt γ) := hT
    exact localBlock_badParentAverage hd hP ν Creg δ hCreg.le hβ' m h k k1 k2 hk' hk hk1 hk2
      (by omega) M N hM hN E hE Cb CB cB hCb.le hCB.le htail
  have hMat : eLpNorm (E.indicator f₂) 4 P.toMeasure ≤
      ENNReal.ofReal (Csen * cutoffSensitivity P hP m ν) + ENNReal.ofReal BMat * ρ := by
    have h := HMat hγ hhM hP ν m k1 hk1 hβ₁ ψ hψ M hM
    let x := (3 : ℝ) ^ (-(d : ℤ)) * cutoffSensitivity P hP m ν
    let yerr := A₀ * (3 : ℝ) ^ (-α * (k : ℝ)) +
      B₀ * (3 : ℝ) ^ ((d : ℝ) * (k : ℝ)) * (3 : ℝ) ^ (-(d : ℝ) / 2 * ((k1 : ℝ) - 3)) +
      CM * Real.exp (-cM / Real.sqrt γ)
    have hRef : eLpNorm (fun ω => matrixOperatorNorm (localBlock_physicalMatrixAverage Z₀ J ω))
        4 P.toMeasure ≤ ENNReal.ofReal x + ENNReal.ofReal yerr * ρ := by
      have he (ω : ShellSequence d) := localBlock_physicalMatrixAverage_image b (by dsimp only [b]; positivity)
        (localBlock_parentGrid d M) J ω
      have heq : (fun ω => matrixOperatorNorm (localBlock_physicalMatrixAverage Z₀ J ω)) =
          (fun ω => matrixOperatorNorm (((localBlock_parentGrid d M).card : ℝ)⁻¹ •
            ∑ a ∈ localBlock_parentGrid d M, J (ShellField.translateSequence (y a) ω))) := by
        funext ω
        exact congrArg matrixOperatorNorm (he ω)
      rw [heq]
      exact h
    have hJ : Measurable J :=
      (localBlock_truncatedCellMatrix_measurable hP ν Creg δ 40 hCreg.le
        (hβ'.trans (by norm_num)) m k hk Cψ ψ hψ).mono (Shell.restrictionSigma_le_ambient _ _) le_rfl
    have hm := localBlock_matrixAverageBound hP J hJ S Z₀ z Z (fun a ha => (href a ha).2)
      E hE C₁ x yerr hC₁.le ρ hRef
    change _ ≤ ENNReal.ofReal (Csen * cutoffSensitivity P hP m ν) + ENNReal.ofReal BMat * ρ
    rw [show Csen * cutoffSensitivity P hP m ν = C₁ * x by dsimp only [Csen, x]; rw [mul_assoc]]
    exact hm
  have hGood : eLpNorm (E.indicator f₃) 4 P.toMeasure ≤ ENNReal.ofReal Rg * ρ :=
    localBlock_indicator_scaled_le P.toMeasure E hE _ Rg (by dsimp only [Rg, E₂, E₁]; positivity) ρ
      (localBlock_averageBound_le P.toMeasure S Y ρ fun a _ =>
        localBlock_scoreAverage_eLpNorm hP Creg hβ.le hβ' m ν (localBlock_groupNeighbors m k (Z a)))
  have hScore := localBlock_scoreFourPieces hP Creg hβ.le hβ' (m + h) ν E hE f₀ f₁ f₂ f₃
    (ENNReal.ofReal Bu * ρ) (ENNReal.ofReal BOut * ρ) (ENNReal.ofReal BBad * ρ)
    (ENNReal.ofReal (Csen * cutoffSensitivity P hP m ν) + ENNReal.ofReal BMat * ρ)
    (ENNReal.ofReal Rg * ρ) hUpper hpoint hOut hBad hMat hGood
  have hE₂err : D * (E₁ * E₂ + E₂ ^ 2) ≤ 1 / 16 := by
    let E₀ := C * (3 : ℝ) ^ ((d : ℝ) / 2 * (k : ℝ)) *
      ((3 : ℝ) ^ (-k2) + (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((k1 + k2 : ℤ) : ℝ)) *
        (δ₀ + (3 : ℝ) ^ (-(h : ℝ) / 2)) + δ₀)
    have hE₀ : D * (E₁ * E₀ + E₀ ^ 2) ≤ 1 / 16 :=
      HE ((3 : ℝ) ^ (-(h : ℝ) / 2)) (by positivity) (hsmallE.trans (min_le_left _ _))
    have hE₂' : E₂ ≤ E₀ := by
      dsimp only [E₂, E₀]
      gcongr <;> exact min_le_left δ₀ (ε / 2)
    have h₂ : 0 ≤ E₂ := by dsimp only [E₂]; positivity
    exact (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hE₂' hE₁.le)
      (pow_le_pow_left₀ h₂ hE₂' 2)) hD.le).trans hE₀
  have hGeo : (3 : ℝ) ^ (n1 - m - h) ≤ Geo := by
    dsimp only [Geo, n1]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hExpM : Real.exp (-cM / Real.sqrt γ) ≤ Real.exp (-cLo / Real.sqrt γ) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)
  have hExpB : Real.exp (-(cB * (3 / 4)) / Real.sqrt γ) ≤ Real.exp (-cLo / Real.sqrt γ) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)
  have hBudget : Bu + BOut + BBad + BMat + Rg ≤ 1 / 4 := by
    have hh' := HR γ hγ hhE
    change Bu + CLo * Real.exp (-cLo / Real.sqrt γ) + CGeo * Geo ≤ 1 / 8 at hh'
    have hm : C₁ * (A₀ * (3 : ℝ) ^ (-α * (k : ℝ))) +
        C₁ * (B₀ * (3 : ℝ) ^ ((d : ℝ) * (k : ℝ)) * (3 : ℝ) ^ (-(d : ℝ) / 2 * ((k1 : ℝ) - 3))) ≤
        1 / 16 := by
      simpa only [mul_assoc] using hMatErr
    dsimp only [CLo, CGeo] at hh'
    dsimp only [BOut, BBad, BMat, Rg]
    exact localBlock_combineErrors _ _ _ _ _ _ _ _ _ _ _ _ _ _ hCb.le hC₁.le
      (by positivity) hCM.le (by positivity) hGeo hExpB hExpM hm hE₂err hh'
  have hsens : 0 ≤ cutoffSensitivity P hP m ν := by
    unfold cutoffSensitivity
    exact div_nonneg (mul_nonneg ν.2.le (abs_nonneg _)) (effectiveDiffusivity P hP m ν).2.le
  have hCsen : Csen ≤ C₂ := by
    have hh : (3 : ℝ) ^ d * (3 : ℝ) ^ (-(d : ℤ)) = 1 := by rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
    calc
      _ = (5 / 3) * C' ^ 2 := by dsimp only [Csen, C₁]; rw [mul_assoc, hh, mul_one]
      _ ≤ 2 * C' ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
      _ ≤ _ := le_max_right _ _
  have hρ : ρ < ⊤ := localPairingFourthMoment_lt_top hP Creg hβ.le hβ' m ν
  have hρeq : localPairingFourthMoment hP Creg m ν = ENNReal.ofReal ρ.toReal :=
    (ENNReal.ofReal_toReal hρ.ne).symm
  change _ ≤ ENNReal.ofReal (C₂ * cutoffSensitivity P hP m ν) +
    (1 / 4 : ℝ≥0∞) * localPairingFourthMoment hP Creg m ν
  rw [← ENNReal.ofReal_toReal hρ.ne] at hScore
  rw [hρeq]
  exact hScore.trans (localBlock_finishBudget _ _ _ _ _ _ _ _ _ hsens ENNReal.toReal_nonneg
    (zero_le_one.trans (le_max_left _ _)) (by dsimp only [Csen]; positivity)
    (by dsimp only [Bu]; positivity) (by dsimp only [BOut]; positivity)
    (by dsimp only [BBad]; positivity) (by dsimp only [BMat]; positivity)
    (by dsimp only [Rg, E₁, E₂]; positivity) hCsen hBudget)

end SpontaneousStochasticity.LocalBlock
