module

public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Model.Core.Model
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import Algsuperdiff.Section3.Probability.TwoTermOrlicz
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import AnomalousScaling.Prelim.HomogModel.ErrorBounds
import AnomalousScaling.Prelim.HomogModel.Ellipticity
import AnomalousScaling.Prelim.HomogModel.ResponseTail

/-! # Common constants for the rotated estimates of AZ Lemma 5.2(a)–(c) -/

public section

open MeasureTheory Homogenization Homogenization.IndependentSums
open Algsuperdiff.Section3 Cutoff
open scoped ENNReal

namespace AnomalousScaling.Readout

/-- The probabilistic clauses of AZ Lemma 5.2 share one smallness threshold
and one constant for the moment range, both moment bounds and the tail scales.
The two moments use the nonnegative integral. -/
theorem exists_homogenization_rotCube (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C Chom γ₀ : ℝ, 1 ≤ C ∧ 8 ≤ Chom ∧ γ₀ ∈ Set.Ioc 0 (1 / 4) ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
      (∀ m : ℤ,
        |sigmaBar M m - Real.sqrt (M.nu ^ 2 + cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (m : ℝ)))| ≤
          C * Real.sqrt γ * |Real.log γ| * sigmaBar M m) ∧
      (∀ l' l : ℤ, l' ≤ l →
        1 / 2 * sigmaBar M l' ≤ sigmaBar M l ∧
        sigmaBar M l ≤ 2 * (3 : ℝ) ^ (γ * ((l : ℝ) - l')) * sigmaBar M l' ∧
        (sigmaBar M l)⁻¹ * (3 : ℝ) ^ (γ * (l : ℝ)) ≤
          3 / 2 * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ) ∧
      ∀ (m : ℤ) (R : Mat d), R ∈ Matrix.orthogonalGroup (Fin d) ℝ → ∀ x : Vec d,
        (∀ s ∈ Set.Icc (8 * γ) 1,
          let E := fun ω ↦ homogErrorS s R x m (coeffField M.nu m ω).toFun (sigmaBar M m)
          (∃ Y Z : ShellSeq d → ℝ, Measurable Y ∧ Measurable Z ∧
            (∀ᵐ ω ∂M.P.toMeasure, E ω ≤ Y ω + Z ω) ∧
            IsBigOWith M.P.toMeasure (gammaSigma 2) Y (C * s⁻¹ * Real.sqrt γ) ∧
            IsBigOWith M.P.toMeasure (gammaSigma (1 / 2)) Z (Real.exp (-1 / (C * γ)))) ∧
          ∀ q ∈ Set.Icc 1 (C * γ)⁻¹,
            ∫⁻ ω, ENNReal.ofReal (E ω) ^ q ∂M.P.toMeasure ≤
              ENNReal.ofReal (C * s⁻¹ * Real.sqrt (q * γ)) ^ q) ∧
        (∀ t ∈ Set.Icc γ 1, ∀ q ∈ Set.Icc 1 (C * γ)⁻¹,
          ∫⁻ ω, (⨆ L : {L : ℤ // m - 1 ≤ L},
            ENNReal.ofReal (sigmaBar M (m - 1) *
              (lowerEllipticity t (.finite 2) R x m (coeffField M.nu L ω).toFun)⁻¹)) ^ q
            ∂M.P.toMeasure ≤ ENNReal.ofReal C ^ q) ∧
        ∀ ε ∈ Set.Ioc 0 (1 / 2), γ ≤ ε / C →
          ∃ Y Z : ShellSeq d → ℝ, Measurable Y ∧ Measurable Z ∧
            (∀ᵐ ω ∂M.P.toMeasure, ∀ L : ℤ, (L : ℝ) ≤ (m : ℝ) - Chom * |Real.log ε| →
              coarseJ (rotCube R x m) (coeffField M.nu L ω).toFun (sigmaBar M L) ≤ Y ω + Z ω) ∧
            IsBigOWith M.P.toMeasure (gammaSigma 1) Y (C * ε * γ) ∧
            IsBigOWith M.P.toMeasure (gammaSigma (1 / 4)) Z (C * ε * Real.exp (-1 / (C * γ))) := by
  obtain ⟨Cd, hCd, hdiff⟩ := Prelim.effectiveDiffusivity_comparisons d
  obtain ⟨gd, hgd, hdiff⟩ := hdiff cstar hcstar
  obtain ⟨Ce, ge, hCe, hge, herror⟩ := Prelim.homogErrorS_tail_and_moment d cstar hcstar
  obtain ⟨Cl, gl, hCl, hgl, hell⟩ := Prelim.homog_lowerEllipticity_sup_moment d cstar hcstar
  obtain ⟨Cr, Ch, gr, hCr, hCh, hgr, hresp⟩ := Prelim.homog_coarseJ_sup_tail d cstar hcstar
  let C := max (Cd * cstar⁻¹ ^ 2) (max Ce (max Cl Cr))
  let G := min (Cd⁻¹ ^ 10 * cstar ^ 10) (min gd (min ge (min gl gr)))
  have hC : 1 ≤ C := hCe.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hCeC : Ce ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hClC : Cl ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCrC : Cr ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hG₀ : 0 < G :=
    lt_min (by positivity) (lt_min hgd.1 (lt_min hge.1 (lt_min hgl.1 hgr.1)))
  have hGd : G ≤ gd := (min_le_right _ _).trans (min_le_left _ _)
  have hGe : G ≤ ge := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hGl : G ≤ gl := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hGr : G ≤ gr := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨C, Ch, G, hC, hCh, ⟨hG₀, hGd.trans hgd.2⟩, ?_⟩
  intro γ M hM hrot hγ
  have hγ₀ : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hmono {A : ℝ} (hA : 1 ≤ A) (hAC : A ≤ C) :
      (C * γ)⁻¹ ≤ (A * γ)⁻¹ :=
    inv_anti₀ (mul_pos (zero_lt_one.trans_le hA) hγ₀) (mul_le_mul_of_nonneg_right hAC hγ₀.le)
  have hexp {A : ℝ} (hA : 1 ≤ A) (hAC : A ≤ C) :
      Real.exp (-1 / (A * γ)) ≤ Real.exp (-1 / (C * γ)) := by
    simp only [neg_div, one_div]
    exact Real.exp_le_exp.mpr (neg_le_neg (hmono hA hAC))
  refine ⟨?_, (hdiff γ M hM).2 (hγ.trans hGd), ?_⟩
  · intro m
    exact ((hdiff γ M hM).1 (hγ.trans (min_le_left _ _)) m).trans
      (by
        have hσ := (Annealed.sigmaBar M m).2
        have hdC : Cd * cstar⁻¹ ^ 2 ≤ C := le_max_left _ _
        change Cd * cstar⁻¹ ^ 2 * Real.sqrt γ * |Real.log γ| * (Annealed.sigmaBar M m : ℝ) ≤
          C * Real.sqrt γ * |Real.log γ| * (Annealed.sigmaBar M m : ℝ)
        gcongr)
  intro m R hR x
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    have hs₀ : 0 < s := (mul_pos (by norm_num) hγ₀).trans_le hs.1
    obtain ⟨⟨Y, Z, hY, hZ, he, hYt, hZt⟩, hmoment⟩ :=
      herror γ M hM hrot (hγ.trans hGe) m s hs R hR x
    refine ⟨⟨Y, Z, hY, hZ, he, hYt.mono_scale ?_, hZt.mono_scale (hexp hCe hCeC)⟩, ?_⟩
    · gcongr
    · intro q hq
      refine (hmoment q hq.1 (hq.2.trans (hmono hCe hCeC))).trans (ENNReal.rpow_le_rpow ?_ (by linarith [hq.1]))
      exact ENNReal.ofReal_le_ofReal (by gcongr)
  · intro t ht q hq
    refine (hell γ M hM hrot (hγ.trans hGl) m t ht q hq.1
      (hq.2.trans (hmono hCl hClC)) R hR x).trans ?_
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hClC) (zero_le_one.trans hq.1)
  · intro ε hε hγε
    have hγr : γ ≤ ε / Cr := hγε.trans (by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (zero_lt_one.trans_le hCr) hCrC) hε.1.le)
    obtain ⟨Y, Z, hY, hZ, he, hYt, hZt⟩ :=
      hresp γ M hM hrot (hγ.trans hGr) m ε hε hγr R hR x
    refine ⟨Y, Z, hY, hZ, he, hYt.mono_scale ?_, hZt.mono_scale ?_⟩
    · gcongr
      exact hε.1.le
    · exact mul_le_mul (mul_le_mul_of_nonneg_right hCrC hε.1.le)
        (hexp hCr hCrC) (Real.exp_pos _).le (mul_nonneg (zero_le_one.trans hC) hε.1.le)

end AnomalousScaling.Readout
