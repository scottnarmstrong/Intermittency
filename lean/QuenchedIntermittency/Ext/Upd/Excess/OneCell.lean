module

public import QuenchedIntermittency.Frozen.Defs.annulusError
public import QuenchedIntermittency.Frozen.Defs.IsBoundedShell
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import IntermittentField.Exponents.Second.Det
import QuenchedIntermittency.Ext.Upd.Excess.BadScalesLaw
import QuenchedIntermittency.Ext.Upd.Excess.CellGradient
import QuenchedIntermittency.Ext.Upd.Excess.CellMoments
import QuenchedIntermittency.Ext.Upd.Excess.CellOscillation
import QuenchedIntermittency.Ext.Upd.Excess.CellSolution
import QuenchedIntermittency.Ext.Upd.Excess.CoefficientBounds
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.Root.Defs.Sigma
import AnomalousScaling.Root.ExpA.Far
import IntermittentField.Exponents.Second.Step

/-! # The bounded-shell gradient of one cell

Lemma 10.7 on the original shell law. The gradient, moments, bad-scale tail
and annular coefficient bounds use the same witnesses and intensity range.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.GoodEvents Algsuperdiff.Section4.Provider.Regularity
open AnomalousScaling AnomalousScaling.Root IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

private theorem cellCentre_geometry {d : ℕ} {n m : ℤ} (hnm : n + 4 ≤ m)
    {y : Fin d → ℤ} (hy : y ∈ cellIndex d n (m - 2)) :
    let z := latticePt n y
    z ∈ cube 0 m ∧ cube z (m - 1) ⊆ cube 0 m := by
  intro z
  have hdesc := mem_descendantsAtScale_of_cellIndex (by omega : n ≤ m - 2) hy
  have hnc : cube z n ⊆ cube (0 : Vec d) (m - 2) := by
    rw [cube_zero_eq, ← show openCubeSet (⟨n, y⟩ : TriadicCube d) = cube z n from
      openCubeSet_eq_cube _]
    exact openCubeSet_subset_of_mem_descendantsAtScale (show n ≤ m - 2 by omega) hdesc
  have hsmall : z ∈ cube 0 (m - 2) := hnc <| mem_cube_iff_norm_sub_lt.mpr (by simp; positivity)
  have hz : z ∈ cube 0 m := TwoLevel.chainA_cube_subset 0 (by omega) hsmall
  refine ⟨hz, ?_⟩
  intro x hx
  have hz' := mem_cube_iff_norm_sub_lt.mp hsmall
  have hx' := mem_cube_iff_norm_sub_lt.mp hx
  rw [sub_zero] at hz'
  apply mem_cube_iff_norm_sub_lt.mpr
  rw [sub_zero, ← sub_add_cancel x z]
  refine (norm_add_le _ _).trans_lt ((add_lt_add hx' hz').trans_le ?_)
  rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)]
  have hp := zpow_pos (show (0 : ℝ) < 3 by norm_num) m
  norm_num
  linarith only [hp]

/-- All of Lemma 10.7, with the quantifier order and cell witnesses. -/
theorem bounded_shell_one_cell_estimate (d : ℕ) (hd : 2 ≤ d) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ Cd : ℝ, 0 < Cd ∧ ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∃ (Mstar C₂ Cstar' cstar' : ℝ) (Cq : ℝ → ℝ),
      0 < Mstar ∧ 0 < C₂ ∧ 0 < Cstar' ∧ 0 < cstar' ∧
    ∀ M0 : ℝ, 0 < M0 → ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        (∀ᵐ ω ∂M.P.toMeasure, IsBoundedShell (ω 0) M0) →
      ∀ (n m : ℤ), n + 4 ≤ m → ∀ y : Fin d → ℤ, y ∈ cellIndex d n (m - 2) →
      ∃ (Z : (ℤ → ShellField d) → ℝ) (B : (ℤ → ShellField d) → ℕ)
        (ε : ℤ → (ℤ → ShellField d) → ℝ),
        Measurable Z ∧ Measurable B ∧ (∀ j, Measurable (ε j)) ∧
        (∀ ω, 1 ≤ Z ω ∧ 1 ≤ B ω ∧ (B ω : ℤ) ≤ m - n - 1 ∧ ∀ j, 0 ≤ ε j ω) ∧
        (∀ᵐ ω ∂M.P.toMeasure,
          Book.Ch02.vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω)
              (Pi.single (⟨0, by omega⟩ : Fin d) 1)) ≤
            Cd * Z ω * Real.exp (Cd * B ω + Cd * ∑ j ∈ Finset.Icc (n + 2) (m - 1), ε j ω)) ∧
        (∀ q : ℝ, 1 ≤ q → ∫⁻ ω, ENNReal.ofReal (Z ω ^ q) ∂M.P.toMeasure ≤ ENNReal.ofReal (Cq q)) ∧
        (∀ θ : ℝ, Cstar' * γ ≤ θ → θ ≤ 1 →
          M.P.toMeasure {ω | θ * ((m - n - 2 : ℤ) : ℝ) ≤ (B ω : ℝ) - 1} ≤
            ENNReal.ofReal (6 * Real.exp (-(cstar' * θ * ((m - n - 2 : ℤ) : ℝ) / (2 * γ))))) ∧
        ∀ j ∈ Finset.Icc (n + 2) (m - 1), ∀ᵐ ω ∂M.P.toMeasure,
          ENNReal.ofReal (ε j ω) ≤ min (ENNReal.ofReal Mstar)
            (ENNReal.ofReal (C₂ * (1 + M0) * Real.sqrt γ) + ENNReal.ofReal C₂ *
              ∑' i : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(1 / 64 : ℝ) * i)) *
                annulusError M (j - i) (latticePt n y) ω) := by
  classical
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C, K, δ, hC, hK, hδ, hosc⟩ := ae_oneCell_oscillation d
  obtain ⟨L, hL, hgrad⟩ := qAnnB_cellGradient_le_oscillation d
  let R : ℝ := (1 / 2) * Real.sqrt (d : ℝ)
  let Cd := max C (L * R)
  have hCd : 0 < Cd := hC.trans_le (le_max_left _ _)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  refine ⟨Cd, hCd, ?_⟩
  intro cstar hcstar
  obtain ⟨Cstar', cstar', gB, hCstar', hcstar', hgB, hbad⟩ := badScales_shellLaw d cstar hcstar.1 δ hδ
  obtain ⟨Ccap, D, gE, hCcap, hD, hgE, hcoef⟩ := stepOneEpsJ_boundedShell d hcstar.1 δ hδ
  obtain ⟨Cq, gZ, hgZ, hmom⟩ := qAnnB_cellPrefactor_moments d hd hcstar.1
  obtain ⟨gO, hgO, hosc⟩ := hosc cstar hcstar.1
  obtain ⟨_, gσ, _, hgσ, hσ⟩ := sigmaBar_root_bounds d hcstar.1
  refine ⟨K * (Ccap * stepOneEp δ), K * D, Cstar', cstar', Cq,
    mul_pos hK (mul_pos hCcap (stepOneEp_mem_Ioc hδ).1), mul_pos hK hD, hCstar', hcstar', ?_⟩
  intro M0 hM0
  refine ⟨min gB (min gE (min gZ (min gO gσ))),
    lt_min hgB (lt_min hgE (lt_min hgZ (lt_min hgO hgσ))), ?_⟩
  intro γ _ hγ M hM hrot hbound n m hnm y hy
  obtain ⟨hg₁, hg₂⟩ := le_min_iff.mp hγ
  obtain ⟨hg₂, hg₃⟩ := le_min_iff.mp hg₂
  obtain ⟨hg₃, hg₄⟩ := le_min_iff.mp hg₃
  obtain ⟨hg₄, hg₅⟩ := le_min_iff.mp hg₄
  let z := latticePt n y
  obtain ⟨hz, hwindow⟩ := cellCentre_geometry hnm hy
  have hn₂ : n + 2 ≤ m := by omega
  have hwide : cube z (n + 2) ⊆ cube 0 m :=
    (TwoLevel.chainA_cube_subset z (by omega)).trans hwindow
  obtain ⟨B, hBm, hBcut, hB, htail⟩ := hbad γ hg₁ M hM n m hnm z
  let P (i : ℤ) (ω : ℤ → ShellField d) := 1 + homogErrorS (1 / 32) 1 z i
    (fun p ↦ coeffField M.nu m ω p - rootCutoffShift M.nu 1 z i m ω) (sigmaBar M i)
  let Z (ω : ℤ → ShellField d) := P n ω * P (n + 2) ω ^ 2
  obtain ⟨hZm, hZ, hmoment⟩ := hmom γ M hM hrot hg₃ z n m hn₂
  let f : Cutoff.CutoffSample d → (ℤ → ShellField d) := Subtype.val
  have hf : MeasurableEmbedding f :=
    MeasurableEmbedding.subtype_coe (Cutoff.measurableSet_lowerTailGoodSet d)
  have hval : MeasurePreserving f (Cutoff.cutoffSampleLaw M).toMeasure M.P.toMeasure :=
    ⟨hf.measurable, Cutoff.map_cutoffSampleLaw_val M⟩
  let e (j : ℤ) (ω : Cutoff.CutoffSample d) := K * (stepOneEpsJ M j z δ ω).toReal
  let ε (j : ℤ) := Function.extend f (e j) (fun _ ↦ 0)
  have he (j : ℤ) (ω : Cutoff.CutoffSample d) : ε j (f ω) = e j ω :=
    hf.injective.extend_apply _ _ _
  have hem (j : ℤ) : Measurable (ε j) := by
    refine hf.measurable_extend (Measurable.const_mul (Measurable.ennreal_toReal ?_) _) measurable_const
    unfold stepOneEpsJ
    exact ((measurable_fluxCorrectedErrorObservableSup M j _).comp
      (Cutoff.measurable_translateCutoffSample z)).indicator (measurableSet_goodEventAt M _ j z _ _)
  have he0 (j : ℤ) (ω : ℤ → ShellField d) : 0 ≤ ε j ω := by
    by_cases hω : ω ∈ Set.range f
    · obtain ⟨v, rfl⟩ := hω
      rw [he]
      exact mul_nonneg hK.le ENNReal.toReal_nonneg
    · rw [show ε j ω = 0 from Function.extend_apply' _ _ _ (by simpa only [Set.mem_range] using hω)]
  refine ⟨Z, B, ε, hZm, hBm, hem, fun ω ↦ ⟨hZ ω, (hB ω).1, (hB ω).2, fun j ↦ he0 j ω⟩,
    ?_, hmoment, htail, ?_⟩
  · rw [← hval.map_eq, hf.ae_map_iff]
    let ξ : Vec d := Pi.single (⟨0, by omega⟩ : Fin d) 1
    have hξ : Book.Ch02.vecNorm ξ = 1 := extwo_vecNorm_single _
    have hsig := (hσ M hM.2.1 (hM.1 ▸ hg₅) n (n + 2) (by omega)).2.2.1
    have hγ' := M.shellPrefix.gamma_le_quarter
    have hpow : (3 : ℝ) ^ (M.gamma * (((n + 2 : ℤ) : ℝ) - n)) ≤ 3 := by
      calc
        _ ≤ (3 : ℝ) ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          push_cast
          linarith only [hγ']
        _ = 3 := Real.rpow_one _
    have hsig' : sigmaBar M (n + 2) ≤ 6 * sigmaBar M n := by
      have h := hsig.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (by norm_num)) (Annealed.sigmaBar M n).2.le)
      change 2 * sigmaBar M (n + 2) ≤ 4 * 3 * sigmaBar M n at h
      linarith only [h]
    have hsol := hval.quasiMeasurePreserving.ae (ae_bounded_affineCellSolution M m ξ)
    filter_upwards [hsol, hosc M hM.2.1 (hM.1 ▸ hg₄) n m hnm z hz hwindow] with ω hu ho
    obtain ⟨u, hweak, hgradU, hsup⟩ := hu
    have hO := ho u hweak R hR (by simpa only [hξ, mul_one, R] using hsup)
    rw [← hBcut ω] at hO
    have hsum : (∑ j ∈ Finset.Icc (n + 2) (m - 1), e j ω) =
        ∑ j ∈ Finset.Icc (n + 2) (m - 1), ε j (f ω) :=
      Finset.sum_congr rfl fun j _ ↦ (he j ω).symm
    change cubeOscillation (cube z (n + 2)) (n + 2) u.toFun ≤
      Real.exp (C * (B (f ω) : ℝ) + C * ∑ j ∈ Finset.Icc (n + 2) (m - 1), e j ω) * R at hO
    rw [hsum] at hO
    have hG := hgrad M (f ω) ξ z n m hwide hsig'
      _ _ (rootCutoffShift_isSkew M.nu 1 z n m (f ω))
      (rootCutoffShift_isSkew M.nu 1 z (n + 2) m (f ω)) u hweak hgradU
    have hZ0 := zero_le_one.trans (hZ (f ω))
    have hG' := hG.trans (mul_le_mul_of_nonneg_left hO (mul_nonneg hL.le hZ0))
    refine hG'.trans ?_
    have hExp : C * (B (f ω) : ℝ) + C * ∑ j ∈ Finset.Icc (n + 2) (m - 1), ε j (f ω) ≤
        Cd * (B (f ω) : ℝ) + Cd * ∑ j ∈ Finset.Icc (n + 2) (m - 1), ε j (f ω) :=
      add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Finset.sum_nonneg fun j _ ↦ he0 j _))
    change L * Z (f ω) * (Real.exp _ * R) ≤ Cd * Z (f ω) * Real.exp _
    calc
      _ = L * R * Z (f ω) * Real.exp _ := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) hZ0)
        (Real.exp_le_exp.mpr hExp) (Real.exp_nonneg _) (mul_nonneg hCd.le hZ0)
  · intro j _
    rw [← hval.map_eq, hf.ae_map_iff]
    filter_upwards [hcoef M hM.2.1 (hM.1 ▸ hg₂) M0 hM0 hbound j z] with ω hω
    rw [he]
    change ENNReal.ofReal (K * (stepOneEpsJ M j z δ ω).toReal) ≤ _
    rw [ENNReal.ofReal_mul hK.le]
    have hb := ENNReal.ofReal_toReal_le.trans hω
    refine le_min ?_ ?_
    · rw [ENNReal.ofReal_mul hK.le]
      exact mul_le_mul_right (hb.trans (min_le_left _ _)) _
    · have hp := mul_le_mul_right (hb.trans (min_le_right _ _)) (ENNReal.ofReal K)
      rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (q := D) hK.le,
        ← ENNReal.ofReal_mul (q := D * (1 + M0) * Real.sqrt M.gamma) hK.le,
        hM.1, show K * (D * (1 + M0) * Real.sqrt γ) =
          K * D * (1 + M0) * Real.sqrt γ by ring] at hp
      exact hp

end QuenchedIntermittency
