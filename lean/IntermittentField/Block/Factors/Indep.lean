module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.pairIndex
public import AnomalousScaling.Frozen.neZero_of_model
public import IntermittentField.Block.Objects.Basic
public import IntermittentField.Frozen.Defs.cubeMatrix
import AnomalousScaling.Frozen.block_independence
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Proof.Recurrence.Sampling
import IntermittentField.Block.Factors.Scales
import IntermittentField.Block.Objects.Measurable
import IntermittentField.Block.Objects.Scales

/-! # Independence of the factors from the lower cube matrices (Theorem 4.3(1))

`sections/03-block.tex:70` (Step 1): `block_independence` gives independence of the fresh matrix
(resp. the lagged factor) from `𝓕_{≤L}` (resp. `𝓕_{≤L'}`), and the cube matrices of the children
(resp. grandchildren) are `𝓕_{≤L}`- (resp. `𝓕_{≤L'}`-) measurable by locality.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

/-- Theorem 4.3(1): `T_z` and `P_i` are independent of the cube matrices of the cubes below.
No constant `C` occurs: only `γ₀` is needed (for the block length to be positive). -/
theorem bkfac_indep (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ Hstar : ℝ, 1 ≤ Hstar ∧ ∃ J₁ : ℕ, ∀ J j₀ j₁ : ℕ, J₁ ≤ J → 1 ≤ J → 2 * J + 2 ≤ j₀ →
    j₁ = j₀ + J + 1 → ∃ γ₀ : ℝ, 0 < γ₀ ∧
    ∀ R : ℝ, 0 ≤ R → ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → Hstar * (1 + R) ≤ blockLength κ γ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    haveI := neZero_of_model M
    ∀ nflat : ℤ, molecularRatio M.nu γ cstar (nflat + 2) ≤ R →
    ∀ m : ℤ, nflat + 2 + j₁ * blockLength κ γ ≤ m →
      let h := blockLength κ γ
      let L := m - h
      let L' := L - j₀ * h
      ∀ i ∈ pairIndex d nflat L' L m,
        IndepFun (bkobjT M m L (latticePt nflat i.1))
          (fun ω (c : {c : ℤ × (Fin d → ℤ) // nflat ≤ c.1 ∧
              cube (latticePt c.1 c.2) c.1 ⊆ cube (latticePt nflat i.1) (L - 2)}) ↦
            cubeMatrix M.nu_pos L (latticePt nflat i.1) (cube (latticePt c.1.1 c.1.2) c.1.1) ω)
          M.P.toMeasure ∧
        IndepFun (bkobjP M m L L' (latticePt nflat i.1, latticePt nflat i.2))
          (fun ω (c : {c : ℤ × (Fin d → ℤ) // nflat ≤ c.1 ∧
              cube (latticePt c.1 c.2) c.1 ⊆ cube (latticePt nflat i.2) (L' - 2)}) ↦
            cubeMatrix M.nu_pos L' (latticePt nflat i.2) (cube (latticePt c.1.1 c.1.2) c.1.1) ω)
          M.P.toMeasure := by
  obtain ⟨J₁, hJ⟩ := block_independence d hd cstar hcstar κ hκ
  refine ⟨1, le_rfl, J₁, fun J j₀ j₁ hJ₁ _ hj₀ hj₁ ↦ ?_⟩
  obtain ⟨γ₂, hγ₂, hγ₂1, hth⟩ := bkfac_threshold hκ.1 one_pos
  refine ⟨min γ₂ (1 / 256), lt_min hγ₂ (by norm_num),
    fun R _ γ hγ hγle _ M hM hrot nflat _ m hm ↦ ?_⟩
  have hγM : M.gamma = γ := hM.1
  subst hγM
  obtain ⟨hh, -⟩ := hth M.gamma hγ (hγle.trans (min_le_left _ _))
  obtain ⟨r, b, hb, hmr, hL, hL'⟩ := bkobj_residue (j₀ := j₀) hh hm
  have hs := bkfac_scale_le hh.le (by omega : j₀ + 1 ≤ j₁) hm
  intro h L L' i hi
  have := neZero_of_model M
  have hind := (hJ J j₀ j₁ hJ₁ hj₀ hj₁).1 M.gamma hγ (hγle.trans (min_le_right _ _)) M hM hrot
    nflat r b hb m L L' hmr hL hL' hs ⟨i, hi⟩
  have hT : bkobjT M m L (latticePt nflat i.1) = blockFresh M hs ⟨i, hi⟩ :=
    bkobj_eq_blockFresh M hs ⟨i, hi⟩
  have hP : bkobjP M m L L' (latticePt nflat i.1, latticePt nflat i.2) =
      laggedFactor M hs ⟨i, hi⟩ := bkobj_eq_laggedFactor M hs ⟨i, hi⟩
  rw [hT, hP]
  refine ⟨AnomalousScaling.Proof.recurrence_indepFun_sigmaLE
      (U := cube (latticePt nflat i.1) L) hind.2.2.2.2.1 ?_,
    AnomalousScaling.Proof.recurrence_indepFun_sigmaLE
      (U := cube (latticePt nflat i.2) L') hind.2.2.2.2.2 ?_⟩
  · let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M L (cube (latticePt nflat i.1) L)
    refine Measurable.of_eval fun c ↦ ?_
    exact bkobj_measurable_cubeMatrix_sigmaLE M L _ (measurableSet_cube _ _)
      (c.2.2.trans (cube_sub_two_subset _ _))
  · let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M L' (cube (latticePt nflat i.2) L')
    refine Measurable.of_eval fun c ↦ ?_
    exact bkobj_measurable_cubeMatrix_sigmaLE M L' _ (measurableSet_cube _ _)
      (c.2.2.trans (cube_sub_two_subset _ _))

end IntermittentField
