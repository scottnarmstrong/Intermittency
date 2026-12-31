module

public import AnomalousScaling.Proof.Recurrence.Observations
public import AnomalousScaling.Frozen.Defs.blockFresh
import AnomalousScaling.Proof.Recurrence.FreshFamily
import AnomalousScaling.Proof.Recurrence.Parameters
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Root.Defs.Expansion
import AnomalousScaling.Weighted.Sigma.Independence

/-! # The fresh contribution to Proposition 4.1 -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Proof

variable {d : ℕ} {n L' L m : ℤ}

private theorem continuous_transposeObservation (x : Vec d) :
    Continuous (fun Q : Mat d ↦ matVecMul (matTranspose Q) x) := by
  unfold matVecMul matTranspose
  fun_prop

/-- The child averaging cube meets the domain and side-length conditions of the fresh-field
estimate, and the fresh matrix on it is the factor of the residue block. -/
theorem recurrence_blockFresh_geometry (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) (g : ℕ) (hg : m - L = (g : ℤ)) :
    let Q := sideCube (latticePt n i.1.1) ((3 : ℝ) ^ (L - 2))
    ∃ hQ : MeasurableSet Q ∧ Q ⊆ cube (latticePt n 0) m ∧ 0 < volume Q,
      (3 : ℝ) ^ (L - 2) ≤ (3 : ℝ) ^ (m - (g : ℤ)) ∧ Q ⊆ cube (latticePt n 0) (m - 2) ∧
        freshMatrix M (latticePt n 0) m g Q hQ = blockFresh M hs i := by
  obtain ⟨heq, hsub⟩ := recurrence_child_freshCube hs i
  have hQ : MeasurableSet (sideCube (latticePt n i.1.1) ((3 : ℝ) ^ (L - 2))) ∧
      sideCube (latticePt n i.1.1) ((3 : ℝ) ^ (L - 2)) ⊆ cube (latticePt n 0) m ∧
      0 < volume (sideCube (latticePt n i.1.1) ((3 : ℝ) ^ (L - 2))) := by
    rw [heq]
    exact ⟨measurableSet_cube _ _, hsub.trans (cube_sub_two_subset _ _), volume_cube_pos _ _⟩
  refine ⟨hQ, zpow_le_zpow_right₀ (by norm_num) (by omega), heq.symm ▸ hsub, ?_⟩
  exact recurrence_freshMatrix_eq_blockFresh M hs i g (by rw [hg, Int.toNat_natCast]) heq hQ

/-- The child observation is local. -/
theorem recurrence_measurable_obsChild (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (e' : Vec d) (i : pairIndex d n L' L m)
    (h : let _ := neZero_of_model M; Measurable[sigmaLE M L (cube (latticePt n i.1.1) L)]
      (fun ω (y : {y : Fin d → ℤ // y - i.1.1 ∈ cellIndex d n (L - 2)}) ↦
        cellMatrix M.nu_pos (by omega : n + 2 ≤ L) y.2 ω))
    (y : pairCells d n L' i.1) :
    Measurable[sigmaLE M L (cube (latticePt n i.1.1) L)] (obsChild M hs e' y) := by
  let y' : {w : Fin d → ℤ // w - i.1.1 ∈ cellIndex d n (L - 2)} :=
    ⟨y.1, recurrence_childOffset_mem hs i y⟩
  exact (continuous_transposeObservation e').measurable.comp ((measurable_pi_apply y').comp h)

/-- Step 2 of Proposition 4.1, from the fixed-direction multiplier and independence in §3. -/
theorem recurrence_fresh_block_of_pos (M : ABKModel d) {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 256) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M)
    {e e' : Vec d} (he : vecNorm e = 1) (he' : vecNorm e' = 1)
    {p : ℝ} (hp : 0 < p) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (hS : let _ := neZero_of_model M; structureFunction M n e e' p L < ⊤)
    (hT : ∀ i, Measurable[sigmaIoc M L m] (blockFresh M hs i))
    (hlocal : let _ := neZero_of_model M; ∀ i : pairIndex d n L' L m,
      Measurable[sigmaLE M L (cube (latticePt n i.1.1) L)]
        (fun ω (y : {y : Fin d → ℤ // y - i.1.1 ∈ cellIndex d n (L - 2)}) ↦
          cellMatrix M.nu_pos (by omega : n + 2 ≤ L) y.2 ω))
    (hind : ∀ i, Indep (MeasurableSpace.comap (blockFresh M hs i) inferInstance)
      (sigmaLE M L Set.univ) M.P.toMeasure)
    {mult ε : ℝ} (hεmult : ε < mult)
    (hfix : ∀ (i : pairIndex d n L' L m) (x : Vec d),
      |(∫ ω, vecNorm (matVecMul (matTranspose (1 + blockFresh M hs i ω)) x) ^ p ∂M.P.toMeasure) -
        mult * vecNorm x ^ p| ≤ ε * vecNorm x ^ p) :
    let _ := neZero_of_model M
    let ζ (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) (ω : ℤ → ShellField d) :=
      matVecMul (matTranspose (1 + blockFresh M hs i ω)) (obsChild M hs e' y ω)
    (∀ i y, Integrable (fun ω ↦ vecNorm (ζ i y ω) ^ p) M.P.toMeasure) ∧
    |(∫ ω, pairCellAvg (fun i y ↦ vecNorm (ζ i y ω) ^ p) ∂M.P.toMeasure) -
        mult * (structureFunction M n e e' p L).toReal| ≤
      ε * (structureFunction M n e e' p L).toReal := by
  let : NeZero d := neZero_of_model M
  have hchild := recurrence_child_moments_of_pos M hγ hcstar hM hR he he' hp hs hS
  have hX (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) :
      Measurable[sigmaLE M L Set.univ] (obsChild M hs e' y) :=
    (recurrence_measurable_obsChild M hs e' i (hlocal i) y).mono
      (Weighted.wtSigmaLE_mono M le_rfl (Set.subset_univ _)) le_rfl
  exact recurrence_fresh_family M hp hs (fun _ y ↦ obsChild M hs e' y)
    hX hchild.1 hT hind hchild.2 hεmult hfix

theorem recurrence_fresh_block (M : ABKModel d) {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 256) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M)
    {e e' : Vec d} (he : vecNorm e = 1) (he' : vecNorm e' = 1)
    {p : ℝ} (hp : 2 ≤ p) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (hS : let _ := neZero_of_model M; structureFunction M n e e' p L < ⊤)
    (hT : ∀ i, Measurable[sigmaIoc M L m] (blockFresh M hs i))
    (hlocal : let _ := neZero_of_model M; ∀ i : pairIndex d n L' L m,
      Measurable[sigmaLE M L (cube (latticePt n i.1.1) L)]
        (fun ω (y : {y : Fin d → ℤ // y - i.1.1 ∈ cellIndex d n (L - 2)}) ↦
          cellMatrix M.nu_pos (by omega : n + 2 ≤ L) y.2 ω))
    (hind : ∀ i, Indep (MeasurableSpace.comap (blockFresh M hs i) inferInstance)
      (sigmaLE M L Set.univ) M.P.toMeasure)
    {mult ε : ℝ} (hεmult : ε < mult)
    (hfix : ∀ (i : pairIndex d n L' L m) (x : Vec d),
      |(∫ ω, vecNorm (matVecMul (matTranspose (1 + blockFresh M hs i ω)) x) ^ p ∂M.P.toMeasure) -
        mult * vecNorm x ^ p| ≤ ε * vecNorm x ^ p) :
    let _ := neZero_of_model M
    let ζ (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) (ω : ℤ → ShellField d) :=
      matVecMul (matTranspose (1 + blockFresh M hs i ω)) (obsChild M hs e' y ω)
    (∀ i y, Integrable (fun ω ↦ vecNorm (ζ i y ω) ^ p) M.P.toMeasure) ∧
    |(∫ ω, pairCellAvg (fun i y ↦ vecNorm (ζ i y ω) ^ p) ∂M.P.toMeasure) -
        mult * (structureFunction M n e e' p L).toReal| ≤
      ε * (structureFunction M n e e' p L).toReal := by
  exact recurrence_fresh_block_of_pos M hγ hcstar hM hR he he' (zero_lt_two.trans_le hp)
    hs hS hT hlocal hind hεmult hfix

end AnomalousScaling.Proof
