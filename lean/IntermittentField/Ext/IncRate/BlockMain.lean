module

public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.laggedFactor
public import AnomalousScaling.Frozen.Defs.obsGrand
public import AnomalousScaling.Frozen.Defs.pairCellAvg
public import AnomalousScaling.Frozen.Defs.tau
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import IntermittentField.Ext.IncRate.TwoLayer
import IntermittentField.Genealogy.Descent.Average
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Proof.Recurrence.BlockMeasurable
import AnomalousScaling.Ext.Range.Block
import AnomalousScaling.Block.Block.Shells
import AnomalousScaling.Fresh.Cov.CubeMoments
import AnomalousScaling.Fresh.Vector.Moments
import AnomalousScaling.Frozen.fresh_field
import AnomalousScaling.Proof.Recurrence.Observations
import AnomalousScaling.Proof.Recurrence.Parameters

/-!
# The main term in a viscous block

Apply the two-layer estimate on every pair and cell of the block.
Source: *The intermittent field*, 08-exponents.tex:403–414.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Block AnomalousScaling.Proof
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ}

private theorem incrate_symmetric_entry_moments (M : ABKModel d) {T : (ℤ → ShellField d) → Mat d}
    (hT : AEMeasurable T M.P.toMeasure)
    (hneg : Measure.map (fun ω ↦ -T ω) M.P.toMeasure = Measure.map T M.P.toMeasure)
    {B : ℝ} (hB : 0 ≤ B)
    (hψ : SubGaussian.psi2Norm (fun ω ↦ matrixOperatorNorm (T ω)) M.P.toMeasure ≤ ENNReal.ofReal B) (i j : Fin d) :
    MemLp (fun ω ↦ T ω i j) 2 M.P.toMeasure ∧ (∫ ω, T ω i j ∂M.P.toMeasure) = 0 := by
  let Tm := hT.mk T
  have hm : Measurable Tm := hT.measurable_mk
  have he := hT.ae_eq_mk
  have hψm : SubGaussian.psi2Norm (fun ω ↦ matrixOperatorNorm (Tm ω)) M.P.toMeasure ≤ ENNReal.ofReal B := by
    rwa [← SubGaussian.psi2Norm_congr_ae (he.mono fun ω h ↦ congrArg matrixOperatorNorm h)]
  let f (A : Mat d) : ℝ := A i j
  have hf : Measurable f := Matrix.measurable_apply
  have h2 : MemLp (fun ω ↦ Tm ω i j) 2 M.P.toMeasure := (memLp_entry_and_integral_sq_le_of_psi2Norm_le (A := Tm) i j (hf.comp hm) hB hψm).1
  refine ⟨MemLp.ae_eq (he.mono fun ω h ↦ (congrArg f h).symm) h2, ?_⟩
  have hmap := congrArg (fun μ ↦ ∫ A, f A ∂μ) hneg
  rw [integral_map (φ := fun ω ↦ -T ω) hT.neg hf.aestronglyMeasurable, integral_map hT hf.aestronglyMeasurable] at hmap
  change (∫ ω, -(T ω i j) ∂M.P.toMeasure) = ∫ ω, T ω i j ∂M.P.toMeasure at hmap
  rw [integral_neg] at hmap
  linarith

/-- The expected weighted square of the main term in (11.35), with its
coefficient supplied by the fresh clock and the entrywise covariance error. -/
theorem incrate_block_main (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ {n L' L m : ℤ} (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m),
      L' < L → L < m → m - L' ≤ J₀ * blockLength κ γ →
    ∀ e v : Vec d, vecNorm e = 1 →
    ∀ {a : ℝ}, 0 ≤ a →
      let τ := tau M.nu γ cstar L (m - L).toNat
      τ ≤ 1 → a ≤ τ / ((d : ℝ) + 2) - (d : ℝ) ^ 2 * (C * γ) →
      ENNReal.ofReal a * (∫⁻ ω, ENNReal.ofReal (pairCellAvg fun _ y ↦
        vecNorm (obsGrand M hs v y ω) ^ p) ∂M.P.toMeasure) ≤
          ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦
            vecNorm (obsGrand M hs v y ω) ^ (p - 2) *
              vecDot (obsGrand M hs v y ω) (matVecMul (laggedFactor M hs i ω) e) ^ 2) ∂M.P.toMeasure := by
  obtain ⟨J₁, H⟩ := fresh_field d hd cstar hcstar κ hκ
  refine ⟨J₁, fun J j J₀ hJ hj hJ₀ ↦ ?_⟩
  obtain ⟨C, c₀, hC, hc₀, hc₁, HC⟩ := H J j J₀ hJ hj hJ₀
  refine ⟨C, c₀, hC, hc₀, hc₁, fun c hc hcc ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, hγ₀max, HF⟩ := HC c hc hcc
  refine ⟨γ₀, hγ₀, hγ₀max, ?_⟩
  intro γ p hr M hM hR n L' L m hs hL' hL hspan e v he a ha τ hτ haτ
  have hγ := hr.1
  have hp := hr.2.2.1
  let : NeZero d := neZero_of_model M
  let : MeasurableSpace.CountablyGenerated (Mat d) :=
    inferInstanceAs (MeasurableSpace.CountablyGenerated (Fin d → Fin d → ℝ))
  have hτ₀ : 0 ≤ τ := recurrence_tau_nonneg _ _ _ hγ hcstar.1 L _
  let I := pairIndex d n L' L m
  let η (i : I) (y : pairCells d n L' i.1) := obsGrand M hs v y
  let f (i : I) (y : pairCells d n L' i.1) (ω : ℤ → ShellField d) := vecNorm (η i y ω) ^ p
  let g (i : I) (y : pairCells d n L' i.1) (ω : ℤ → ShellField d) :=
    vecNorm (η i y ω) ^ (p - 2) * vecDot (η i y ω) (matVecMul (laggedFactor M hs i ω) e) ^ 2
  have hη (i : I) (y : pairCells d n L' i.1) : AEMeasurable (η i y) M.P.toMeasure :=
    recurrence_aemeasurable_transposeMul (recurrence_measurable_grandCell M hs y).aemeasurable aemeasurable_const
  have hf (i : I) (y : pairCells d n L' i.1) : AEMeasurable (f i y) M.P.toMeasure :=
    (Fresh.Vector.continuous_euclideanVecNorm.measurable.comp_aemeasurable (hη i y)).pow_const _
  have hg (i : I) (y : pairCells d n L' i.1) : AEMeasurable (g i y) M.P.toMeasure := by
    have hPm := recurrence_aemeasurable_sigmaIoc (block_factors_indep_past M hs i).2.1
    have hdote : Continuous (fun z : Vec d × Mat d ↦ vecDot z.1 (matVecMul z.2 e)) := by
      unfold vecDot matVecMul
      fun_prop
    exact ((Fresh.Vector.continuous_euclideanVecNorm.measurable.comp_aemeasurable
      (hη i y)).pow_const _).mul ((hdote.measurable.comp_aemeasurable ((hη i y).prodMk hPm)).pow_const _)
  have hfg (i : I) (y : pairCells d n L' i.1) :
      ENNReal.ofReal a * (∫⁻ ω, ENNReal.ofReal (f i y ω) ∂M.P.toMeasure) ≤
        ∫⁻ ω, ENNReal.ofReal (g i y ω) ∂M.P.toMeasure := by
    let T := blockFresh M hs i
    let T' := freshMatrix M (latticePt n i.1.1) L (L - L').toNat (cube (latticePt n i.1.2) (L' - 2))
      (subcube_subset_cube (by omega) hs.2.1 i.2.2)
    obtain ⟨hEq, hSub⟩ := recurrence_child_freshCube hs i
    have hgap : m - ((m - L).toNat : ℤ) = L := by omega
    let x := latticePt n i.1.1
    let s : ℝ := (3 : ℝ) ^ (L - 2)
    have hside : s ≤ (3 : ℝ) ^ (m - ((m - L).toNat : ℤ)) := by
      rw [hgap]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hQ : MeasurableSet (sideCube x s) ∧ sideCube x s ⊆ cube (latticePt n 0) m ∧
        0 < volume (sideCube x s) := by
      change MeasurableSet (sideCube (latticePt n i.1.1) ((3 : ℝ) ^ (L - 2))) ∧ _
      rw [show sideCube x s = cube x (L - 2) from hEq]
      exact subcube_subset_cube (x := 0) (by omega) hs.2.2 (by simpa only [sub_zero] using i.2.1)
    have hFresh := HF γ p hr M hM hR m (latticePt n 0) (m - L).toNat (by omega) (by omega)
    have hT := hFresh.1 _ hQ
    have hcov := (hFresh.2 _ _ (by positivity) hside (hEq.symm ▸ hSub) hQ).1
    rw [recurrence_freshMatrix_eq_blockFresh M hs i _ rfl hEq hQ,
      show m - ((m - L).toNat : ℤ) = L by omega] at hT hcov
    have hFresh' := HF γ p hr M hM hR L (latticePt n i.1.1) (L - L').toNat (by omega) (by omega)
    have hT' := hFresh'.1 (cube (latticePt n i.1.2) (L' - 2))
      (subcube_subset_cube (by omega) hs.2.1 i.2.2)
    change Measurable[sigmaIoc M (L - ((L - L').toNat : ℤ)) L] T' ∧ _ at hT'
    rw [show L - ((L - L').toNat : ℤ) = L' by omega] at hT'
    have hTm := recurrence_aemeasurable_sigmaIoc hT.1
    have hT'm := recurrence_aemeasurable_sigmaIoc hT'.1
    have hTdata := incrate_symmetric_entry_moments M hTm hT.2.1
      (show 0 ≤ C * Real.sqrt (γ * (m - L).toNat) by positivity) hT.2.2
    have hT'data := incrate_symmetric_entry_moments M hT'm hT'.2.1
      (show 0 ≤ C * Real.sqrt (γ * (L - L').toNat) by positivity) hT'.2.2
    have hηp : Measurable[sigmaLE M L' (cube (latticePt n i.1.2) L')] (η i y) :=
      (measurable_pi_apply y).comp (block_observations_measurable M hs i v).2
    have hind' : Indep (MeasurableSpace.comap T' inferInstance) (sigmaLE M L' Set.univ) M.P.toMeasure :=
      indep_of_indep_of_le_left (indep_of_indep_of_le_right
        (blk_indep_shellSigma M (S := Set.Ioc L' L) (T := Set.Iic L')
          (Set.Iic_disjoint_Ioc le_rfl).symm) (blk_sigmaLE_le_shellSigma M L' Set.univ)) hT'.1.comap_le
    have hpair : Measurable[blkShellSigma M (Set.Iic L)] (fun ω ↦ (η i y ω, T' ω)) :=
      (hηp.mono ((blk_sigmaLE_le_shellSigma M L' _).trans
        (blk_shellSigma_mono M (Set.Iic_subset_Iic.mpr hs.2.1))) le_rfl).prodMk
        (hT'.1.mono (blk_shellSigma_mono M Set.Ioc_subset_Iic_self) le_rfl)
    have hind : IndepFun (fun ω ↦ (η i y ω, T' ω)) T M.P.toMeasure := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_left
        (indep_of_indep_of_le_right (blk_indep_shellSigma M (Set.Iic_disjoint_Ioc le_rfl)) hT.1.comap_le)
        hpair.comap_le
    have h := incrate_two_layer_second_moment (hη i y) hT'm hTm
      (recurrence_indepFun_sigmaLE hind' hηp).symm hind
      (fun a b ↦ (hT'data a b).1) (fun a b ↦ (hT'data a b).2)
      (fun a b ↦ (hTdata a b).1) (fun a b ↦ (hTdata a b).2)
      hd ⟨hτ₀, hτ⟩ (mul_nonneg (by linarith) hγ.le) hcov ha haτ hp he
    refine h.trans_eq (lintegral_congr fun ω ↦ ?_)
    change ENNReal.ofReal (vecNorm (η i y ω) ^ (p - 2) *
      vecDot (matVecMul (matTranspose (1 + T' ω)) (η i y ω)) (matVecMul (1 + T ω) e) ^ 2) =
      ENNReal.ofReal (g i y ω)
    rw [vecDot_comm (matVecMul _ (η i y ω)), vecDot_matVecMul_transpose, vecDot_comm _ (η i y ω)]
    rw [matVecMul_mul]
    rfl
  change ENNReal.ofReal a * (∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦ f i y ω) ∂M.P.toMeasure) ≤
    ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦ g i y ω) ∂M.P.toMeasure
  rw [gndesc_lintegral_pairCellAvg f hf (fun i y ω ↦ Real.rpow_nonneg (vecNorm_nonneg _) _),
    gndesc_lintegral_pairCellAvg g hg (fun i y ω ↦
      mul_nonneg (Real.rpow_nonneg (vecNorm_nonneg _) _) (sq_nonneg _))]
  let ι := Σ i : I, pairCells d n L' i.1
  let : Finite ι := finite_pairCellSigma d n L' L m
  let : Fintype ι := Fintype.ofFinite ι
  simp only [finsum_eq_sum_of_fintype]
  rw [mul_left_comm, Finset.mul_sum]
  exact mul_le_mul_right (Finset.sum_le_sum fun iy _ ↦ hfg iy.1 iy.2) _

end IntermittentField
