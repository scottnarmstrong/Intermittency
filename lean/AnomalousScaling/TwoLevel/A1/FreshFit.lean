module

public import AnomalousScaling.TwoLevel.Defs.LinearSlope
public import AnomalousScaling.Frozen.Defs.sigmaIoc
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Common.SubGaussian.Basic
import AnomalousScaling.TwoLevel.B12.ConfigDipoles
import AnomalousScaling.TwoLevel.B12.Duality
import AnomalousScaling.TwoLevel.B12.UpperFitBandMoment
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.Fresh.Shell.Average
import AnomalousScaling.Fresh.Fresh.Ratio
import AnomalousScaling.Block.Block.Shells

/-!
# Sub-Gaussian control of the fresh fits

For either cube in AZ 09:407–411, the linear fresh-fit difference is a sum
of upper-shell fit matrices. Taking the maximum of the two operator norms
produces a majorant that is independent of the unit direction.
-/

public section

open MeasureTheory Homogenization Book.Ch02 DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.SubGaussian
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} [NeZero d] {n L' L m : ℤ}

omit [NeZero d] in
private theorem freshFit_dipole_mulVec {U : Set (Vec d)} {φ : H10Function U}
    (j : ShellField d) (ξ : Vec d)
    (hb : ∀ s, MemLp (fun x ↦ matVecMul (j x) (basisVec s)) 2 (volume.restrict U)) :
    ∫ x in U, vecDot (φ.toH1Function.grad x) (matVecMul (j x) ξ) =
      ∑ s, (∫ x in U, vecDot (φ.toH1Function.grad x) (matVecMul (j x) (basisVec s))) * ξ s := by
  rw [← Finset.sum_congr rfl (fun s _ ↦ integral_mul_const (ξ s) (fun x ↦ vecDot (φ.toH1Function.grad x)
    (matVecMul (j x) (basisVec s))))]
  rw [← integral_finsetSum _ (fun s _ ↦
    (integrableOn_vecDot_of_memVectorL2 φ.toH1Function.grad_memVectorL2 (hb s)).mul_const _)]
  apply integral_congr_ae
  filter_upwards with x
  have hbasis (s : Fin d) : matVecMul (j x) (basisVec s) = fun r ↦ j x r s :=
    Matrix.mulVec_single_one _ _
  simp only [vecDot, hbasis]
  simp only [matVecMul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Uniform fresh-fit control for the child and grandchild, AZ 09:403–411.
The scalar bound (B) controls the length of the upper band in units of (1/\gamma). -/
theorem exists_freshFit_majorant (d : ℕ) [NeZero d] {cstar B : ℝ} (hcstar : 0 < cstar) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧
      ∀ {γ : ℝ}, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar →
      ∀ {n L' L m : ℤ} (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L < m)
        (i : pairIndex d n L' L m), γ * ((m - L : ℤ) : ℝ) ≤ B →
        let ho : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m := ⟨hs.1, hs.2.1, hs.2.2.le⟩
        let b := latticePt n (0 : Fin d → ℤ)
        let hW : cube (latticePt n i.1.1) L ⊆ cube b m :=
          (subcube_subset_cube (x := 0) le_rfl hs.2.2.le (by simpa using i.2.1)).2.1
        let hV : cube (latticePt n i.1.2) L' ⊆ cube b m :=
          (subcube_subset_cube le_rfl hs.2.1 i.2.2).2.1.trans hW
        let fit (z : Vec d) (l : ℤ) (hsub : cube z l ⊆ cube b m) (ω : ℤ → ShellField d)
            (ξ : Vec d) :=
          let u := (twoPsi M n L m ω ξ).toL2
          affineSlope (cube z l) (cube_isDomain z l)
            (((Lp.memLp u).mono_measure (Measure.restrict_mono hsub le_rfl)).toLp u)
        ∃ G : (ℤ → ShellField d) → ℝ,
          Measurable[sigmaIoc M L m] G ∧ (∀ ω, 0 ≤ G ω) ∧
          psi2Norm G M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt γ) ∧
          ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d,
            max (vecNorm (fit _ _ hW ω ξ - matVecMul (blockFresh M ho i ω) ξ))
                (vecNorm (fit _ _ hV ω ξ - matVecMul (blockFresh M ho i ω) ξ)) ≤
              G ω * vecNorm ξ := by
  obtain ⟨K, hK, hBand⟩ := exists_psi2Norm_upperTheta_sum_apply_le d
  obtain ⟨R, γ₀, hR, hγ₀, hRatio⟩ :=
    Fresh.exists_freshMatrix_shell_ratio d (B := B) hcstar
  refine ⟨2 * (d : ℝ) ^ 2 * K * R, γ₀, by have := Nat.pos_of_ne_zero (NeZero.ne d); positivity, hγ₀, ?_⟩
  intro γ hγ hsmall M hM n L' L m hs i hB ho b hW hV fit
  let y := latticePt n i.1.1
  let I := cube y (L - 2)
  let J := Finset.Ioc L m
  let σ := sigmaBar M L
  have hσ : 0 < σ := (Annealed.sigmaBar M L).2
  have hI : MeasurableSet I ∧ I ⊆ cube b m ∧ 0 < volume I :=
    subcube_subset_cube (x := 0) (k := L) (k' := L - 2) (by omega) hs.2.2.le (by simpa using i.2.1)
  have he : m - (((m - L).toNat : ℕ) : ℤ) = L := by omega
  have hσm (hLm : L < m) : σ⁻¹ * (3 : ℝ) ^ (γ * (m : ℝ)) ≤ R * Real.sqrt γ := by
    have hg : ((m - L).toNat : ℝ) = ((m - L : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.2 hs.2.2.le)
    have hJ : m ∈ Finset.Ioc (m - ((m - L).toNat : ℤ)) m := by
      rw [he]
      exact Finset.mem_Ioc.2 ⟨hLm, le_rfl⟩
    have hh := (hRatio γ hγ hsmall M hM m (m - L).toNat
      (by rwa [hg]) m hJ).1
    rw [he] at hh
    calc
      _ ≤ σ⁻¹ * (σ * (R * Real.sqrt γ)) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul]
  have hfit {z : Vec d} {l : ℤ} (hzy : cube z l ⊆ cube y L) :
      ∃ A : (ℤ → ShellField d) → Mat d, Measurable[sigmaIoc M L m] A ∧ Measurable A ∧
        psi2Norm (fun ω ↦ matrixOperatorNorm (A ω)) M.P.toMeasure ≤
          ENNReal.ofReal ((d : ℝ) ^ 2 * (K * R * Real.sqrt γ)) ∧
        ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d,
          fit z l (hzy.trans hW) ω ξ - matVecMul (blockFresh M ho i ω) ξ = matVecMul (A ω) ξ := by
    choose φ hφ using fun r : Fin d ↦ exists_twoLevel_dipole (hzy.trans hW) (basisVec r)
    let g (r : Fin d) := (φ r).toH1Function.grad
    let A (ω : ℤ → ShellField d) := ∑ k ∈ J,
      upperShellTheta σ (cube_isDomain b m) I g (ω k)
    have hA {G : MeasurableSpace (ℤ → ShellField d)}
        (hG : ∀ k ∈ J, Measurable[G] fun ω : ℤ → ShellField d ↦ ω k) :
        Measurable[G] A := by
      refine Measurable.of_eval fun r ↦ Measurable.of_eval fun s ↦ ?_
      simpa only [A, Matrix.sum_apply, Function.comp_apply] using
        (Finset.measurable_fun_sum J fun k hk ↦
          (measurable_upperShellTheta_apply (cube_isDomain b m) hI.1 hI.2.1 hI.2.2 σ
            (fun r ↦ (φ r).toH1Function.grad_memVectorL2.aestronglyMeasurable) r s).comp
            (hG k hk))
    have hAp : Measurable A := hA fun k _ ↦ measurable_pi_apply k
    refine ⟨A, hA (fun k hk ↦ Block.blk_measurable_shell M (Finset.mem_Ioc.1 hk)), hAp, ?_, ?_⟩
    · refine Fresh.psi2Norm_matrixOperatorNorm_le (μ := M.P.toMeasure) (A := A) (B := K * R * Real.sqrt γ)
        (fun r s ↦ (measurable_pi_apply s).comp ((measurable_pi_apply r).comp hAp)) fun r s ↦ ?_
      have hh := hBand M γ cstar hM b y z m L l hzy hW φ hφ σ hσ r s
      simp only [A, Matrix.sum_apply]
      refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
      calc
        _ = K * (σ⁻¹ * (3 : ℝ) ^ (γ * (m : ℝ))) := by ring
        _ ≤ K * (R * Real.sqrt γ) := mul_le_mul_of_nonneg_left (hσm hs.2.2) hK.le
        _ = _ := by ring
    · filter_upwards [Cutoff.ae_lowerTailGood M, Fresh.freshMatrix_eq_sum_oneShellMatrix M] with ω hω hT
      intro ξ
      have hc (r : Fin d) := vecDot_affineSlope_bandData_eq_dipole_sum
        (isBox_cube b m).isDomain (hzy.trans hW) (basisVec r) (φ r) (hφ r)
        hσ ω hω hs.2.2.le (memLp_two_const_cube b m ξ)
      have hforce (r : Fin d) (k : ℤ) :
          (∫ x in cube b m, vecDot ((φ r).toH1Function.grad x) (matVecMul (ω k x) ξ)) =
          matVecMul (twoLevelDipolePairing (cube b m) g (ω k) (fun s _ ↦ basisVec s)) ξ r :=
        freshFit_dipole_mulVec (ω k) ξ
          (fun s ↦ memLp_twoLevel_shell_mulVec (ω k) (memLp_two_const_cube b m (basisVec s)))
      have ht := hT b m (m - L).toNat I hI
      rw [he] at ht
      change blockFresh M ho i ω = _ at ht
      funext r
      have hcr := hc r
      simp only [vecDot_basisVec_left] at hcr
      change fit z l (hzy.trans hW) ω ξ r = _ at hcr
      have hsum (F : ℤ → Mat d) : matVecMul (∑ k ∈ J, F k) ξ =
          ∑ k ∈ J, matVecMul (F k) ξ := Matrix.sum_mulVec ..
      change fit z l (hzy.trans hW) ω ξ r - matVecMul (blockFresh M ho i ω) ξ r = _
      rw [hcr, ht]
      change -σ⁻¹ * (∑ k ∈ J, ∫ x in cube b m,
          vecDot ((φ r).toH1Function.grad x) (matVecMul (ω k x) ξ)) -
        matVecMul (σ⁻¹ • ∑ k ∈ J, volumeAverageMat I (Fresh.oneShellMatrix (cube_isDomain b m)
          (ω k))) ξ r = matVecMul (A ω) ξ r
      simp only [hforce, A, upperShellTheta, smul_matVecMul, hsum, add_matVecMul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Finset.mul_sum,
        Finset.sum_add_distrib, Finset.sum_neg_distrib, neg_mul, mul_add]
      ring
  obtain ⟨AW, hAW, hAWp, hAWψ, hAWe⟩ := hfit (z := y) (l := L) le_rfl
  obtain ⟨AV, hAV, hAVp, hAVψ, hAVe⟩ := hfit
    (subcube_subset_cube le_rfl hs.2.1 i.2.2).2.1
  let NW (ω : ℤ → ShellField d) := matrixOperatorNorm (AW ω)
  let NV (ω : ℤ → ShellField d) := matrixOperatorNorm (AV ω)
  refine ⟨fun ω ↦ max (NW ω) (NV ω), ?_, fun _ ↦ (matrixOperatorNorm_nonneg _).trans (le_max_left _ _),
    ?_, ?_⟩
  · exact (ShellField.continuous_matrixOperatorNorm.measurable.comp hAW).max
      (ShellField.continuous_matrixOperatorNorm.measurable.comp hAV)
  · refine (psi2Norm_mono_ae (.of_forall fun ω ↦ ?_)).trans
      ((psi2Norm_add_le (ShellField.continuous_matrixOperatorNorm.measurable.comp hAWp).aestronglyMeasurable
        (Y := NV)).trans ((add_le_add hAWψ hAVψ).trans_eq ?_))
    · change ‖max (NW ω) (NV ω)‖ ≤ ‖NW ω + NV ω‖
      have h₁ : 0 ≤ NW ω := matrixOperatorNorm_nonneg _
      have h₂ : 0 ≤ NV ω := matrixOperatorNorm_nonneg _
      rw [Real.norm_of_nonneg (h₁.trans (le_max_left _ _)), Real.norm_of_nonneg (add_nonneg h₁ h₂)]
      exact max_le (le_add_of_nonneg_right h₂) (le_add_of_nonneg_left h₁)
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
  · filter_upwards [hAWe, hAVe] with ω h₁ h₂
    intro ξ
    rw [h₁ ξ, h₂ ξ]
    exact max_le
      ((vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm _ _).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (vecNorm_nonneg _)))
      ((vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm _ _).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (vecNorm_nonneg _)))

end AnomalousScaling.TwoLevel
