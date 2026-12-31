module

public import AnomalousScaling.Interfaces.TwoLevel
public import AnomalousScaling.Weighted.Defs.Observables
import AnomalousScaling.TwoLevel.C.Remainders
import AnomalousScaling.TwoLevel.C.Pointwise
import AnomalousScaling.LocalStability.Pairings.Equations
import AnomalousScaling.LocalStability.Exact.Adjoint
import AnomalousScaling.Weighted.Basic.Homogeneity
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import AnomalousScaling.Prelim.Compare.OffGrid

/-!
# Cell moments on the grandchild

The remainder in Step 1 of Proposition 11.4, AZ `sections/11-second-order.tex:205-207`.
The (H¹) representative comes from the two-level remainder equation. Uniqueness of its weak
gradient identifies the observed cells with the gradient differences of Definition 9.1(b).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Homogenization.Book.Ch03
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Weighted AnomalousScaling.TwoLevel AnomalousScaling.LocalStability
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

variable {d : ℕ} [NeZero d]

private theorem so_grandchild_rep (M : ABKModel d) {n k₀ k l : ℤ}
    (hs : n + 2 ≤ k₀ ∧ k₀ ≤ k ∧ k ≤ l) (i : pairIndex d n k₀ k l)
    (ω : ℤ → ShellField d) (ξ : Vec d) :
    let W := cube (latticePt n i.1.2) k₀
    ∃ F : H1Function W, F.toFun =ᵐ[volume.restrict W] twoW' M hs i ω ξ ∧
      MemVectorL2 W (twoG' M hs i ω ξ) ∧
      Algsuperdiff.Section4.Support.IsDivFormWeakSolutionOn
        (coeffField M.nu k₀ ω) W F (twoG' M hs i ω ξ) ∧
      ∀ y : pairCells d n k₀ i.1, matVecMul (remainderW M hs y ω) ξ =
        volumeAverageVec (cube (latticePt n y.1) n) F.grad := by
  intro W
  let V := cube (latticePt n i.1.1) k
  let η := matVecMul (coarseSlope M hs i ω) ξ
  have hD := isOpenBoundedConvexDomain_cube (latticePt n i.1.2) k₀
  have hV : V ⊆ cube (latticePt n (0 : Fin d → ℤ)) l :=
    (subcube_subset_cube (x := 0) le_rfl hs.2.2 (by simpa only [sub_zero] using i.2.1)).2.1
  have hW : W ⊆ V := (subcube_subset_cube le_rfl hs.2.1 i.2.2).2.1
  obtain ⟨_, w, _, hw, _, hwgrad, -⟩ :=
    AnomalousScaling.LocalStability.pairings_exists_two_level_rep M hs i hV ω ξ hD hW
  have ha := coeffField_isUniformlyElliptic M.nu_pos k₀ ω (cube_isDomain (latticePt n i.1.2) k₀).2.1
  obtain ⟨P, -, hP, hPgrad, -⟩ := exists_h1_of_isWeakSolution hD
    ((eq_solution_iff W (cube_isDomain _ k₀) (coeffField M.nu k₀ ω) ha η 0 _).1 rfl)
  obtain ⟨hcell, _, _, F, hF, hFweak⟩ := AnomalousScaling.TwoLevel.two_level_remainders d M n k₀ k l hs i ω ξ
  have hFun : (w - P).toFun =ᵐ[volume.restrict W] twoW' M hs i ω ξ := by
    filter_upwards [hw, hP] with x hx hPx
    simp only [H1Function.sub_toFun, twoW']
    rw [hx, hPx]
    rfl
  have hGrad := H1Function.grad_ae_eq_of_toFun_ae_eq hD.isOpen (hF.trans hFun.symm)
  refine ⟨F, hF, (two_c_memL2 M hs i ω ξ).2, hFweak, fun y ↦ ?_⟩
  have hy : cube (latticePt n y.1) n ⊆ W :=
    (subcube_subset_cube (k := n + 2) (by omega) hs.1 ⟨by simp, y.2⟩).2.1
  refine ((hcell y).2).trans ?_
  funext j
  unfold volumeAverageVec volumeAverage
  refine congrArg _ (integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hy ?_))
  filter_upwards [hGrad, hwgrad, hPgrad] with x hx hwx hPx
  simp only [hx, H1Function.sub_grad]
  rw [hwx, hPx]
  rfl

private theorem so_grandchild_rpow_le (v : Vec d) {p : ℝ} (hp : 0 ≤ p) :
    vecNorm v ^ p ≤ (d : ℝ) ^ p * ∑ j, |v j| ^ p := by
  obtain ⟨j, -, hj⟩ := Finset.univ.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ |v j|)
  have hmax (i : Fin d) : |v i| ≤ |v j| :=
    hj ▸ Finset.le_sup' (f := fun i ↦ |v i|) (Finset.mem_univ i)
  have hv : vecNorm v ≤ (d : ℝ) * |v j| := (chain_vecNorm_le_sum v).trans (by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hmax i)
  refine (Real.rpow_le_rpow (vecNorm_nonneg _) hv hp).trans ?_
  rw [Real.mul_rpow (Nat.cast_nonneg _) (abs_nonneg _)]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (fun i _ ↦ Real.rpow_nonneg (abs_nonneg (v i)) p) (Finset.mem_univ j)) (by positivity)

/-- Pointwise cell readout of the grandchild estimate, on the configurations where its size
bound holds. The factor (d^{p+1}) is absorbed into the constant in Step 1. -/
theorem so_grandchild_cellMoment_le (M : ABKModel d) {n k₀ k l : ℤ}
    (hs : n + 2 ≤ k₀ ∧ k₀ ≤ k ∧ k ≤ l) (i : pairIndex d n k₀ k l)
    (V : Window d) (hVrot : (V.rot : Mat d) = 1) (hVc : V.centre = latticePt n i.1.2)
    (hVk : V.scale = k₀) (e' : Vec d) (he' : e' ≠ 0) {p : ℝ} (hp : 0 < p)
    (Cδ : ℝ) (ω : ℤ → ShellField d) (Y : ℝ≥0∞)
    (hsize : ∀ ξ, normalizedSize (sigmaBar M) Cδ k₀ (cube (latticePt n i.1.2) k₀)
        (twoW' M hs i ω ξ) (twoG' M hs i ω ξ) ≤ Y * ENNReal.ofReal (vecNorm ξ)) :
    ENNReal.ofReal ((∑ᶠ y : pairCells d n k₀ i.1,
      vecNorm (matVecMul (matTranspose (remainderW M hs y ω)) e') ^ p) /
        Nat.card (pairCells d n k₀ i.1)) ≤
      (d : ℝ≥0∞) ^ (p + 1) * (Y ^ p * maximalObservable (sigmaBar M) Cδ n e' p V
        (coeffField M.nu V.scale ω)) := by
  classical
  have hcar : V.carrier = cube (latticePt n i.1.2) k₀ := by
    rw [Window.carrier, hVrot, hVc, hVk, compare_rotCube_one]
  let Z := cellIndex d n (k₀ - 2)
  have hf : Z.Finite := finite_cellIndex_window (d := d) (show n ≤ k₀ - 2 by omega)
  let E : Z ≃ pairCells d n k₀ i.1 :=
    { toFun := fun z ↦ ⟨i.1.2 + z.1, by
        change i.1.2 + z.1 - i.1.2 ∈ Z
        simpa only [add_sub_cancel_left] using z.2⟩
      invFun := fun y ↦ ⟨y.1 - i.1.2, y.2⟩
      left_inv := fun z ↦ Subtype.ext (add_sub_cancel_left _ _)
      right_inv := fun y ↦ Subtype.ext (by change i.1.2 + (y.1 - i.1.2) = y.1; abel) }
  let : Fintype Z := hf.fintype
  let : Fintype (pairCells d n k₀ i.1) := Fintype.ofEquiv Z E
  let u (z : Z) := matVecMul (matTranspose (remainderW M hs (E z) ω)) e'
  let A := maximalObservable (sigmaBar M) Cδ n e' p V (coeffField M.nu V.scale ω)
  have hj (j : Fin d) : ENNReal.ofReal ((∑ z : Z, |u z j| ^ p) / Fintype.card Z) ≤ Y ^ p * A := by
    let ξ := Homogenization.basisVec j
    obtain ⟨F, hF, hG, hweak, hcell⟩ := so_grandchild_rep M hs i ω ξ
    have H (U : Set (Vec d)) (hU : U = cube (latticePt n i.1.2) k₀)
        (f : H1Function U) (hf : f.toFun =ᵐ[volume.restrict U] twoW' M hs i ω ξ) :
        normalizedSize (sigmaBar M) Cδ k₀ U f.toFun (twoG' M hs i ω ξ) ≤ Y := by
      subst U
      have hnorm : vecNorm ξ = 1 := by
        change ‖(WithLp.toLp 2 (Pi.single j (1 : ℝ)) : EuclideanSpace ℝ (Fin d))‖ = 1
        rw [PiLp.toLp_single, PiLp.norm_single, norm_one]
      have h := hsize ξ
      rw [hnorm, ENNReal.ofReal_one, mul_one] at h
      refine le_trans (le_of_eq ?_) h
      have ha : volumeAverage (cube (latticePt n i.1.2) k₀) f.toFun =
          volumeAverage (cube (latticePt n i.1.2) k₀) (twoW' M hs i ω ξ) := by
        unfold volumeAverage
        rw [integral_congr_ae hf]
      have hosc : cubeOscillation (cube (latticePt n i.1.2) k₀) k₀ f.toFun =
          cubeOscillation (cube (latticePt n i.1.2) k₀) k₀ (twoW' M hs i ω ξ) := by
        unfold cubeOscillation Algsuperdiff.Section4.Support.normalizedL2On volumeAverage
        unfold volumeAverage at ha
        rw [ha]
        refine congrArg (fun t : ℝ ↦ (3 : ℝ) ^ (-k₀) *
          Real.sqrt ((volume (cube (latticePt n i.1.2) k₀)).toReal⁻¹ * t)) (integral_congr_ae ?_)
        filter_upwards [hf] with x hx
        rw [hx]
      rw [normalizedSize, normalizedSize, hosc]
    let f : H1Function V.carrier := hcar.symm ▸ F
    have hfr : f.grad = F.grad := by
      have key (U : Set (Vec d)) (hU : U = cube (latticePt n i.1.2) k₀) :
          (hU.symm ▸ F : H1Function U).grad = F.grad := by subst U; rfl
      exact key _ hcar
    have hAdm : IsAdmissiblePair V (coeffField M.nu V.scale ω) f (twoG' M hs i ω ξ) := by
      rw [hVk]
      have key (U : Set (Vec d)) (hU : U = cube (latticePt n i.1.2) k₀) :
          MemVectorL2 U (twoG' M hs i ω ξ) ∧
          Algsuperdiff.Section4.Support.IsDivFormWeakSolutionOn (coeffField M.nu k₀ ω) U
            (hU.symm ▸ F) (twoG' M hs i ω ξ) := by subst U; exact ⟨hG, hweak⟩
      exact key _ hcar
    have hN : normalizedSize (sigmaBar M) Cδ V.scale V.carrier f.toFun (twoG' M hs i ω ξ) ≤ Y := by
      rw [hVk]
      apply H _ hcar
      have key (U : Set (Vec d)) (hU : U = cube (latticePt n i.1.2) k₀) :
          (hU.symm ▸ F : H1Function U).toFun =ᵐ[volume.restrict U] twoW' M hs i ω ξ := by
        subst U
        exact hF
      exact key _ hcar
    have h := ofReal_windowCellMoment_le_maximalObservable (sigmaBar M) Cδ he' hp
      (hVk.symm ▸ hs.1) (coeffField_isUniformlyElliptic M.nu_pos V.scale ω (by rw [hcar]; exact (cube_isDomain _ _).2.1)) hAdm
    refine le_trans (le_of_eq (congrArg ENNReal.ofReal ?_))
      (h.trans (mul_le_mul' (ENNReal.rpow_le_rpow hN hp.le) le_rfl))
    rw [windowCellMoment, hVrot, hVc, hVk, hfr]
    simp only [compare_rotCube_one, show matVecMul (1 : Mat d) e' = e' from Matrix.one_mulVec _]
    rw [show (cellIndex d n (k₀ - 2)).ncard = Fintype.card Z from
      by rw [Set.ncard_eq_toFinset_card', Set.toFinset_card], ← finsum_subtype_eq_finsum_cond,
      finsum_eq_sum_of_fintype]
    congr 1
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hpt : latticePt n (E z).1 = latticePt n i.1.2 + (3 : ℝ) ^ n • fun j ↦ (z.1 j : ℝ) := by
      funext a
      change latticePt n (i.1.2 + z.1) a = _
      simp [latticePt, mul_add]
    rw [← hpt, ← hcell (E z)]
    congr 2
    rw [← vecDot_basisVec_right (u z) j, vecDot_comm, vecDot_matVecMul_transpose, vecDot_comm]
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, ← E.sum_comp, ← Fintype.card_congr E]
  have hsum : (∑ z : Z, vecNorm (u z) ^ p) / Fintype.card Z ≤
      (d : ℝ) ^ p * ∑ j : Fin d, (∑ z : Z, |u z j| ^ p) / Fintype.card Z := by
    refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun z _ ↦ so_grandchild_rpow_le (u z) hp.le)
      (Nat.cast_nonneg _)).trans_eq ?_
    rw [← Finset.mul_sum, mul_div_assoc, Finset.sum_comm, Finset.sum_div]
  refine (ENNReal.ofReal_le_ofReal hsum).trans ?_
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _), ← ENNReal.ofReal_rpow_of_nonneg
    (Nat.cast_nonneg _) hp.le, ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ div_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _)]
  refine (mul_le_mul' le_rfl (Finset.sum_le_sum fun j _ ↦ hj j)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    ENNReal.rpow_add_of_nonneg _ _ hp.le zero_le_one, ENNReal.rpow_one]

end AnomalousScaling.SecondOrder
