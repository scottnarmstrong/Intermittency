module

public import SpontaneousStochasticity.Perturb.SchauderBall
public import SpontaneousStochasticity.Pairing.Basic
import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.LocalRepresentativeGlue
import Algsuperdiff.Section5.Support.FieldSolutionMap
import Homogenization.Sobolev.Fractional.ContinuousInterpolation.UnitCubeGeometry
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # A priori finiteness of the Hölder seminorm on the interior cube -/

public section

namespace SpontaneousStochasticity.Perturb

open Homogenization MeasureTheory Set
open Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ}

private theorem perturb_holder_compact {K : Set (Vec d)} (hK : IsCompact K)
    {α : ℝ} (hα : 0 ≤ α) {v : Vec d → ℝ} (hv : ContinuousOn v K)
    {ι : Type*} (B : ι → Set (Vec d)) (L : ι → ℝ)
    (hopen : ∀ i, IsOpen (B i)) (hcov : K ⊆ ⋃ i, B i)
    (hL : ∀ i, 0 ≤ L i) (hlocal : ∀ i, EuclideanHolderBoundOn (B i) α (L i) v) :
    ∃ C : ℝ, 0 ≤ C ∧ EuclideanHolderBoundOn K α C v := by
  classical
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover B hopen hcov
  let W (i : s) := B i
  have hW : K ⊆ ⋃ i, W i := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨his, hxU⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i, his⟩, hxU⟩
  obtain ⟨r, hr, hLeb⟩ := lebesgue_number_lemma_of_metric (c := W) hK (fun i => hopen i) hW
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hv
  let C := (∑ i ∈ s, L i) + 2 * |D| / r ^ α
  have hC : 0 ≤ C := add_nonneg (Finset.sum_nonneg fun i _ => hL i) (by positivity)
  refine ⟨C, hC, fun x hx y hy => ?_⟩
  by_cases hxy : dist x y < r
  · obtain ⟨i, hi⟩ := hLeb x hx
    have hxi : x ∈ W i := hi (Metric.mem_ball_self hr)
    have hyi : y ∈ W i := hi (by simpa only [Metric.mem_ball, dist_comm] using hxy)
    have hLi : L i ≤ C := (Finset.single_le_sum (fun j _ => hL j) i.2).trans
      (le_add_of_nonneg_right (by positivity))
    exact (hlocal i x hxi y hyi).trans
      (mul_le_mul_of_nonneg_right hLi (Real.rpow_nonneg (euclideanNorm_nonneg _) _))
  · have hxy' : r ≤ euclideanNorm (x - y) :=
      (le_of_not_gt hxy).trans (by rw [dist_eq_norm]; exact norm_le_euclideanNorm _)
    have hrα := Real.rpow_pos_of_pos hr α
    calc
      _ ≤ |v x| + |v y| := by simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (v x) 0 (v y)
      _ ≤ 2 * |D| := by
        have hxD := (hD x hx).trans (le_abs_self D)
        have hyD := (hD y hy).trans (le_abs_self D)
        rw [Real.norm_eq_abs] at hxD hyD
        linarith only [hxD, hyD]
      _ = (2 * |D| / r ^ α) * r ^ α := (div_mul_cancel₀ _ hrα.ne').symm
      _ ≤ C * euclideanNorm (x - y) ^ α :=
        mul_le_mul (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => hL i))
          (Real.rpow_le_rpow hr.le hxy' hα) hrα.le hC

/-- The locally constructed representative has finite Hölder seminorm on
each compact subset of the open domain. -/
theorem perturb_schauder_compact [NeZero d] (hd : 2 ≤ d) {α nu : ℝ}
    (hα : α ∈ Ico (1 / 2 : ℝ) 1) (hν : 0 < nu)
    {U K : Set (Vec d)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {b : CoeffField d} (hb : Measurable b) (hbc : ContinuousOn b U)
    (hskew : ∀ x, matTranspose (b x) = -b x)
    {u : H1Function U} {g : Vec d → Vec d}
    (hg : MemLp (fun x => HilbertVec.ofVec (g x)) ∞ (volume.restrict U))
    (hu : IsDivFormWeakSolutionOn (fun x => nu • (1 : Mat d) + b x) U u g) :
    ∃ v : Vec d → ℝ, ContinuousOn v U ∧ v =ᵐ[volume.restrict U] u.toFun ∧
      Pairing.pairingHolderSeminormOn K α v < ∞ := by
  have hloc := fun z hz => perturb_local_schauder hd hα hν hU hb hbc hskew hg hu (z := z) hz
  obtain ⟨v, hvc, hva⟩ := exists_continuousOn_representative_of_local hU u.toFun
    (fun z hz => by
      obtain ⟨r, hr, hsub, w, hwc, hwa, _⟩ := hloc z hz
      exact ⟨r, hr, hsub, w, hwc, hwa⟩)
  classical
  choose r hr hsub w hwc hwa L hL hholder using fun z : K => hloc z.1 (hKU z.2)
  let B (z : K) := euclideanBall z.1 (r z)
  have hopen (z : K) : IsOpen (B z) := isOpen_euclideanBall _ _
  have hcov : K ⊆ ⋃ z, B z := fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, center_mem_euclideanBall _ (hr ⟨x, hx⟩)⟩
  have hlocal (z : K) : EuclideanHolderBoundOn (B z) α (L z) v := by
    have hvz : v =ᵐ[volume.restrict (B z)] u.toFun :=
      ae_restrict_of_ae_restrict_of_subset (hsub z) hva
    have hEq := eqOn_of_continuousOn_of_ae_eq (hopen z) (hvc.mono (hsub z)) (hwc z)
      (hvz.trans (hwa z).symm)
    intro x hx y hy
    rw [hEq hx, hEq hy]
    exact hholder z x hx y hy
  obtain ⟨C, _, hC⟩ := perturb_holder_compact hK
    ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans hα.1) (hvc.mono hKU) B L hopen hcov hL hlocal
  refine ⟨v, hvc, hva, lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := C))⟩
  unfold Pairing.pairingHolderSeminormOn
  refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy => iSup_le fun hxy => ?_
  have hdxy : 0 < euclideanDist x y := by
    exact lt_of_le_of_ne (euclideanDist_nonneg _ _) (Ne.symm (euclideanDist_eq_zero_iff.not.mpr hxy))
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (Real.rpow_pos_of_pos hdxy _)).mpr
    (hC x hx y hy))

/-- The a priori bound on the (7/8)-radius cube in the source iteration. -/
theorem perturb_schauder_seed [NeZero d] (hd : 2 ≤ d) {α nu : ℝ}
    (hα : α ∈ Ico (1 / 2 : ℝ) 1) (hν : 0 < nu) (z : Vec d) {r : ℝ} (hr : 0 < r)
    {b : CoeffField d} {g : Vec d → Vec d} {u : H1Function (openCube z r)}
    (hb : ContinuousOn b (openCube z r)) (hs : ∀ x ∈ openCube z r, matTranspose (b x) = -b x)
    (hg : ContinuousOn g (closure (openCube z r)))
    (hu : IsDivFormWeakSolutionOn (fun x => nu • (1 : Mat d) + b x) (openCube z r) u g) :
    ∃ v : Vec d → ℝ, ContinuousOn v (openCube z r) ∧
      v =ᵐ[volume.restrict (openCube z r)] u.toFun ∧
      Pairing.pairingHolderSeminormOn (openCube z ((7 / 8) * r)) α v < ∞ := by
  classical
  let U := openCube z r
  let K := closure (openCube z ((7 / 8) * r))
  have hU : IsOpen U := by
    change IsOpen (openCube z r)
    rw [SpontaneousStochasticity.Classical.openCube_eq_supBall z hr]
    exact Metric.isOpen_ball
  have hK : IsCompact K := by
    change IsCompact (closure (openCube z ((7 / 8) * r)))
    rw [SpontaneousStochasticity.Classical.closure_openCube_eq_supClosedBall _ (by positivity)]
    exact isCompact_closedBall _ _
  have hKU : K ⊆ U := by
    change closure (openCube z ((7 / 8) * r)) ⊆ openCube z r
    rw [SpontaneousStochasticity.Classical.closure_openCube_eq_supClosedBall _ (by positivity),
      SpontaneousStochasticity.Classical.openCube_eq_supBall _ hr]
    exact Metric.closedBall_subset_ball (by linarith only [hr])
  let b₀ := U.indicator b
  have hb₀ : Measurable b₀ := hb.measurable_piecewise continuousOn_const hU.measurableSet
  have hbe : EqOn b₀ b U := fun x hx => indicator_of_mem hx _
  have hbc : ContinuousOn b₀ U := hb.congr hbe
  have hskew (x : Vec d) : matTranspose (b₀ x) = -b₀ x := by
    by_cases hx : x ∈ U
    · rw [hbe hx]
      exact hs x hx
    · dsimp [b₀]
      rw [indicator_of_notMem hx, neg_zero]
      exact Matrix.transpose_zero
  have hweak : IsDivFormWeakSolutionOn (fun x => nu • (1 : Mat d) + b₀ x) U u g :=
    Algsuperdiff.Section5.Support.isDivFormWeakSolutionOn_congr_coeff hU.measurableSet
      (fun x hx => congrArg (nu • (1 : Mat d) + ·) (hbe hx).symm) hu
  have hgc : ContinuousOn (fun x => HilbertVec.ofVec (g x)) (closure U) :=
    (HilbertVec.ofVecL d).continuous.comp_continuousOn hg
  have hc : IsCompact (closure U) := by
    change IsCompact (closure (openCube z r))
    rw [SpontaneousStochasticity.Classical.closure_openCube_eq_supClosedBall z hr]
    exact isCompact_closedBall _ _
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hgc
  have hMlp : MemLp (fun x => HilbertVec.ofVec (g x)) ∞ (volume.restrict U) := by
    refine memLp_top_of_bound ((hgc.mono subset_closure).aestronglyMeasurable hU.measurableSet) M ?_
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    exact hM x (subset_closure hx)
  obtain ⟨v, hvc, hva, hv⟩ := perturb_schauder_compact hd hα hν hU hK hKU hb₀ hbc hskew hMlp hweak
  refine ⟨v, hvc, hva, ?_⟩
  refine lt_of_le_of_lt ?_ hv
  refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy => iSup_le fun hxy => ?_
  exact le_iSup_of_le x (le_iSup_of_le (subset_closure hx)
    (le_iSup_of_le y (le_iSup_of_le (subset_closure hy) (le_iSup_of_le hxy le_rfl))))

end SpontaneousStochasticity.Perturb
