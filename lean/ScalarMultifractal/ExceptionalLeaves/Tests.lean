module

public import ScalarMultifractal.ExceptionalLeaves.Bottom
public import ScalarMultifractal.WeightedRecursion.Defs
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Pullback.Environment
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Corollaries.DissPair.Lin
import IntermittentField.Exponents.Projections.Tail
import IntermittentField.Exponents.Quenched.Trace
import IntermittentField.Genealogy.Translated.Polar
import IntermittentField.Variance.Main.Cells
import QuenchedIntermittency.Lower.Bad.ErrorLocality
import ScalarMultifractal.WeightedRecursion.Main

/-! # The tests of the bottom condition (Lemma 5.6, (iv))

Source: `sections/05-dimension.tex:250-260`. For a resampled sample `η` the test at the cell
`z + □_l` consists of the bound of the block average (Lemma 5.5), the bounds of the homogenization
errors of the two annuli and of the window, and the bound of the depth of the small cube. This file
bounds the errors and shows that a test which succeeds for `η` gives the bottom condition for `ω`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Prelim IntermittentField
open QuenchedIntermittency QuenchedIntermittency.Moments
open ScalarMultifractal.Dimension.Local ScalarMultifractal.WeightedRecursion
open scoped ENNReal

namespace ScalarMultifractal.ExceptionalLeaves

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- The bottom condition as a bound of an average over the cells of scale `l - M`. -/
theorem hasSmallBottom_iff (M : ABKModel d) (q Λ : ℝ) (Mdep : ℕ) (l : ℤ) (v : Fin d → ℤ)
    (ω : ℤ → ShellField d) : HasSmallBottom M q Λ Mdep l v ω ↔
      (cellAvg (cellIndex d (l - Mdep) l) fun y ↦ Matrix.trace (windowEnergyTensor M (latticePt l v)
        (l + 2) (cube (latticePt l v + latticePt (l - Mdep) y) (l - Mdep)) ω) ^ q) ≤
      3 * (2 * d) * Real.exp (-decayExponent d Λ q) := by
  rw [HasSmallBottom, average_cubeCells_eq_cellAvg v (sub_le_self l (Int.natCast_nonneg Mdep))
    fun Q ↦ Matrix.trace (windowEnergyTensor M (latticePt l v) (l + 2) Q ω) ^ q]

omit [NeZero d] in
/-- The bottom condition is measurable. -/
theorem measurableSet_hasSmallBottom (M : ABKModel d) (q Λ : ℝ) (Mdep : ℕ) (l : ℤ)
    (v : Fin d → ℤ) : MeasurableSet {ω | HasSmallBottom M q Λ Mdep l v ω} := by
  have hn : l - Mdep ≤ l := sub_le_self l (Int.natCast_nonneg Mdep)
  simp only [hasSmallBottom_iff]
  refine measurableSet_le (quenched_measurable_cellAvg (finite_cellIndex d _ _) fun y ↦ ?_)
    measurable_const
  have hy : cube (latticePt (l - Mdep) y.1) (l - Mdep) ⊆ cube 0 (l + 2) := by
    have h := (cube_cellPartition hn (0 : Vec d)).2.1 y.1 y.2
    rw [zero_add] at h
    exact h.trans (TwoLevel.chainA_cube_subset 0 (by lia))
  simp only [windowEnergyTensor_add M _ _ _ _ hy]
  exact (Finset.measurable_sum _ fun a _ ↦
    (gncells_measurable_energyTensor M (l + 2) (l - Mdep) _ hy a a).comp
      (measurable_envPull 1 _)).pow_const q

/-- Each of the homogenization errors of the two annuli and of the window is bounded by a constant with
probability at least `1 - p`. -/
theorem exists_annulus_errors (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar p : ℝ} (hcstar : 0 < cstar)
    (hp : 0 < p) : ∃ C₃ γ₀ : ℝ, 1 ≤ C₃ ∧ 0 < γ₀ ∧ ∀ γ (M : ABKModel d),
      IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ → ∀ (m : ℤ),
      (∀ z, M.P.toMeasure {ω | C₃ < qiresampleZ M m m (N := 0) (fun _ ↦ z) ω} ≤ ENNReal.ofReal p) ∧
      ∀ x, ∀ i ≤ m + 2, M.P.toMeasure {ω | C₃ < qiresampleZ M (i - 2) m
        (fun k : Fin (exjN d + 1) ↦ exreplCentre x i (exjIdx k)) ω} ≤ ENNReal.ofReal p := by
  have hd1 : 1 ≤ Real.sqrt d := Real.one_le_sqrt.2 (by exact_mod_cast (show 1 ≤ d by omega))
  obtain ⟨γa, hγa, HA⟩ := exproj_tail_unif d hd hcstar hd1 0
  obtain ⟨γb, hγb, HB⟩ :=
    exproj_tail_unif d hd hcstar (C₀ := 81 * Real.sqrt d) (by linarith only [hd1]) (exjN d)
  obtain ⟨A, hA, HA⟩ := HA 1 le_rfl
  obtain ⟨B, hB, HB⟩ := HB 1 le_rfl
  let t : ℝ := (A + B) / p + 1
  have ht : 1 ≤ t := le_add_of_nonneg_left (by positivity)
  have he (C : ℝ) (hC : C ≤ A + B) : C * Real.exp (-(1 * t)) ≤ p := by
    have h := Real.add_one_le_exp t
    have h' : (A + B) / p ≤ Real.exp t := by linarith only [h, show t = (A + B) / p + 1 from rfl]
    rw [one_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    rw [div_le_iff₀ hp] at h'
    linarith only [h', hC]
  refine ⟨max 1 (max (A * (1 + t) ^ 6) (B * (1 + t) ^ 6)), min γa γb, le_max_left _ _,
    lt_min hγa hγb, fun γ M hM hrot hγ m ↦ ⟨fun z ↦ ?_, fun x i hi ↦ ?_⟩⟩
  · have hcube := isOpenBoundedConvexDomain_rotCube
      (one_mem (Matrix.orthogonalGroup (Fin d) ℝ)) z m
    rw [compare_rotCube_one] at hcube
    refine (measure_mono fun ω hω ↦ ?_).trans ((HA γ M hM hrot (hγ.trans (min_le_left _ _)) le_rfl
      hcube.1 hcube.2.2 (fun a ha b hb ↦ vecNorm_sub_le_of_mem_cube _ _ ha hb) (fun _ ↦ z)
      (fun _ ↦ by rw [compare_rotCube_one]) t ht).trans
        (ENNReal.ofReal_le_ofReal (he A (by linarith only [hB]))))
    exact lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) (Set.mem_ofPred_eq ▸ hω)
  · have hcube := isOpenBoundedConvexDomain_rotCube
      (one_mem (Matrix.orthogonalGroup (Fin d) ℝ)) x (i + 2)
    rw [compare_rotCube_one] at hcube
    refine (measure_mono fun ω hω ↦ ?_).trans ((HB γ M hM hrot (hγ.trans (min_le_right _ _))
      (i := i - 2) (sub_le_iff_le_add.2 hi) hcube.1 hcube.2.2 (fun a ha b hb ↦ ?_)
      (fun k ↦ exreplCentre x i (exjIdx k)) (fun k ↦ ?_) t ht).trans
        (ENNReal.ofReal_le_ofReal (he B (by linarith only [hA]))))
    · exact lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) (Set.mem_ofPred_eq ▸ hω)
    · refine (vecNorm_sub_le_of_mem_cube _ _ ha hb).trans_eq ?_
      rw [show i + 2 = i - 2 + 4 by ring, zpow_add₀ three_ne_zero]
      norm_num
      ring
    · rw [compare_rotCube_one]
      exact (exreplCube_subset_annulus _ _ (exjIdx_mem k)).trans (exreplAnnulus_subset _ _)

/-- The errors of an annulus in `W ∖ Q` coincide if the coefficient fields coincide on `W ∖ Q`. -/
theorem qiresampleZ_annulus_eq (M : ABKModel d) {x : Vec d} {i m : ℤ} (hi : i ≤ m + 2)
    {W Q : Set (Vec d)} {ω η : ℤ → ShellField d}
    (h : ∀ k ≤ m, Set.EqOn (coeffField M.nu k ω) (coeffField M.nu k η) (W \ Q))
    (hW : cube x (i + 2) ⊆ W) (hQ : Q ⊆ cube x i) :
    qiresampleZ M (i - 2) m (fun k : Fin (exjN d + 1) ↦ exreplCentre x i (exjIdx k)) ω =
      qiresampleZ M (i - 2) m (fun k : Fin (exjN d + 1) ↦ exreplCentre x i (exjIdx k)) η := by
  have hann k (hk : k ≤ m) : Set.EqOn (coeffField M.nu k ω) (coeffField M.nu k η)
      (closure (exreplAnnulus x i)) := by
    refine Set.EqOn.closure (fun v hv ↦ h k hk ⟨hW (exreplAnnulus_subset _ _ hv), fun hv' ↦ ?_⟩)
      (continuous_coeffField _ _ _) (continuous_coeffField _ _ _)
    have := mem_cube_iff_norm_sub_lt.1 (hQ hv')
    linarith only [this, hv.1, zpow_pos (three_pos : (0 : ℝ) < 3) i]
  exact qilowB_resampleZ_eq M _ _ _ (fun j ↦ by
    rw [compare_rotCube_one]
    exact closure_mono (exreplCube_subset_annulus _ _ (exjIdx_mem j))) (hann _ le_rfl)
    (hann _ (by lia))

/-- **A test implies the bottom condition**: the arithmetic of the replacement error. -/
theorem hasSmallBottom_of_replacement (M : ABKModel d) {q Λ C : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hC : 0 ≤ C) {Mdep Δ J : ℕ} (hΔ : Mdep ≤ Δ) {l : ℤ} {v : Fin d → ℤ} {ω η : ℤ → ShellField d}
    {U : Set (Vec d)} (hU : MeasurableSet U) (hUW : U ⊆ cube (latticePt l v) (l + 2))
    (harith : (2 * d * (C * (3 : ℝ) ^ (7 / 4 * (J : ℝ))) * 3 ^ (2 * d)) ^ q *
      (3 : ℝ) ^ (-(7 / 4 * q * Mdep)) ≤ 2 * d * Real.exp (-decayExponent d Λ q))
    (hη : (cellAvg (cellIndex d (l - Mdep) l) fun y ↦ Matrix.trace (windowEnergyTensor M
      (latticePt l v) (l + 2) (cube (latticePt l v + latticePt (l - Mdep) y) (l - Mdep)) η) ^ q) ≤
        2 * d * Real.exp (-decayExponent d Λ q))
    (H : ∀ ξ : Vec d, vecNorm ξ = 1 →
      IntegrableOn (affineEnergy M (latticePt l v) (l + 2) ξ ω) (cube (latticePt l v) (l + 2)) ∧
      IntegrableOn (affineEnergy M (latticePt l v) (l + 2) ξ η) (cube (latticePt l v) (l + 2)) ∧
      IntegrableOn (affineEnergyDiff M (latticePt l v) (l + 2) ξ ω η)
        (cube (latticePt l v) (l + 2)) ∧
      (∫ y in U, affineEnergy M (latticePt l v) (l + 2) ξ ω y) +
          (∫ y in cube (latticePt l v) (l + 2) \ U,
            affineEnergyDiff M (latticePt l v) (l + 2) ξ ω η y) ≤
        C * (3 : ℝ) ^ (-(7 / 4 : ℝ) * ((Δ : ℝ) - J)) *
          (3 : ℝ) ^ ((d : ℝ) * ((l + 2 : ℤ) : ℝ)) * sigmaBar M (l + 2)) :
    HasSmallBottom M q Λ Mdep l v ω := by
  have h3 : (0 : ℝ) < 3 := three_pos
  have hσ : 0 < sigmaBar M (l + 2) := (Annealed.sigmaBar M (l + 2)).2
  have H' (a : Fin d) := H (Pi.single a 1) (by simp [vecNorm])
  have h := cellAvg_trace_rpow_le M (latticePt l v) (sub_le_self l (Int.natCast_nonneg Mdep)) hq hU
    hUW (fun a ↦ (H' a).1) (fun a ↦ (H' a).2.1) (fun a ↦ (H' a).2.2.1) (fun a ↦ (H' a).2.2.2)
  have hE := Real.exp_pos (-decayExponent d Λ q)
  have h2 : (2 : ℝ) ^ q ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one_le_two hq.2.le
  have hl : (3 : ℝ) ^ ((d : ℝ) * ((l + 2 : ℤ) : ℝ)) = ((3 : ℝ) ^ l) ^ d * 3 ^ (2 * d) := by
    rw [mul_comm, Real.rpow_mul h3.le, Real.rpow_intCast, Real.rpow_natCast, zpow_add₀ h3.ne',
      mul_pow, pow_mul]
    norm_cast
  have he : (sigmaBar M (l + 2))⁻¹ * (((3 : ℝ) ^ l) ^ d)⁻¹ * (2 * d *
      (C * (3 : ℝ) ^ (-(7 / 4 : ℝ) * ((Δ : ℝ) - J)) *
          (3 : ℝ) ^ ((d : ℝ) * ((l + 2 : ℤ) : ℝ)) * sigmaBar M (l + 2))) =
      2 * d * (C * (3 : ℝ) ^ (7 / 4 * (J : ℝ))) * 3 ^ (2 * d) * (3 : ℝ) ^ (-(7 / 4 * (Δ : ℝ))) := by
    rw [hl, show -(7 / 4 : ℝ) * ((Δ : ℝ) - J) = 7 / 4 * (J : ℝ) + -(7 / 4 * (Δ : ℝ)) by ring,
      Real.rpow_add h3]
    have : ((3 : ℝ) ^ l) ^ d ≠ 0 := by positivity
    field_simp
  have hs : (2 * d * (C * (3 : ℝ) ^ (7 / 4 * (J : ℝ))) * 3 ^ (2 * d) *
      (3 : ℝ) ^ (-(7 / 4 * (Δ : ℝ)))) ^ q ≤ 2 * d * Real.exp (-decayExponent d Λ q) := by
    refine le_trans ?_ harith
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul h3.le]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      (by positivity)
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hΔ) hq.1.le
    linarith only [this]
  rw [hasSmallBottom_iff]
  rw [he] at h
  have hm := mul_le_mul h2 hη (dpair_cellAvg_nonneg (finite_cellIndex d _ _) fun y ↦
    Real.rpow_nonneg (trace_windowEnergyTensor_nonneg M _ _ _ η) q) zero_le_two
  linarith only [h, hs, hm]

end ScalarMultifractal.ExceptionalLeaves
