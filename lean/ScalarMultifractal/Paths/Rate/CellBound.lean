module

public import LagrangianIntermittency.PathMoments.LowerCell.Weight
public import LagrangianIntermittency.PathMoments.LowerGradient.Cells

import AnomalousScaling.FirstOrder.Defs.Cells
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import ScalarMultifractal.Increments.Upper

/-!
# The pathwise lower bound over the cells with a bounded weight

`sections/12-paths.tex:24-28`. For one sample, the occupation bound of *Lagrangian intermittency* on each interior
cell `Q` whose weight `W_Q` is at most `Λ`, Jensen's inequality and the overlap of the cubes `Q_{n+1}` bound
`⨍ 𝒜^{p/2}` from below by the average of `|𝔹_Q ξ|^p` over these cells, times `(3^{2n} / (3^d C̄ Λ))^{p/2}`. The order
of the moment is `p` on both sides.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity MarkovProcess
open LagrangianIntermittency LagrangianIntermittency.PathMoments
open scoped ENNReal NNReal

namespace ScalarMultifractal.Paths.Rate

variable {d : ℕ}

/-- The restrictions of the volume to the cubes `Q_{n+1}` of interior cells add up to at most `3^d` times the volume of
`□_{m-2}`. -/
private theorem sum_restrict_le {n m : ℤ} (G : Finset (Fin d → ℤ)) (hG : ∀ y ∈ G, y ∈ ljlowB_interiorCells d n m) :
    (Measure.sum fun y : G ↦ (volume : Measure (Vec d)).restrict (cube (latticePt n y.1) (n + 1))) ≤
      (3 ^ d : ℝ≥0∞) • volume.restrict (cube (0 : Vec d) (m - 2)) := by
  classical
  refine Measure.le_iff.2 fun A hA ↦ ?_
  rw [Measure.sum_apply _ hA, tsum_fintype, Measure.smul_apply, Measure.restrict_apply hA, smul_eq_mul]
  have h1 (y : G) : volume.restrict (cube (latticePt n y.1) (n + 1)) A =
      ∫⁻ x in A ∩ cube (0 : Vec d) (m - 2), (cube (latticePt n y.1) (n + 1)).indicator 1 x := by
    rw [lintegral_indicator_one (measurableSet_cube _ _), Measure.restrict_apply hA,
      Measure.restrict_apply (measurableSet_cube _ _)]
    congr 1
    ext x
    exact ⟨fun h ↦ ⟨h.2, h.1, hG y.1 y.2 h.2⟩, fun h ↦ ⟨h.2.1, h.1⟩⟩
  simp only [h1]
  rw [← lintegral_finsetSum _ fun y _ ↦ measurable_one.indicator (measurableSet_cube _ _)]
  refine (lintegral_mono fun x ↦ ?_).trans_eq (setLIntegral_const _ _)
  have h := FirstOrder.ncard_foCentres_mem_le (0 : Vec d) x (n + 1) (m - 2)
  simp only [zero_add, add_sub_cancel_right] at h
  have hfin : {z : Fin d → ℤ | z ∈ FirstOrder.foCentres d (n + 1) (m - 2) ∧ x ∈ cube (latticePt n z) (n + 1)}.Finite :=
    (finite_cellIndex d (n + 1 - 1) (m - 2)).subset fun z hz ↦ FirstOrder.foCentres_subset_cellIndex _ _ hz.1
  rw [Finset.sum_coe_sort G fun y ↦ (cube (latticePt n y) (n + 1)).indicator (1 : Vec d → ℝ≥0∞) x]
  simp only [Set.indicator_apply, Pi.one_apply, Finset.sum_boole]
  have hle : (G.filter fun y ↦ x ∈ cube (latticePt n y) (n + 1)).card ≤ 3 ^ d := by
    rw [← Set.ncard_coe_finset]
    refine (Set.ncard_le_ncard (fun y hy ↦ ?_) hfin).trans h
    have hy := Finset.mem_filter.1 hy
    refine ⟨?_, hy.2⟩
    change cube (latticePt (n + 1 - 1) y) (n + 1) ⊆ cube (0 : Vec d) (m - 2)
    have h1 : cube (latticePt n y) (n + 1) ⊆ cube (0 : Vec d) (m - 2) := hG y hy.1
    simpa only [add_sub_cancel_right] using h1
  exact_mod_cast hle

/-- **The lower bound (12.6) of *Lagrangian intermittency* on the cells with weight at most `Λ`**, for one sample. -/
theorem average_goodCells_le_theta (M : ABKModel d) (hd : 2 ≤ d) {γ cstar : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M)
    {n m : ℤ} (hnm : n + 2 ≤ m) {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ) (ξ : Vec d)
    {Cex cex Λ p : ℝ} (hCex : 1 ≤ Cex) (hcex : 0 < cex) (hp : 2 ≤ p) {Ξ : (Fin d → ℤ) → ℝ} (hΞ : ∀ y, 1 ≤ Ξ y)
    (hexit : ∀ y ∈ cellIndex d n (m - 2), ∀ t : ℝ, 0 < t → t ≤ diffusiveTime M n →
      Cex * Ξ y * t ≤ 9 * diffusiveTime M n → ∀ x ∈ cube (latticePt n y) n,
        (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m (ShellField.negateSequence ω) x).toMeasure
            {w | ContinuousPath.exitTime (cube (latticePt n y) (n + 1)) w ≤ ENNReal.ofReal t} ≤
          ENNReal.ofReal (Real.exp (-(cex * (9 * diffusiveTime M n / t)))))
    (G : Finset (Fin d → ℤ)) (hG : ∀ y ∈ G, y ∈ cellIndex d n (m - 2) ∧ y ∈ ljlowB_interiorCells d n m ∧
      ljlowA_weight M m n y (Ξ y) ω ≤ Λ) :
    haveI := neZero_of_model M
    ENNReal.ofReal (((3 : ℝ) ^ (2 * n) / (3 ^ d * max Cex cex⁻¹ * Λ)) ^ (p / 2)) *
        (((cellIndex d n (m - 2)).ncard : ℝ≥0∞)⁻¹ * ∑ y ∈ G, ENNReal.ofReal (Book.Ch02.vecNorm
          (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) ξ) ^ p)) ≤
      ljlowA_quenchedTheta M hd hγ p m n ξ ω := by
  have := neZero_of_model M
  set 𝒜 := ljlowA_meanDissipation M hd hγ m n ξ ω
  set v := volume (cube (0 : Vec d) n)
  have hv0 : v ≠ 0 := (volume_cube_pos _ _).ne'
  have hvt : v ≠ ⊤ := (volume_cube_lt_top _ _).ne
  have hC : 0 < max Cex cex⁻¹ := (by linarith : (0 : ℝ) < Cex).trans_le (le_max_left _ _)
  set B : (Fin d → ℤ) → ℝ := fun y ↦
    Book.Ch02.vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) ξ)
  have hB (y) : 0 ≤ B y := norm_nonneg _
  have h3 : (3 : ℝ≥0∞) ^ d ≠ 0 := by positivity
  have h3' : (3 : ℝ≥0∞) ^ d ≠ ⊤ := by finiteness
  have hvol (y : Fin d → ℤ) : volume (cube (latticePt n y) (n + 1)) = 3 ^ d * v := by
    rw [Increments.volume_cube_succ _ 0]
  have hone : ∀ y ∈ G, ENNReal.ofReal (((3 : ℝ) ^ (2 * n) / (3 ^ d * max Cex cex⁻¹ * Λ)) ^ (p / 2)) *
      ENNReal.ofReal (B y ^ p) ≤ (3 ^ d * v)⁻¹ * ∫⁻ x in cube (latticePt n y) (n + 1), 𝒜 x ^ (p / 2) := by
    intro y hy
    obtain ⟨hyc, -, hW⟩ := hG y hy
    have hW0 : 0 < ljlowA_weight M m n y (Ξ y) ω := by
      have h0 : 0 ≤ cubeError M m (latticePt n y) n (1 / 8) ω := homogErrorS_nonneg (by norm_num) ..
      unfold ljlowA_weight
      have := hΞ y
      positivity
    have hΛ : 0 < Λ := hW0.trans_le hW
    have hc := ljlowA_cell M hd hγ hcstar hM hRot hnm hyc hω ξ hCex hcex (hΞ y) (hexit y hyc)
    have := ljlowA_isProbabilityMeasure_cube (latticePt n y) (n + 1)
    have hJ := ljlowA_rpow_lintegral_le ((volume (cube (latticePt n y) (n + 1)))⁻¹ •
      volume.restrict (cube (latticePt n y) (n + 1))) 𝒜 (q := p / 2) (by linarith)
    rw [lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul] at hJ
    rw [← hvol y]
    refine le_trans ?_ ((ENNReal.rpow_le_rpow hc (by linarith : (0 : ℝ) ≤ p / 2)).trans hJ)
    have e : B y ^ p = (B y ^ 2) ^ (p / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hB y)]
      congr 1; push_cast; ring
    rw [← ENNReal.ofReal_mul (by positivity), e, ← Real.mul_rpow (by positivity) (sq_nonneg _),
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith)]
    refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) (by linarith)
    calc (3 : ℝ) ^ (2 * n) / (3 ^ d * max Cex cex⁻¹ * Λ) * B y ^ 2 =
        (3 : ℝ) ^ (2 * n) / (3 ^ d * max Cex cex⁻¹) * (B y ^ 2 / Λ) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg _) hW0 hW) (by positivity)
  have hsum : ∑ y ∈ G, ∫⁻ x in cube (latticePt n y) (n + 1), 𝒜 x ^ (p / 2) ≤
      3 ^ d * ∫⁻ x in cube (0 : Vec d) (m - 2), 𝒜 x ^ (p / 2) := by
    have h := lintegral_mono' (sum_restrict_le G fun y hy ↦ (hG y hy).2.1) (le_refl fun x ↦ 𝒜 x ^ (p / 2))
    rwa [lintegral_sum_measure, tsum_fintype, lintegral_smul_measure, smul_eq_mul,
      Finset.sum_coe_sort G fun y ↦ ∫⁻ x in cube (latticePt n y) (n + 1), 𝒜 x ^ (p / 2)] at h
  set K : ℝ≥0∞ := ((cellIndex d n (m - 2)).ncard : ℝ≥0∞)
  have hKt : K ≠ ⊤ := ENNReal.natCast_ne_top _
  calc _ = K⁻¹ * ∑ y ∈ G, ENNReal.ofReal (((3 : ℝ) ^ (2 * n) / (3 ^ d * max Cex cex⁻¹ * Λ)) ^ (p / 2)) *
        ENNReal.ofReal (B y ^ p) := by rw [← Finset.mul_sum]; ring
    _ ≤ K⁻¹ * ((3 ^ d * v)⁻¹ * (3 ^ d * ∫⁻ x in cube (0 : Vec d) (m - 2), 𝒜 x ^ (p / 2))) := by
        refine mul_le_mul' le_rfl ((Finset.sum_le_sum hone).trans ?_)
        rw [← Finset.mul_sum]
        exact mul_le_mul' le_rfl hsum
    _ = K⁻¹ * v⁻¹ * ((3 ^ d)⁻¹ * 3 ^ d) * ∫⁻ x in cube (0 : Vec d) (m - 2), 𝒜 x ^ (p / 2) := by
        rw [ENNReal.mul_inv (.inl h3) (.inl h3')]; ring
    _ = _ := by
        rw [ENNReal.inv_mul_cancel h3 h3', mul_one, ← ENNReal.mul_inv (.inr hvt) (.inl hKt),
          ← Increments.volume_cube_eq_ncard_mul (by omega : n ≤ m - 2) 0]
        rfl

end ScalarMultifractal.Paths.Rate
