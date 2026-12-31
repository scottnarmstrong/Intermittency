module

public import ScalarMultifractal.Levels.Parent.Viscous
public import ScalarMultifractal.One.Blocks.Units
public import ScalarMultifractal.One.Pair.Common
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.TwoLevel.A2.ParentReadout
import AnomalousScaling.TwoLevel.ChainA.Cubes

/-! # The energies of the windows of a block (Section 14.1, Step 2e)

Source: `sections/14b-one.tex:103-116`. At one viscosity, the energies of the affine solutions `F_i` of
the windows with the slope `ζ`, tested against `f ∘ Φ_Q` on the smaller cubes, are at most twice the
energy of `u` in `Q` plus twice the squared distance of the gradients, `|b|² ≤ 2|a|² + 2|a - b|²`.
This replaces the Hellinger distance of the source. -/

public section

open MeasureTheory Set Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.One.Pair

open Blocks Levels.Parent

variable {d : ℕ} [NeZero d]

private theorem memLp_solutionGrad (M : ABKModel d) (x : Vec d) (l m : ℤ) (ω : ℤ → ShellField d)
    (ζ : Vec d) (i : Fin d) : MemLp (fun y ↦ solutionGrad (cube x l) (cube_isDomain x l)
      (coeffField M.nu m ω) (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain x l).2.1) ζ 0 y i)
      2 (volume.restrict (cube x l)) := by
  obtain ⟨u, -, hg, -, -⟩ := TwoLevel.exists_twoLevel_affine_h1 (compare_cube_domain x l).1
    (cube_isDomain x l) (coeffField M.nu m ω)
    (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain x l).2.1) ζ
  exact (memLp_congr_ae (hg.mono fun y hy ↦ congrFun hy i)).1 (u.gradMemL2 i)

omit [NeZero d] in
private theorem integrable_vecNormSq {μ : Measure (Vec d)} {F : Vec d → Vec d}
    (h : ∀ i, MemLp (fun y ↦ F y i) 2 μ) : Integrable (fun y ↦ vecNormSq (F y)) μ := by
  unfold vecNormSq vecDot
  refine integrable_finsetSum _ fun i _ ↦ ?_
  simpa only [pow_two] using (h i).integrable_sq

omit [NeZero d] in
private theorem vecNormSq_le (a b : Vec d) : vecNormSq b ≤ 2 * vecNormSq a + 2 * vecNormSq (a - b) := by
  unfold vecNormSq vecDot
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Pi.sub_apply]
  nlinarith only [sq_nonneg (2 * a i - b i)]

section

variable (M : ABKModel d) (ω : ℤ → ShellField d) {s₀ J : ℕ} {r : ℤ} {q ρ : Vec d}
  {φ f : Vec d → ℝ}

/-- One window. -/
private theorem window_energy_le {i : ℕ} (hsub : cube (windowCentre s₀ r q ρ i) (r - s₀) ⊆ cube 0 0)
    (hφ : Continuous φ) (hφ01 : ∀ x, φ x ∈ Icc 0 1) (hφ0 : ∀ x ∉ cube 0 (-2), φ x = 0)
    (hf : Continuous f) (hf01 : ∀ x, f x ∈ Icc 0 1) (a : Fin d) (ζ : Vec d) :
    M.nu * ∫ y in cube (windowCentre s₀ r q ρ i) (r - s₀),
        (φ ((3 : ℝ) ^ (-(r - s₀)) • (y - windowCentre s₀ r q ρ i)) *
          f (windowMap s₀ ((3 : ℝ) ^ (-r) • (ρ - q)) i
            ((3 : ℝ) ^ (-(r - s₀)) • (y - windowCentre s₀ r q ρ i)))) *
        vecNormSq (solutionGrad (cube (windowCentre s₀ r q ρ i) (r - s₀))
          (cube_isDomain (windowCentre s₀ r q ρ i) (r - s₀)) (coeffField M.nu (r - s₀) ω)
          (coeffField_isUniformlyElliptic M.nu_pos (r - s₀) ω
            (cube_isDomain (windowCentre s₀ r q ρ i) (r - s₀)).2.1) ζ 0 y) ≤
      2 * (∫ y in cube (windowCentre s₀ r q ρ i) (r - s₀ - 2),
        f ((3 : ℝ) ^ (-r) • (y - q)) * energyDensity M ω (Pi.single a 1) y) +
      2 * ∫ y in cube (windowCentre s₀ r q ρ i) (r - s₀ - 2), M.nu * vecNormSq (
            solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
              (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1)
              (Pi.single a 1) 0 y -
            solutionGrad (cube (windowCentre s₀ r q ρ i) (r - s₀))
              (cube_isDomain (windowCentre s₀ r q ρ i) (r - s₀)) (coeffField M.nu (r - s₀) ω)
              (coeffField_isUniformlyElliptic M.nu_pos (r - s₀) ω
                (cube_isDomain (windowCentre s₀ r q ρ i) (r - s₀)).2.1) ζ 0 y) := by
  set c := windowCentre s₀ r q ρ i with hc
  set w := r - (s₀ : ℤ) with hw
  have h3 : (3 : ℝ) ≠ 0 := by norm_num
  have h3w : (0 : ℝ) < 3 ^ w := by positivity
  have hW0 : cube c (w - 2) ⊆ cube c w := TwoLevel.chainA_cube_subset _ (by lia)
  set F := solutionGrad (cube c w) (cube_isDomain c w) (coeffField M.nu w ω)
    (coeffField_isUniformlyElliptic M.nu_pos w ω (cube_isDomain c w).2.1) ζ 0
  set u := solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
    (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) (Pi.single a 1) 0
  have hFm (i : Fin d) : MemLp (fun y ↦ F y i) 2 (volume.restrict (cube c (w - 2))) :=
    (memLp_solutionGrad M c w w ω ζ i).mono_measure (Measure.restrict_mono hW0 le_rfl)
  have hum (i : Fin d) : MemLp (fun y ↦ u y i) 2 (volume.restrict (cube c (w - 2))) :=
    (memLp_solutionGrad M 0 0 0 ω (Pi.single a 1) i).mono_measure
      (Measure.restrict_mono (hW0.trans hsub) le_rfl)
  -- the test function in the coordinates of `Q`
  have hchart (y : Vec d) : windowMap s₀ ((3 : ℝ) ^ (-r) • (ρ - q)) i ((3 : ℝ) ^ (-w) • (y - c)) =
      (3 : ℝ) ^ (-r) • (y - q) := by
    rw [windowMap, ← windowCentre_chart s₀ r q ρ i, ← hw, ← hc, smul_smul, ← zpow_add₀ h3,
      add_neg_cancel, zpow_zero, one_smul, add_sub_cancel]
  have hout (y : Vec d) (hy : y ∉ cube c (w - 2)) : φ ((3 : ℝ) ^ (-w) • (y - c)) = 0 := by
    refine hφ0 _ fun hy' ↦ hy ?_
    rw [mem_cube_iff_norm_sub_lt] at hy' ⊢
    rw [sub_zero, norm_smul, Real.norm_of_nonneg (by positivity), zpow_neg, inv_mul_lt_iff₀ h3w] at hy'
    refine hy'.trans_eq ?_
    rw [← mul_div_assoc, ← zpow_add₀ h3]
    rfl
  have hset : ∫ y in cube c w, φ ((3 : ℝ) ^ (-w) • (y - c)) *
      f (windowMap s₀ ((3 : ℝ) ^ (-r) • (ρ - q)) i ((3 : ℝ) ^ (-w) • (y - c))) * vecNormSq (F y) =
      ∫ y in cube c (w - 2), φ ((3 : ℝ) ^ (-w) • (y - c)) * f ((3 : ℝ) ^ (-r) • (y - q)) *
        vecNormSq (F y) := by
    simp only [hchart]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_cube _ _) hW0
      fun y hy ↦ ?_
    rw [hout y hy.2, zero_mul, zero_mul]
  rw [hset, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  have hfm : Continuous fun y : Vec d ↦ f ((3 : ℝ) ^ (-r) • (y - q)) := by fun_prop
  have hφm : Continuous fun y : Vec d ↦ φ ((3 : ℝ) ^ (-w) • (y - c)) := by fun_prop
  have hb {g : Vec d → ℝ} (hg : ∀ x, g x ∈ Icc (0 : ℝ) 1) (x : Vec d) : ‖g x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hg x).1]; exact (hg x).2
  have hFi := integrable_vecNormSq hFm
  have hui : Integrable (fun y ↦ energyDensity M ω (Pi.single a 1) y) (volume.restrict (cube c (w - 2))) :=
    (integrableOn_energyDensity M ω (Pi.single a 1)).mono_set (hW0.trans hsub)
  have hdi : Integrable (fun y ↦ vecNormSq (u y - F y)) (volume.restrict (cube c (w - 2))) :=
    integrable_vecNormSq fun i ↦ (hum i).sub (hFm i)
  have h1 : Integrable (fun y ↦ M.nu * (φ ((3 : ℝ) ^ (-w) • (y - c)) * f ((3 : ℝ) ^ (-r) • (y - q)) *
      vecNormSq (F y))) (volume.restrict (cube c (w - 2))) :=
    (hFi.bdd_mul (hφm.mul hfm).aestronglyMeasurable (c := 1) (.of_forall fun y ↦ by
      change ‖φ _ * f _‖ ≤ 1
      rw [norm_mul]
      exact (mul_le_mul (hb hφ01 _) (hb hf01 _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))).const_mul _
  have h2 : Integrable (fun y ↦ 2 * (f ((3 : ℝ) ^ (-r) • (y - q)) * energyDensity M ω (Pi.single a 1) y))
      (volume.restrict (cube c (w - 2))) :=
    (hui.bdd_mul hfm.aestronglyMeasurable (c := 1) (.of_forall fun y ↦ hb hf01 _)).const_mul _
  have h3 : Integrable (fun y ↦ 2 * (M.nu * vecNormSq (u y - F y))) (volume.restrict (cube c (w - 2))) :=
    (hdi.const_mul _).const_mul _
  rw [← integral_add h2 h3]
  refine integral_mono h1 (h2.add h3) fun y ↦ ?_
  have hφy := hφ01 ((3 : ℝ) ^ (-w) • (y - c))
  have hfy := hf01 ((3 : ℝ) ^ (-r) • (y - q))
  have hν := M.nu_pos
  have hA := vecNormSq_nonneg (u y)
  have hB := vecNormSq_nonneg (F y)
  have hC := vecNormSq_nonneg (u y - F y)
  have hle := vecNormSq_le (u y) (F y)
  have he : energyDensity M ω (Pi.single a 1) y = M.nu * vecNormSq (u y) := rfl
  change M.nu * (φ _ * f _ * vecNormSq (F y)) ≤ 2 * (f _ * _) + 2 * (M.nu * vecNormSq (u y - F y))
  rw [he]
  set A := φ ((3 : ℝ) ^ (-w) • (y - c))
  set B := f ((3 : ℝ) ^ (-r) • (y - q))
  calc M.nu * (A * B * vecNormSq (F y)) ≤ M.nu * (1 * B * vecNormSq (F y)) := by
        have := hφy.2; have := hfy.1; gcongr
    _ ≤ M.nu * (1 * B * (2 * vecNormSq (u y) + 2 * vecNormSq (u y - F y))) := by
        have := hfy.1; gcongr
    _ = 2 * (B * (M.nu * vecNormSq (u y))) + 2 * (M.nu * (B * vecNormSq (u y - F y))) := by ring
    _ ≤ 2 * (B * (M.nu * vecNormSq (u y))) + 2 * (M.nu * (1 * vecNormSq (u y - F y))) := by
        have := hfy.2; gcongr
    _ = _ := by rw [one_mul]

/-- **The windows together.** `G` is a continuous function above `f ∘ Φ_Q` on `Q`. -/
theorem sum_window_energy_le (hs : 45 * Real.sqrt d * J ≤ (3 : ℝ) ^ s₀) (hQ : cube q r ⊆ cube 0 0)
    (hφ : Continuous φ) (hφ01 : ∀ x, φ x ∈ Icc 0 1) (hφ0 : ∀ x ∉ cube 0 (-2), φ x = 0)
    (hf : Continuous f) (hf01 : ∀ x, f x ∈ Icc 0 1) {G : Vec d → ℝ} (hG : Continuous G)
    (hG0 : ∀ x, 0 ≤ G x) (hfG : ∀ y ∈ cube q r, f ((3 : ℝ) ^ (-r) • (y - q)) ≤ G y) (a : Fin d)
    (ζ : Vec d) :
    ∑ i ∈ Finset.range J, M.nu * ∫ y in cube (windowCentre s₀ r q ρ i) (r - s₀),
        (φ ((3 : ℝ) ^ (-(r - s₀)) • (y - windowCentre s₀ r q ρ i)) *
          f (windowMap s₀ ((3 : ℝ) ^ (-r) • (ρ - q)) i
            ((3 : ℝ) ^ (-(r - s₀)) • (y - windowCentre s₀ r q ρ i)))) *
        vecNormSq (solutionGrad (cube (windowCentre s₀ r q ρ i) (r - s₀))
          (cube_isDomain (windowCentre s₀ r q ρ i) (r - s₀)) (coeffField M.nu (r - s₀) ω)
          (coeffField_isUniformlyElliptic M.nu_pos (r - s₀) ω
            (cube_isDomain (windowCentre s₀ r q ρ i) (r - s₀)).2.1) ζ 0 y) ≤
      2 * (∫ y in cube 0 0, G y * energyDensity M ω (Pi.single a 1) y) +
      2 * ∑ i ∈ Finset.range J, ∫ y in cube (windowCentre s₀ r q ρ i) (r - s₀ - 2), M.nu * vecNormSq (
            solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
              (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1)
              (Pi.single a 1) 0 y -
            solutionGrad (cube (windowCentre s₀ r q ρ i) (r - s₀))
              (cube_isDomain (windowCentre s₀ r q ρ i) (r - s₀)) (coeffField M.nu (r - s₀) ω)
              (coeffField_isUniformlyElliptic M.nu_pos (r - s₀) ω
                (cube_isDomain (windowCentre s₀ r q ρ i) (r - s₀)).2.1) ζ 0 y) := by
  have hWQ {i : ℕ} (hi : i < J) : cube (windowCentre s₀ r q ρ i) (r - s₀) ⊆ cube q r :=
    subset_closure.trans (closure_window_subset hs r q ρ hi)
  have hW0 (i : ℕ) : cube (windowCentre s₀ r q ρ i) (r - s₀ - 2) ⊆
      cube (windowCentre s₀ r q ρ i) (r - s₀) := TwoLevel.chainA_cube_subset _ (by lia)
  refine (Finset.sum_le_sum fun i hi ↦ window_energy_le M ω ((hWQ (Finset.mem_range.1 hi)).trans hQ)
    hφ hφ01 hφ0 hf hf01 a ζ).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ zero_le_two) _
  have he := integrableOn_energyDensity M ω (Pi.single a 1)
  have hK : IsCompact (closure (cube (0 : Vec d) 0)) := (cube_isDomain 0 0).2.1.isCompact_closure
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hG.continuousOn
  have hGi : IntegrableOn (fun y ↦ G y * energyDensity M ω (Pi.single a 1) y) (cube 0 0) :=
    he.bdd_mul hG.aestronglyMeasurable
      ((ae_restrict_mem (measurableSet_cube 0 0)).mono fun x hx ↦ hC x (subset_closure hx))
  have hfm : Continuous fun y : Vec d ↦ f ((3 : ℝ) ^ (-r) • (y - q)) := by fun_prop
  have hdisj : Pairwise (Function.onFun Disjoint
      fun i ↦ cube (windowCentre s₀ r q ρ i) (r - s₀ - 2)) := by
    intro i j hij
    refine disjoint_left.2 fun y hy hy' ↦ ?_
    have h := le_vecNorm_window_window s₀ r q ρ hij (subset_closure (hW0 i hy))
      (subset_closure (hW0 j hy'))
    rw [sub_self] at h
    have h0 : vecNorm (0 : Vec d) = 0 := by simp [vecNorm]
    have hd : 0 < Real.sqrt d := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos d))
    rw [h0] at h
    exact h.not_gt (by positivity)
  calc ∑ i ∈ Finset.range J, ∫ y in cube (windowCentre s₀ r q ρ i) (r - s₀ - 2),
        f ((3 : ℝ) ^ (-r) • (y - q)) * energyDensity M ω (Pi.single a 1) y
    _ ≤ ∑ i ∈ Finset.range J, ∫ y in cube (windowCentre s₀ r q ρ i) (r - s₀ - 2),
        G y * energyDensity M ω (Pi.single a 1) y := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hsub := (hW0 i).trans (hWQ (Finset.mem_range.1 hi))
      refine setIntegral_mono_on ((he.mono_set (hsub.trans hQ)).bdd_mul hfm.aestronglyMeasurable (c := 1)
        (.of_forall fun y ↦ ?_)) (hGi.mono_set (hsub.trans hQ)) (measurableSet_cube _ _) fun y hy ↦ ?_
      · rw [Real.norm_of_nonneg (hf01 _).1]; exact (hf01 _).2
      · exact mul_le_mul_of_nonneg_right (hfG y (hsub hy)) (energyDensity_nonneg M ω _ y)
    _ = ∫ y in ⋃ i ∈ Finset.range J, cube (windowCentre s₀ r q ρ i) (r - s₀ - 2),
        G y * energyDensity M ω (Pi.single a 1) y :=
      (integral_biUnion_finset _ (fun i _ ↦ measurableSet_cube _ _) (fun i _ j _ hij ↦ hdisj hij)
        fun i hi ↦ hGi.mono_set (((hW0 i).trans (hWQ (Finset.mem_range.1 hi))).trans hQ)).symm
    _ ≤ _ := setIntegral_mono_set hGi
      (.of_forall fun y ↦ mul_nonneg (hG0 y) (energyDensity_nonneg M ω _ y))
      (iUnion₂_subset fun i hi ↦ ((hW0 i).trans (hWQ (Finset.mem_range.1 hi))).trans hQ).eventuallyLE

end

end ScalarMultifractal.One.Pair
