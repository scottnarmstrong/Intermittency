module

public import AZCondensed.Frozen.Defs.observationMoment
public import Algsuperdiff.Section4.Support.Events
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Slopes.Matrix.Power
import AZCondensed.Model.Law.Invariance
import AZCondensed.Model.Series.Dirichlet
import AZCondensed.Model.Series.Realization
import AZCondensed.Model.Solution.InteriorRepresentative
import AZCondensed.Prelim.Cubes.Geometry
import AZCondensed.Prelim.DirichletMap.Rotation
import Algsuperdiff.Section3.Cutoff.Symmetry
import Algsuperdiff.Section3.Provider.Corrector.FreshShellDecorrelation
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicReplaceGradient
import Homogenization.Sobolev.H1.Translation
import Homogenization.Book.Ch01.Theorems.NormScaling

/-! Stationarity of the observations in a translated Dirichlet cell. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Homogenization.Book.Ch01 (volumeAverage_translateSet_eq_comp_addRight)
open Algsuperdiff.Section4.Support (triadicLatticePoint)
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector
open scoped ENNReal Pointwise

namespace AZCondensed.Slopes

noncomputable section

variable {d : ℕ}

private theorem band_cube_translate (z y : Vec d) (m : ℤ) :
    translateSet z (cube y m) = cube (y + z) m := by
  ext x
  rw [mem_translateSet_iff_sub_mem, cube, cube, Set.mem_vadd_set_iff_neg_vadd_mem,
    Set.mem_vadd_set_iff_neg_vadd_mem]
  simp only [vadd_eq_add]
  abel_nf

private theorem band_coeff_translate (M : ABKModel d) (hR : IsRotationInvariant M)
    (z : Vec d) (m : ℤ) (ω : ℤ → ShellField d) :
    (fun x ↦ coeffField M.nu m ω (x + z)) =
      (coeffField M.nu m (ShellField.translateSequence z ω) : CoeffField d) := by
  classical
  have htail := (shellLaw_invariant M hR z 1
    (Matrix.orthogonalGroup (Fin d) ℝ).one_mem).2.2.1 ω
  by_cases h : Cutoff.LowerTailGood ω
  · have he := Cutoff.coefficientCutoff_translateCutoffSample M.nu m z ⟨ω, h⟩
    funext x
    simp only [coeffField, dite_eq_left h, dite_eq_left (htail.mpr h)]
    exact (congrArg (fun a : RegCoeffField d ↦ a x) he).symm
  · funext x
    simp only [coeffField, dite_eq_right h, dite_eq_right (mt htail.mp h),
      RegCoeffField.constRegCoeffField_apply]

private theorem band_solutionFun_translate (M : ABKModel d) (hR : IsRotationInvariant M)
    (z : Vec d) (m : ℤ) (ω : ℤ → ShellField d) (ξ : Vec d) :
    (fun x ↦ harmonicCubeFun M z m ω ξ (x + z)) =ᵐ[volume.restrict (cube 0 m)]
      (fun x ↦ harmonicCubeFun M 0 m (ShellField.translateSequence z ω) ξ x + vecDot ξ z) := by
  have := neZero_of_model M
  have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
    (Matrix.orthogonalGroup (Fin d) ℝ).one_mem
  have hm (x : Vec d) : matVecMul 1 x = x := Matrix.one_mulVec x
  have ht1 : matTranspose (1 : Mat d) = 1 := Matrix.transpose_one
  have hrot : rotCube (1 : Mat d) z m = cube z m := by
    have he : matVecMul (1 : Mat d) = id := funext hm
    rw [rotCube, he, Set.image_id]
  let a : CoeffField d := coeffField M.nu m ω
  have ha : IsUniformlyElliptic (rotCube (1 : Mat d) z m) a := by
    rw [hrot]
    exact coeffField_isUniformlyElliptic M.nu_pos m ω (Model.cube_isDomain z m).2.1
  let τ := ShellField.translateSequence z ω
  have hb : DirichletMap.rigidPull 1 z a = (coeffField M.nu m τ : CoeffField d) := by
    calc
      _ = fun x ↦ coeffField M.nu m ω (x + z) := by
        funext x
        rw [DirichletMap.rigidPull, ht1, hm, Matrix.one_mul, Matrix.mul_one]
      _ = _ := band_coeff_translate M hR z m ω
  have hl (V : Set (Vec d)) (hV : IsOpen V ∧ Bornology.IsBounded V)
      (haV : IsUniformlyElliptic V a) (he : V = cube z m) :
      solutionFun V hV a haV ξ 0 = harmonicCubeFun M z m ω ξ := by
    subst V
    rfl
  have hr (b : CoeffField d) (hV : IsOpen (cube (0 : Vec d) m) ∧ Bornology.IsBounded (cube (0 : Vec d) m))
      (hbV : IsUniformlyElliptic (cube 0 m) b) (he : b = (coeffField M.nu m τ : CoeffField d)) :
      solutionFun (cube 0 m) hV b hbV ξ 0 = harmonicCubeFun M 0 m τ ξ := by
    subst b
    rfl
  have ht := DirichletMap.solutionFun_rigidPull h1 z m ha ξ
  dsimp only at ht
  simp only [ht1, hm, hl _ _ _ hrot, hr _ _ _ hb] at ht
  exact ht

private theorem band_solutionH1 (M : ABKModel d) (z : Vec d) (m : ℤ)
    (ω : ℤ → ShellField d) (ξ : Vec d) :
    ∃ u : H1Function (cube z m),
      u.toFun =ᵐ[volume.restrict (cube z m)] harmonicCubeFun M z m ω ξ ∧
      u.grad =ᵐ[volume.restrict (cube z m)] harmonicCubeGrad M z m ω ξ := by
  have := neZero_of_model M
  let U := cube z m
  let hU : IsOpen U ∧ Bornology.IsBounded U :=
    ⟨(Model.cube_isDomain z m).1, (Model.cube_isDomain z m).2.1⟩
  let a := coeffField M.nu m ω
  let ha := coeffField_isUniformlyElliptic M.nu_pos m ω hU.2
  let w := solutionZeroTrace U hU a ha ξ 0
  obtain ⟨v, hv, hvg⟩ := Model.exists_h10Function_of_isOpen hU.1 w
  refine ⟨Model.dirichletAffine hU ξ + v.toH1Function, ?_, ?_⟩
  · filter_upwards [v.toH1Function.coeFn_toScalarL2] with x hx
    change (Model.dirichletAffine hU ξ).toFun x + v.toH1Function.toFun x =
      vecDot ξ x + ZeroTraceSobolev.toL2 w x
    rw [← hv, hx]
    simp only [Model.dirichletAffine, H1Function.affineOnIsSobolevRegularDomain_apply, vecDot]
  · filter_upwards [coeFn_hilbertVectorL2ToVectorL2 v.toH1Function.gradToHilbertVectorL2,
        v.toH1Function.coeFn_gradToHilbertVectorL2] with x hx hg
    change (Model.dirichletAffine hU ξ).grad x + v.toH1Function.grad x =
      ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) x
    rw [← hvg, hx, hg]
    simp only [Model.dirichletAffine]
    rfl

private theorem band_solutionGrad_translate (M : ABKModel d) (hR : IsRotationInvariant M)
    (z : Vec d) (m : ℤ) (ω : ℤ → ShellField d) (ξ : Vec d) :
    (fun x ↦ harmonicCubeGrad M z m ω ξ (x + z)) =ᵐ[volume.restrict (cube 0 m)]
      harmonicCubeGrad M 0 m (ShellField.translateSequence z ω) ξ := by
  let U := cube (0 : Vec d) m
  have hU := (Model.cube_isDomain (0 : Vec d) m).1
  let : IsFiniteMeasure (volumeMeasureOn U) := isFiniteMeasure_restrict.2
    (Model.cube_isDomain (0 : Vec d) m).2.1.measure_lt_top.ne
  have he : translateSet z U = cube z m := by rw [band_cube_translate, zero_add]
  have hmp : MeasurePreserving (fun x ↦ x + z) (volume.restrict U) (volume.restrict (cube z m)) := by
    rw [← he]
    exact measurePreserving_addRight_restrict_translateSet z U
  obtain ⟨u, huf, hug⟩ := band_solutionH1 M z m ω ξ
  obtain ⟨v, hvf, hvg⟩ := band_solutionH1 M 0 m (ShellField.translateSequence z ω) ξ
  let p := H1Function.untranslate z (he.symm ▸ u)
  let q := v.addConst (vecDot ξ z)
  have ep₀ (V : Set (Vec d)) (e : translateSet z U = V) (w : H1Function V) (x : Vec d) :
      let p := H1Function.untranslate z (e.symm ▸ w)
      p.toFun x = w.toFun (x + z) ∧ p.grad x = w.grad (x + z) := by
    subst V
    exact ⟨rfl, rfl⟩
  have ep (x : Vec d) :
      p.toFun x = u.toFun (x + z) ∧ p.grad x = u.grad (x + z) := ep₀ _ he u x
  have hf : p.toFun =ᵐ[volume.restrict U] q.toFun := by
    filter_upwards [hmp.quasiMeasurePreserving.ae huf, band_solutionFun_translate M hR z m ω ξ, hvf]
      with x hx ht hv
    rw [(ep x).1, H1Function.addConst_apply]
    exact hx.trans (ht.trans (congrArg (· + vecDot ξ z) hv.symm))
  have hg (i : Fin d) : (fun x ↦ p.grad x i) =ᵐ[volume.restrict U] (fun x ↦ q.grad x i) :=
    HasWeakPartialDerivOn.ae_eq hU
      (locallyIntegrableOn_of_locallyIntegrable_restrict ((p.gradMemL2 i).locallyIntegrable (by norm_num)))
      (locallyIntegrableOn_of_locallyIntegrable_restrict ((q.gradMemL2 i).locallyIntegrable (by norm_num)))
      (Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HasWeakPartialDerivOn.congr_ae
        (p.hasWeakGradient i) hf.symm) (q.hasWeakGradient i)
  filter_upwards [hmp.quasiMeasurePreserving.ae hug, hvg, ae_all_iff.2 hg] with x hx hy h
  rw [← hx, ← hy, ← (ep x).2]
  funext i
  exact (h i).trans (congrFun (H1Function.grad_addConst v _ x) i)

/-- The cell used for the gradient observation lies inside the solution cube. -/
theorem band_observation_cell_subset {n m : ℤ} (hm : n + 2 ≤ m)
    {y : Vec d} (hy : y ∈ cube 0 (m - 2)) : cube y n ⊆ cube 0 m := by
  have hy0 := Prelim.mem_cube_iff_coord.mp hy
  intro x hx
  rw [Prelim.mem_cube_iff_coord] at hx ⊢
  intro i
  have hn := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega : n ≤ m - 2)
  have hpow : (3 : ℝ) ^ m = (3 : ℝ) ^ (m - 2) * 9 := by
    conv_lhs => rw [show m = m - 2 + 2 by omega, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num
  rw [show x i - (0 : Vec d) i = (x i - y i) + (y i - (0 : Vec d) i) by ring, hpow]
  have hpos : (0 : ℝ) < 3 ^ (m - 2) := zpow_pos (by norm_num) _
  exact (abs_add_le _ _).trans_lt (by linarith only [hx i, hy0 i, hn, hpos])

/-- Both admissible increment points lie in the interior solution cube. -/
theorem band_increment_points_mem {n m : ℤ} (hm : n + 2 ≤ m)
    {y e' v : Vec d} (hy : y ∈ cube 0 (m - 2)) (hv : v ∈ cube 0 0)
    (he' : Book.Ch02.vecNorm e' = 1) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ (3 : ℝ) ^ (n - 1)) :
    y + (3 : ℝ) ^ n • v + r • e' ∈ cube 0 m := by
  rw [Prelim.mem_cube_iff_coord] at hy hv ⊢
  let A : ℝ := (3 : ℝ) ^ (m - 2)
  have hA : 0 < A := by dsimp [A]; positivity
  have hn : (3 : ℝ) ^ n ≤ A := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hnr : (3 : ℝ) ^ (n - 1) ≤ A :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hmA : (3 : ℝ) ^ m = A * 9 := by
    dsimp [A]
    conv_lhs => rw [show m = m - 2 + 2 by omega, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num
  intro i
  have he : |e' i| ≤ 1 := by
    rw [← he', ← Real.norm_eq_abs]
    exact (norm_le_pi_norm e' i).trans (Algsuperdiff.Section3.Provider.Corrector.norm_le_vecNorm _)
  have hV : |v i| < 1 / 2 := by simpa only [Pi.zero_apply, sub_zero, zpow_zero, mul_one] using hv i
  have hY : |y i| < A / 2 := by
    have hi : |y i| < (1 / 2 : ℝ) * A := by simpa only [Pi.zero_apply, sub_zero] using hy i
    linarith only [hi]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_zero, hmA]
  calc
    _ ≤ (|y i| + |(3 : ℝ) ^ n * v i|) + |r * e' i| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (A / 2 + A * (1 / 2)) + A * 1 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) n), abs_of_nonneg hr]
      exact add_le_add (add_le_add hY.le (mul_le_mul hn hV.le (abs_nonneg _) hA.le))
        (mul_le_mul (hr'.trans hnr) he (abs_nonneg _) hA.le)
    _ < _ := by linarith only [hA]

/-- Translating the observation cell and readout point is equivalent to
translating the shell sample. -/
theorem observationVector_cube_translate (M : ABKModel d) (hR : IsRotationInvariant M)
    (n m : ℤ) (hm : n + 2 ≤ m) (z y e' : Vec d) (he' : Book.Ch02.vecNorm e' = 1)
    (hy : y ∈ cube 0 (m - 2)) (obs : Observation d n) (ω : ℤ → ShellField d) :
    observationVector M n e' obs z m (y + z) ω =
      observationVector M n e' obs 0 m y (ShellField.translateSequence z ω) := by
  funext i
  let ξ : Vec d := Pi.single i 1
  let τ := ShellField.translateSequence z ω
  let U := cube (0 : Vec d) m
  have he : translateSet z U = cube z m := by rw [band_cube_translate, zero_add]
  cases obs with
  | none =>
    have hsub : cube y n ⊆ U := band_observation_cell_subset hm hy
    have hg := ae_restrict_of_ae_restrict_of_subset hsub (band_solutionGrad_translate M hR z m ω ξ)
    change vecDot e' (volumeAverageVec (cube (y + z) n) (harmonicCubeGrad M z m ω ξ)) =
      vecDot e' (volumeAverageVec (cube y n) (harmonicCubeGrad M 0 m τ ξ))
    congr 1
    funext l
    change volumeAverage (cube (y + z) n) (fun x ↦ harmonicCubeGrad M z m ω ξ x l) =
      volumeAverage (cube y n) (fun x ↦ harmonicCubeGrad M 0 m τ ξ x l)
    rw [← band_cube_translate, volumeAverage_translateSet_eq_comp_addRight]
    unfold volumeAverage
    rw [integral_congr_ae (show _ =ᵐ[volume.restrict (cube y n)] _ from
      hg.mono fun x hx ↦ congrFun hx l)]
  | some rv =>
    let f := shrinkingAverageLimit (harmonicCubeFun M z m ω ξ)
    let g := shrinkingAverageLimit (harmonicCubeFun M 0 m τ ξ)
    have hmp : MeasurePreserving (fun x ↦ x + z) (volume.restrict U)
        (volume.restrict (cube z m)) := by
      rw [← he]
      exact measurePreserving_addRight_restrict_translateSet z U
    obtain ⟨hf, hf'⟩ := harmonicCubeFun_continuousRepresentative M z m ω ξ
    obtain ⟨hg, hg'⟩ := harmonicCubeFun_continuousRepresentative M 0 m τ ξ
    have hc : ContinuousOn (fun x ↦ f (x + z)) U :=
      hf.comp (continuous_id.add continuous_const).continuousOn (fun x hx ↦
        he ▸ (mem_translateSet_iff_sub_mem.2 (by simpa only [add_sub_cancel_right] using hx)))
    have eq : Set.EqOn (fun x ↦ f (x + z)) (fun x ↦ g x + vecDot ξ z) U := by
      apply eqOn_of_continuousOn_of_ae_eq (Model.cube_isDomain (0 : Vec d) m).1 hc
        (hg.add continuousOn_const)
      filter_upwards [hmp.quasiMeasurePreserving.ae hf', hg', band_solutionFun_translate M hR z m ω ξ]
        with x hx hx' hval
      exact hx.trans (hval.trans (congrArg (· + vecDot ξ z) hx'.symm))
    let yv := y + (3 : ℝ) ^ n • rv.val.2
    have hs : yv ∈ U := by
      simpa only [zero_smul, add_zero] using band_increment_points_mem hm hy rv.property.2.2 he'
        (r := 0) le_rfl (zpow_nonneg (by norm_num) _)
    have ht : yv + rv.val.1 • e' ∈ U :=
      band_increment_points_mem hm hy rv.property.2.2 he' ((zpow_pos (by norm_num) _).trans rv.property.1).le
        rv.property.2.1
    change (f ((y + z) + (3 : ℝ) ^ n • rv.val.2 + rv.val.1 • e') -
        f ((y + z) + (3 : ℝ) ^ n • rv.val.2)) / rv.val.1 =
      (g (yv + rv.val.1 • e') - g yv) / rv.val.1
    have eset (x : Vec d) (hx : x ∈ U) : f (x + z) = g x + vecDot ξ z := eq hx
    rw [show (y + z) + (3 : ℝ) ^ n • rv.val.2 + rv.val.1 • e' = (yv + rv.val.1 • e') + z by
      dsimp only [yv]; abel,
      show (y + z) + (3 : ℝ) ^ n • rv.val.2 = yv + z by dsimp only [yv]; abel, eset _ ht, eset _ hs]
    ring

/-- The arithmetic cell matrix at a translated center reads the translated
shell sample in the origin cell. -/
theorem observation_matrix_cube_translate (M : ABKModel d) (hR : IsRotationInvariant M)
    (n m : ℤ) (hm : n + 2 ≤ m) (z e' : Vec d) (he' : Book.Ch02.vecNorm e' = 1)
    (obs : Observation d n) (p : ℝ) (ω : ℤ → ShellField d) :
    (fun i j ↦ latticeAverage z n (m - 2) (fun y ↦
      powerRankOne p (observationVector M n e' obs z m y ω) i j) : Mat d) =
      fun i j ↦ latticeAverage 0 n (m - 2) (fun y ↦
        powerRankOne p (observationVector M n e' obs 0 m y (ShellField.translateSequence z ω)) i j) := by
  funext i j
  unfold latticeAverage
  congr 1
  apply finsum_mem_congr rfl
  intro b hb
  let y := triadicLatticePoint n b
  have hy : y ∈ cube 0 (m - 2) := by
    rw [cube, zero_vadd]
    exact hb
  change powerRankOne p (observationVector M n e' obs z m (z + y) ω) i j =
    powerRankOne p (observationVector M n e' obs 0 m (0 + y) (ShellField.translateSequence z ω)) i j
  rw [add_comm z y, zero_add, observationVector_cube_translate M hR n m hm z y e' he' hy]

end

end AZCondensed.Slopes
