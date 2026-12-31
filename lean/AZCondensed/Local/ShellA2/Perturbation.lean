module

public import AZCondensed.Local.ShellB.ComparisonData
public import AZCondensed.Frozen.Defs.homogenizationError
public import AZCondensed.Frozen.Defs.IsUniformlyElliptic
public import AZCondensed.Frozen.Defs.coeffField
public import AZCondensed.Frozen.Defs.sigmaBar
public import Algsuperdiff.Section3.Cutoff.Control
public import Algsuperdiff.Section3.Provider.Stream.ShellSum
public import Algsuperdiff.Section3.Provider.Stream.ShellDerivativeControl
public import AZCondensed.Defs.Interface.MatrixNorms
public import Homogenization.Sobolev.WeakDerivatives
import AZCondensed.Homogenization.Inputs.PerturbationEstimates
import AZCondensed.Model.Series.ShellSeries
import AZCondensed.Model.Basic.Domains
import AZCondensed.Frozen.coeffField_isUniformlyElliptic
import AZCondensed.Prelim.Grid.Partition
import AZCondensed.Prelim.Cubes.Geometry
import Algsuperdiff.Section4.Provider.Annular.LatticeCover
import Algsuperdiff.Section5.Support.ShellPerturbation

/-! Skew perturbation on a cutoff cell by the finite fresh-shell increment. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section3.Provider.Stream Algsuperdiff.Section4.Provider.Annular
open Algsuperdiff.Section5.Support
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace AZCondensed.Local

variable {d : ℕ}

private theorem fresh_essSup_le {R : Set (Vec d)} (hR : MeasurableSet R) {f : Vec d → ℝ}
    {B : ℝ} (h : ∀ y ∈ R, f y ≤ B) :
    essSup (fun y ↦ ENNReal.ofReal (f y)) (volume.restrict R) ≤ ENNReal.ofReal B :=
  essSup_le_of_ae_le _ (ae_restrict_of_forall_mem hR fun y hy ↦ ENNReal.ofReal_le_ofReal (h y hy))

private theorem fresh_perturbation_norms_le (z z₀ : Vec d) (L m : ℤ)
    (hsub : cube z L ⊆ cube z₀ m) (K : ShellField d) :
    let R := cube z L
    let T := ShellField.translate z₀ K
    matrixFieldLInf R K ≤ ENNReal.ofReal (Cutoff.localCubeControl m T) ∧
    matrixDerivativeLInf R K.deriv ≤ ENNReal.ofReal (localCubeDerivNorm m T) ∧
    matrixSecondDerivativeLInf R K.secondDeriv ≤ ENNReal.ofReal (localCubeSecondDerivNorm m T) := by
  intro R T
  have hR := (Model.cube_isDomain z L).1.measurableSet
  refine ⟨fresh_essSup_le hR ?_, fresh_essSup_le hR ?_, fresh_essSup_le hR ?_⟩
  · intro y hy
    have hym : y - z₀ ∈ openCubeSet (originCube d m) := by
      have hh := hsub hy
      rwa [cube, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] at hh
    have hh := matrixOperatorNorm_le_localCubeControl_cubeSet m T
      (openCubeSet_subset_cubeSet _ hym)
    change matrixOperatorNorm (K (y - z₀ + z₀)) ≤ _ at hh
    rwa [sub_add_cancel] at hh
  · exact fun y hy ↦ matrixDerivativeNorm_deriv_le_localCubeDerivNorm_at z₀ m K (hsub hy)
  · exact fun y hy ↦ matrixSecondDerivativeNorm_secondDeriv_le_localCubeSecondDerivNorm_at z₀ m K (hsub hy)

private theorem fresh_shell_memLp_top (z : Vec d) (L : ℤ) (K : ShellField d) :
    MemLp (fun x ↦ K x) ⊤ (volume.restrict (cube z L)) := by
  have hQ := Model.cube_isDomain z L
  have hc : Continuous (fun x ↦ ‖K x‖) := K.contDiff_two.continuous.norm
  obtain ⟨B, hB⟩ := (hQ.2.1.isCompact_closure.image hc).bddAbove
  exact memLp_top_of_bound K.contDiff_two.continuous.aestronglyMeasurable B
    (ae_restrict_of_forall_mem hQ.1.measurableSet fun y hy ↦ hB ⟨y, subset_closure hy, rfl⟩)

private theorem fresh_shell_weakDeriv (z : Vec d) (L : ℤ) (K : ShellField d) (i j l : Fin d) :
    HasWeakPartialDerivOn (cube z L) l (fun x ↦ K x i j)
      (fun x ↦ K.deriv x (basisVec l) i j) := by
  let π : Mat d →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ Fin d → ℝ) i)
  have h := HasWeakPartialDerivOn.of_contDiff (U := cube z L) (i := l)
    (π.contDiff.comp (K.contDiff_two.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)))
  have he : (fun x ↦ fderiv ℝ (π ∘ K) x (basisVec l)) =
      fun x ↦ K.deriv x (basisVec l) i j := by
    funext x
    rw [(π.hasFDerivAt.comp x (K.hasFDerivAt x)).fderiv]
    rfl
  exact Eq.mp (congrArg (HasWeakPartialDerivOn (cube z L) l (π ∘ K)) he) h

private theorem fresh_cell_perturbation_le_of_inputs (_hd : 2 ≤ d)
    (atomPerturb :
    ∃ C : ℝ, 0 < C ∧
    ∀ (z : Vec d) (m : ℤ) (a : CoeffField d) (ν σ J : ℝ),
      0 < ν → 0 < σ → 64 ≤ J →
      IsUniformlyElliptic (cube z m) a →
      (∀ᵐ x ∂volume.restrict (cube z m), symmPart (a x) = ν • (1 : Mat d)) →
    ∀ (H : CoeffField d) (D : Vec d → ShellField.MatrixDerivative d)
      (DD : Vec d → ShellField.MatrixSecondDerivative d),
      (∀ᵐ x ∂volume.restrict (cube z m), matTranspose (H x) = -H x) →
      MemLp H ⊤ (volume.restrict (cube z m)) →
      MemLp D ⊤ (volume.restrict (cube z m)) →
      MemLp DD ⊤ (volume.restrict (cube z m)) →
      (∀ i j l, HasWeakPartialDerivOn (cube z m) l (fun x ↦ H x i j)
        (fun x ↦ D x (basisVec l) i j)) →
      (∀ i j l r, HasWeakPartialDerivOn (cube z m) r (fun x ↦ D x (basisVec l) i j)
        (fun x ↦ DD x (basisVec r) (basisVec l) i j)) →
      let t := ENNReal.ofReal (homogenizationError z m (1 / J) a σ) +
        ENNReal.ofReal σ⁻¹ * (matrixFieldLInf (cube z m) H +
          ENNReal.ofReal ((3 : ℝ) ^ m) * matrixDerivativeLInf (cube z m) D +
          ENNReal.ofReal ((3 : ℝ) ^ (2 * m)) * matrixSecondDerivativeLInf (cube z m) DD)
      ENNReal.ofReal (homogenizationError z m (1 / 16) (fun x ↦ a x + H x) σ) ≤
        ENNReal.ofReal C * t * (1 + t) ^ (2 : ℕ)) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (M : ABKModel d) (z z₀ : Vec d) (L m : ℤ), L < m → cube z L ⊆ cube z₀ m →
    ∀ (J : ℝ), 64 ≤ J →
    ∀ ω : ℤ → ShellField d, Cutoff.LowerTailGood ω →
      let K := shellIncrement ω L m
      let T := ShellField.translate z₀ K
      let σ := sigmaBar M L
      let E := homogenizationError z L (1 / J) (coeffField M.nu L ω) σ
      let κ := σ⁻¹ * (Cutoff.localCubeControl m T + (3 : ℝ) ^ L * localCubeDerivNorm m T +
        (3 : ℝ) ^ (2 * L) * localCubeSecondDerivNorm m T)
      ENNReal.ofReal (homogenizationError z L (1 / 16) (coeffField M.nu m ω) σ) ≤
        ENNReal.ofReal C * ENNReal.ofReal (E + κ) * (1 + ENNReal.ofReal (E + κ)) ^ (2 : ℕ) := by
  obtain ⟨C, hC, HC⟩ := atomPerturb
  refine ⟨C, hC, ?_⟩
  intro M z z₀ L m hLm hsub J hJ ω hω K T σ E κ
  let R := cube z L
  let a := coeffField M.nu L ω
  have hR := Model.cube_isDomain z L
  have hσ : 0 < σ := (Annealed.sigmaBar M L).2
  obtain ⟨_, h1, h2, _, hDD⟩ := centered_shell_weak_derivs z L m ω
  have hK0 := fresh_shell_memLp_top z L K
  have hD := fresh_shell_weakDeriv z L K
  have hskew : ∀ᵐ x ∂volume.restrict R, matTranspose (K x) = -K x := by
    exact ae_of_all _ fun x ↦ by
      rw [show K x = Cutoff.finiteShellIncrement ω L m x from shellIncrement_apply _ _ _ _]
      exact Cutoff.finiteShellIncrement_skew ω L m x
  have hsum : (fun x ↦ a x + K x) = (fun x ↦ coeffField M.nu m ω x) := by
    funext x
    have h := Cutoff.cutoff_sub_cutoff_eq_finiteShellIncrement ⟨ω, hω⟩ hLm.le x
    rw [shellIncrement_apply, ← h]
    simp only [a, coeffField, dite_eq_left hω, Cutoff.coefficientCutoff_apply]
    abel
  have H := HC z L a M.nu σ J M.nu_pos hσ hJ
    (coeffField_isUniformlyElliptic M.nu_pos L ω hR.2.1)
    (ae_of_all _ ((Model.shell_series_ae M).2 ω L).2) K K.deriv K.secondDeriv hskew hK0 h1 h2 hD hDD
  rw [hsum] at H
  obtain ⟨hF, hF', hF''⟩ := fresh_perturbation_norms_le z z₀ L m hsub K
  have hκ : ENNReal.ofReal σ⁻¹ * (matrixFieldLInf R K +
        ENNReal.ofReal ((3 : ℝ) ^ L) * matrixDerivativeLInf R K.deriv +
        ENNReal.ofReal ((3 : ℝ) ^ (2 * L)) * matrixSecondDerivativeLInf R K.secondDeriv) ≤
      ENNReal.ofReal κ := by
    have ha := Cutoff.localCubeControl_nonneg m T
    have hb := localCubeDerivNorm_nonneg m T
    have hc := localCubeSecondDerivNorm_nonneg m T
    refine (mul_le_mul' le_rfl (add_le_add (add_le_add hF (mul_le_mul' le_rfl hF'))
      (mul_le_mul' le_rfl hF''))).trans_eq ?_
    dsimp only [κ]
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (3 : ℝ) ^ L),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (3 : ℝ) ^ (2 * L)),
      ← ENNReal.ofReal_add ha (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hσ.le)]
  have he : 0 ≤ E := Real.sqrt_nonneg _
  have hκ0 : 0 ≤ κ :=
    mul_nonneg (inv_nonneg.mpr hσ.le) (add_nonneg
      (add_nonneg (Cutoff.localCubeControl_nonneg m T) (by
        exact mul_nonneg (by positivity) (localCubeDerivNorm_nonneg m T)))
      (mul_nonneg (by positivity) (localCubeSecondDerivNorm_nonneg m T)))
  have ht := add_le_add (le_refl (ENNReal.ofReal E)) hκ
  rw [← ENNReal.ofReal_add he hκ0] at ht
  exact H.trans (mul_le_mul' (mul_le_mul' le_rfl ht) (pow_le_pow_left' (add_le_add le_rfl ht) _))

/-- Equation (7.14). On a cutoff cell of the comparison window, adding the fresh shells gives the
full coefficient, with error bounded by the cubic comparison expression. -/
theorem fresh_comparison_perturbation_le_of_inputs (_hd : 2 ≤ d) (J : ℕ) (hJ : 64 ≤ J)
    (atomPerturb :
    ∃ C : ℝ, 0 < C ∧
    ∀ (z : Vec d) (m : ℤ) (a : CoeffField d) (ν σ J : ℝ),
      0 < ν → 0 < σ → 64 ≤ J →
      IsUniformlyElliptic (cube z m) a →
      (∀ᵐ x ∂volume.restrict (cube z m), symmPart (a x) = ν • (1 : Mat d)) →
    ∀ (H : CoeffField d) (D : Vec d → ShellField.MatrixDerivative d)
      (DD : Vec d → ShellField.MatrixSecondDerivative d),
      (∀ᵐ x ∂volume.restrict (cube z m), matTranspose (H x) = -H x) →
      MemLp H ⊤ (volume.restrict (cube z m)) →
      MemLp D ⊤ (volume.restrict (cube z m)) →
      MemLp DD ⊤ (volume.restrict (cube z m)) →
      (∀ i j l, HasWeakPartialDerivOn (cube z m) l (fun x ↦ H x i j)
        (fun x ↦ D x (basisVec l) i j)) →
      (∀ i j l r, HasWeakPartialDerivOn (cube z m) r (fun x ↦ D x (basisVec l) i j)
        (fun x ↦ DD x (basisVec r) (basisVec l) i j)) →
      let t := ENNReal.ofReal (homogenizationError z m (1 / J) a σ) +
        ENNReal.ofReal σ⁻¹ * (matrixFieldLInf (cube z m) H +
          ENNReal.ofReal ((3 : ℝ) ^ m) * matrixDerivativeLInf (cube z m) D +
          ENNReal.ofReal ((3 : ℝ) ^ (2 * m)) * matrixSecondDerivativeLInf (cube z m) DD)
      ENNReal.ofReal (homogenizationError z m (1 / 16) (fun x ↦ a x + H x) σ) ≤
        ENNReal.ofReal C * t * (1 + t) ^ (2 : ℕ)) :
  ∃ C : ℝ≥0, ∀ (M : ABKModel d) (z x : Vec d) (m i L : ℤ), L < i → i ≤ m →
    ∀ hx : x ∈ cube z (m - 2), cube x i ⊆ cube z m →
    ∀ (ω : ℤ → ShellField d), Cutoff.LowerTailGood ω →
    ∀ (η ξ : Vec d), euclideanNorm ξ = 1 →
    let q := freshComparisonWindow z x m i
    let Z := ENNReal.ofReal (freshComparisonError M J z x m i L hx ω η ξ)
    ∀ j ∈ cellIndex d L q.2,
      let y := q.1 + (3 : ℝ) ^ L • fun a ↦ (j a : ℝ)
      let E := homogenizationError y L (1 / 16) (coeffField M.nu m ω) (sigmaBar M L)
      E = homogenizationError y L (1 / 16)
        (fun y ↦ coeffField M.nu L ω y + ShellField.sum (Finset.Ioc L m) ω y) (sigmaBar M L) ∧
      ENNReal.ofReal E ≤ (C : ℝ≥0∞) * Z * (1 + Z) ^ (2 : ℕ) := by
  obtain ⟨C, hC, HC⟩ := fresh_cell_perturbation_le_of_inputs _hd atomPerturb
  refine ⟨C.toNNReal, ?_⟩
  intro M z x m i L hLi him hx hS ω hω η ξ hξ q Z j hj y E
  let f (z' : Vec d) (k : ℤ) := fun j' : {j' // j' ∈ cellIndex d L k} ↦
    homogenizationError (z' + (3 : ℝ) ^ L • fun a ↦ (j'.1 a : ℝ)) L (1 / (J : ℝ))
      (coeffField M.nu L ω) (sigmaBar M L)
  have hLq : L ≤ q.2 := by dsimp [q, freshComparisonWindow]; split_ifs <;> omega
  have hR : cube y L ⊆ cube q.1 q.2 := by
    refine (Prelim.cube_subset_cube_iff hLq _ _).2 ?_
    have h := Prelim.latticePoint_margin hLq hj
    change 2 * ‖(q.1 + triadicLatticePoint L j) - q.1‖ ≤ _
    rwa [add_sub_cancel_left]
  refine ⟨?_, ?_⟩
  · have he : (fun y ↦ coeffField M.nu m ω y) =
        fun y ↦ coeffField M.nu L ω y + ShellField.sum (Finset.Ioc L m) ω y := by
      funext y
      have h := Cutoff.cutoff_sub_cutoff_eq_finiteShellIncrement ⟨ω, hω⟩ (show L ≤ m by omega) y
      change coeffField M.nu m ω y = coeffField M.nu L ω y + shellIncrement ω L m y
      rw [shellIncrement_apply, ← h]
      simp only [coeffField, dite_eq_left hω, Cutoff.coefficientCutoff_apply]
      abel
    exact congrArg (fun a ↦ homogenizationError y L (1 / 16) a (sigmaBar M L)) he
  · have hf : (cellIndex d L q.2).Finite :=
      Set.finite_of_ncard_ne_zero (by rw [Prelim.ncard_cellIndex hLq]; positivity)
    let : Finite {j' // j' ∈ cellIndex d L q.2} := hf
    have hu : f q.1 q.2 ⟨j, hj⟩ ≤ ⨆ j', f q.1 q.2 j' :=
      le_ciSup (Finite.bddAbove_range _) _
    have hv : f q.1 q.2 ⟨j, hj⟩ + freshShellDerivativeNorm M z L m ω ≤
        freshComparisonError M J z x m i L hx ω η ξ := by
      have habs : 0 ≤ euclideanNorm (η - ξ) := euclideanNorm_nonneg _
      have hosc := oscillationScaled_nonneg q.2 (cube q.1 q.2)
        (fun y ↦ harmonicCubeFun M z m ω η y - vecDot η y)
      have hr := mul_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (-q.2))
        (normalizedL2On_nonneg (cube q.1 q.2)
          (ZeroTraceSobolev.toL2 (freshComparisonHarmonicDefect M z x m i hx ω η)))
      change _ ≤ freshShellDerivativeNorm M z L m ω +
        max (⨆ j', f q.1 q.2 j') (⨆ j', f x i j') + _ + _ + _
      linarith only [hu, le_max_left (⨆ j', f q.1 q.2 j') (⨆ j', f x i j'), habs, hosc, hr]
    have H := HC M y z L m (by omega) (hR.trans (freshComparisonWindow_subset z x m i hx))
      (J : ℝ) (by exact_mod_cast hJ) ω hω
    have hh := ENNReal.ofReal_le_ofReal hv
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal C hC.le]
    exact H.trans (mul_le_mul' (mul_le_mul' le_rfl hh)
      (pow_le_pow_left' (add_le_add le_rfl hh) _))

end AZCondensed.Local
