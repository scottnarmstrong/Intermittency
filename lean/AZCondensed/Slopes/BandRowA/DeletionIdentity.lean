module

public import AZCondensed.Frozen.Defs.topFreshProduct
import AZCondensed.Prelim.DirichletMap.Linearity
import AZCondensed.Frozen.eq_solution_iff
import AZCondensed.Model.Series.Realization
import AZCondensed.Prelim.Cubes.Geometry
import Homogenization.PDE.DirichletRHS
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Single-shell deletion in the fresh product

The zero shell keeps one factor fixed, and the change in the other is the
Dirichlet response to the deleted shell alone. The additivity proof uses the
finite forcing sum in the definition in the paper.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal BigOperators Matrix.Norms.Elementwise

namespace AZCondensed.Slopes

noncomputable section

variable {d : ℕ}

/-- The product (P^{(l)}), formed by setting the shell at (l) to zero. -/
@[expose] def topFreshProductDeleteShell (M : ABKModel d) (z z' : Vec d) (m L c l : ℤ)
    (ω : ℤ → ShellField d) : Mat d :=
  topFreshProduct M z z' m L c (Function.update ω l (ShellField.zero d))

private theorem const_solution_slope_zero [NeZero d] {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U) (σ : ℝ)
    (ha : IsUniformlyElliptic U (fun _ ↦ σ • (1 : Mat d)))
    (f : VectorL2 U) (ξ : Vec d) :
    solutionZeroTrace U hU _ ha ξ f = solutionZeroTrace U hU _ ha 0 f := by
  let G := fun u : ZeroTraceSobolev U ↦ hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient u)
  let w := solutionZeroTrace U hU _ ha ξ f
  apply (eq_solution_iff U hU _ ha 0 f w).2
  intro v
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU.2.measure_lt_top.ne
  obtain ⟨v₀, -, hv⟩ := Model.exists_h10Function_of_isOpen hU.1 v
  have hvG : G v =ᵐ[volume.restrict U] v₀.toH1Function.grad := by
    filter_upwards [v₀.toH1Function.coeFn_gradToHilbertVectorL2,
      coeFn_hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v)] with y h₁ h₂
    change hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) y = _
    rw [h₂, ← hv, h₁]
    rfl
  have hzero : (∫ y in U, vecDot (σ • ξ) (G v y)) = 0 :=
    (integral_congr_ae (hvG.mono fun _ hy ↦ congrArg (vecDot (σ • ξ)) hy)).trans
      (integral_vecDot_const_zeroTraceGrad_eq_zero v₀ (σ • ξ))
  have hi (a b : VectorL2 U) : Integrable (fun y ↦ vecDot (a y) (b y)) (volume.restrict U) := by
    apply integrable_finsetSum
    intro i _
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp_memLp'
      (Lp.memLp a)).integrable_mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp_memLp' (Lp.memLp b))
  have h := (eq_solution_iff U hU _ ha ξ f w).1 rfl v
  change (∫ y in U, vecDot (matVecMul (σ • (1 : Mat d)) (ξ + G w y)) (G v y)) = _ at h
  change (∫ y in U, vecDot (matVecMul (σ • (1 : Mat d)) (0 + G w y)) (G v y)) = _
  have hone (ζ : Vec d) : matVecMul (1 : Mat d) ζ = ζ := Matrix.one_mulVec ζ
  simp only [smul_matVecMul, hone, zero_add] at h ⊢
  have hsplit (y : Vec d) : vecDot (σ • (ξ + G w y)) (G v y) =
      vecDot (σ • ξ) (G v y) + σ * vecDot (G w y) (G v y) := by
    rw [smul_add, vecDot_add_left, vecDot_smul_left σ (G w y)]
  have hconst : Integrable (fun y ↦ vecDot (σ • ξ) (G v y)) (volume.restrict U) := by
    apply integrable_finsetSum
    intro i _
    exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp_memLp'
      (Lp.memLp (G v))).integrable (by norm_num)).const_mul ((σ • ξ) i)
  simp_rw [hsplit] at h
  rw [integral_add hconst ((hi (G w) (G v)).const_mul σ), hzero, zero_add] at h
  simpa only [vecDot_smul_left] using h

private theorem freshSolution_add_of_shellSum (M : ABKModel d) (x : Vec d) (m : ℤ) (g : ℕ)
    (ω ω₁ ω₂ : ℤ → ShellField d)
    (he : ∀ y, ShellField.sum (Finset.Ioc (m - (g : ℤ)) m) ω y =
      ShellField.sum (Finset.Ioc (m - (g : ℤ)) m) ω₁ y +
      ShellField.sum (Finset.Ioc (m - (g : ℤ)) m) ω₂ y)
    (ξ : Vec d) :
    freshSolutionZeroTrace M x m g ω ξ =
      freshSolutionZeroTrace M x m g ω₁ ξ + freshSolutionZeroTrace M x m g ω₂ ξ := by
  have := neZero_of_model M
  unfold freshSolutionZeroTrace
  dsimp only
  conv_rhs =>
    lhs
    rw [const_solution_slope_zero, ← one_smul ℝ (solutionZeroTrace _ _ _ _ 0 _)]
  rw [← (DirichletMap.solution_smul_add (d := d) _ _ (1 : ℝ) 0 ξ _ _).1]
  simp only [one_smul, smul_zero, zero_add]
  rw [← MemLp.toLp_add]
  congr 1
  apply MemLp.toLp_congr
  filter_upwards with y
  rw [Pi.add_apply, he y]
  exact Matrix.add_mulVec _ _ _

private theorem freshSolution_congr_shellSum (M : ABKModel d) (x : Vec d) (m : ℤ) (g : ℕ)
    (ω ω' : ℤ → ShellField d)
    (he : ∀ y, ShellField.sum (Finset.Ioc (m - (g : ℤ)) m) ω y =
      ShellField.sum (Finset.Ioc (m - (g : ℤ)) m) ω' y)
    (ξ : Vec d) :
    freshSolutionZeroTrace M x m g ω ξ = freshSolutionZeroTrace M x m g ω' ξ := by
  unfold freshSolutionZeroTrace
  dsimp only
  congr 1
  apply MemLp.toLp_congr
  filter_upwards with y
  rw [he y]

private theorem freshPair_update (M : ABKModel d) (x z : Vec d) (m L l : ℤ)
    (hLm : L ≤ m) (hcell : cube z (L - 2) ⊆ cube x m)
    (ω : ℤ → ShellField d) :
    let ω₀ := Function.update ω l (ShellField.zero d)
    let ωl := Function.update (fun _ : ℤ ↦ ShellField.zero d) l (ω l)
    freshPairMatrix M x z m L ω - freshPairMatrix M x z m L ω₀ =
      if L < l ∧ l ≤ m then volumeAverageMat (cube z (L - 2))
        (freshTensor M x m (m - L).toNat ωl) else 0 := by
  classical
  intro ω₀ ωl
  let g := (m - L).toNat
  have hg : m - (g : ℤ) = L := by dsimp [g]; omega
  by_cases hl : L < l ∧ l ≤ m
  · rw [ite_eq_left hl]
    have hsplit (y : Vec d) : ShellField.sum (Finset.Ioc (m - (g : ℤ)) m) ω y =
        ShellField.sum (Finset.Ioc (m - (g : ℤ)) m) ωl y +
        ShellField.sum (Finset.Ioc (m - (g : ℤ)) m) ω₀ y := by
      simp only [ShellField.sum_apply, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k = l
      · subst k
        simp [ωl, ω₀]
      · simp [ωl, ω₀, Function.update_of_ne hk]
    ext i j
    let V := cube x m
    let D := cube z (L - 2)
    let G := (hilbertVectorL2ToVectorL2 (U := V)).comp ZeroTraceSobolev.gradient
    let v := G (freshSolutionZeroTrace M x m g ωl (Pi.single j 1))
    let w := G (freshSolutionZeroTrace M x m g ω₀ (Pi.single j 1))
    have hsol := freshSolution_add_of_shellSum M x m g ω ωl ω₀ hsplit (Pi.single j 1)
    have hae : (fun y ↦ freshTensor M x m g ω y i j) =ᵐ[volume.restrict D]
        fun y ↦ v y i + w y i := by
      apply ae_mono (Measure.restrict_mono hcell le_rfl)
      filter_upwards [Lp.coeFn_add v w] with y hy
      change G (freshSolutionZeroTrace M x m g ω (Pi.single j 1)) y i = _
      rw [hsol, map_add, hy, Pi.add_apply]
      rfl
    have : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.2
      ((Model.cube_isDomain z (L - 2)).2.1.measure_lt_top.ne)
    have hint (f : VectorL2 V) : Integrable (fun y ↦ f y i) (volume.restrict D) := by
      apply memLp_one_iff_integrable.mp
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp_memLp'
        ((Lp.memLp f).mono_measure (Measure.restrict_mono hcell le_rfl))).mono_exponent
          (by norm_num)
    change ((1 : Mat d) i j + volumeAverage D (fun y ↦ freshTensor M x m g ω y i j)) -
      ((1 : Mat d) i j + volumeAverage D (fun y ↦ w y i)) = volumeAverage D (fun y ↦ v y i)
    unfold volumeAverage
    rw [integral_congr_ae hae, integral_add (hint v) (hint w)]
    ring
  · rw [ite_eq_right hl]
    have hs (y : Vec d) : ShellField.sum (Finset.Ioc (m - (g : ℤ)) m) ω y =
        ShellField.sum (Finset.Ioc (m - (g : ℤ)) m) ω₀ y := by
      simp only [ShellField.sum_apply]
      apply Finset.sum_congr rfl
      intro k hk
      have hkl : k ≠ l := by
        rintro rfl
        exact hl (hg ▸ Finset.mem_Ioc.mp hk)
      rw [show ω₀ k = ω k from Function.update_of_ne hkl _ _]
    suffices freshTensor M x m g ω = freshTensor M x m g ω₀ by
      exact sub_eq_zero.mpr (congrArg (fun T ↦ 1 + volumeAverageMat (cube z (L - 2)) T) this)
    funext y i j
    unfold freshTensor
    rw [freshSolution_congr_shellSum M x m g ω ω₀ hs]

private theorem inner_cube_subset {m L : ℤ} (hLm : L ≤ m) {x z : Vec d}
    (hz : z ∈ cube x (m - 2)) : cube z (L - 2) ⊆ cube x m := by
  rw [Prelim.cube_subset_cube_iff (by omega)]
  have hs := (Prelim.mem_cube_iff_coord.mp hz)
  have he : (3 : ℝ) ^ m = 9 * (3 : ℝ) ^ (m - 2) := by
    rw [show m = m - 2 + 2 by omega, zpow_add₀ (by norm_num)]
    norm_num
    ring
  have hp : (3 : ℝ) ^ (L - 2) ≤ (3 : ℝ) ^ (m - 2) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hnorm : ‖z - x‖ ≤ (1 / 2) * (3 : ℝ) ^ (m - 2) :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using (hs i).le
  linarith only [hnorm, he, hp, zpow_pos (by norm_num : (0 : ℝ) < 3) (m - 2)]

/-- The two deletion identities in the proof of Proposition 8.4. Each affected factor is expressed
using the fresh response supported on the singleton shell, with the original diffusivity
normalization. -/
theorem topFreshProduct_sub_deleteShell (M : ABKModel d) (z z' : Vec d) (m L c l : ℤ)
    (hcL : c ≤ L) (hLm : L ≤ m) (hz : z ∈ cube 0 (m - 2))
    (hz' : z' ∈ cube z (L - 2)) (hcl : c < l) (hlm : l ≤ m)
    (ω : ℤ → ShellField d) :
    let ωl := Function.update (fun _ : ℤ ↦ ShellField.zero d) l (ω l)
    topFreshProduct M z z' m L c ω - topFreshProductDeleteShell M z z' m L c l ω =
      if L < l then
        freshPairMatrix M z z' L c ω * volumeAverageMat (cube z (L - 2))
          (freshTensor M 0 m (m - L).toNat ωl)
      else
        volumeAverageMat (cube z' (c - 2)) (freshTensor M z L (L - c).toNat ωl) *
          freshPairMatrix M 0 z m L ω := by
  intro ωl
  let ω₀ := Function.update ω l (ShellField.zero d)
  have h₁ := freshPair_update M z z' L c l hcL (inner_cube_subset hcL hz') ω
  have h₂ := freshPair_update M 0 z m L l hLm (inner_cube_subset hLm hz) ω
  dsimp only at h₁ h₂
  unfold topFreshProductDeleteShell topFreshProduct
  change _ - freshPairMatrix M z z' L c ω₀ * freshPairMatrix M 0 z m L ω₀ = _
  by_cases hl : L < l
  · rw [ite_eq_right (not_and_of_not_right _ (not_le_of_gt hl))] at h₁
    rw [ite_eq_left ⟨hl, hlm⟩] at h₂
    rw [ite_eq_left hl, ← sub_eq_zero.mp h₁, ← mul_sub, h₂]
  · rw [ite_eq_right (not_and_of_not_left _ hl)] at h₂
    rw [ite_eq_left ⟨hcl, not_lt.mp hl⟩] at h₁
    rw [ite_eq_right hl, ← sub_eq_zero.mp h₂, ← sub_mul, h₁]

end
end AZCondensed.Slopes
