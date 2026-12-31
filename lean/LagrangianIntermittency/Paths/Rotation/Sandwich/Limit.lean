module

public import LagrangianIntermittency.Paths.Rotation.Sandwich.Compare
public import SpontaneousStochasticity.Viscous.Tests.Uniqueness

/-!
# The one-time Laplace functionals of the rotated diffusion (*Lagrangian intermittency*, Lemma 7.2, 07:13–21)

Two viscous path families whose samples are related by `k̃' = Rᵗ k̃(R ·) R` have the same one-time
Laplace functionals up to the rotation `x ↦ Rᵗ x` of the data: the cube iterates of the sandwich
step (`Compare.lean`) converge to the whole-space functionals (SS), and sandwiching gives equality
for nonnegative data, then for all data by `g = g⁺ − (−g)⁺`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling SpontaneousStochasticity
  SpontaneousStochasticity.Viscous MarkovProcess.Semigroup Filter Topology
open scoped BoundedContinuousFunction

namespace LagrangianIntermittency.Paths

variable {d : ℕ} {γ : ℝ}

private theorem lirotB1_eventually_mem_cube (y : Vec d) :
    ∀ᶠ m : ℕ in atTop, y ∈ openCube (0 : Vec d) (2 * 3 ^ m) := by
  have hp := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 3 by norm_num)
  filter_upwards [hp.eventually_gt_atTop ‖y‖] with m hm i _
  have := (Real.norm_eq_abs (y i) ▸ norm_le_pi_norm y i).trans_lt hm
  simp only [Set.mem_Ioo, Pi.zero_apply, zero_sub, zero_add]
  constructor <;> linarith [abs_lt.1 this]

/-- The `k = 1` cube iterates converge to the whole-space Laplace functional. -/
private theorem lirotB1_tendsto_iterate [NeZero d] (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    {j : OmegaReg d γ} (ν : {v : ℝ // 0 < v}) {L : Vec d → PathLaw d}
    (hL : IsViscousPathFamily hγ j ν L) (lam : PositiveShift) (g : Vec d →ᵇ ℝ) (x : Vec d) :
    Tendsto (fun m : ℕ =>
      viscousCubeIterate hd hγ j ν 0 (r := 2 * 3 ^ m) (by positivity)
        [(lam, restrictBCF (openCube 0 (2 * 3 ^ m)) g)] x) atTop
      (𝓝 (∫ w, Pathtest.pathTest ![(lam : ℝ)] ![g] w ∂(L x).toMeasure)) := by
  have h := tendsto_viscousCubeIterate_integral hd hL x (k := 1) (fun _ => lam) (fun _ => g)
  simp only [List.ofFn_succ, List.ofFn_zero, viscousPathTest_univ] at h
  have e1 : (![(lam : ℝ)] : Fin 1 → ℝ) = fun _ => (lam : ℝ) := by
    funext i; fin_cases i; rfl
  have e2 : (![g] : Fin 1 → Vec d →ᵇ ℝ) = fun _ => g := by
    funext i; fin_cases i; rfl
  rw [e1, e2]
  exact h

private theorem lirotB1_pathTest_rotation_of_nonneg [NeZero d] (hd : 2 ≤ d)
    (hγ : 0 < γ ∧ γ ≤ 1 / 32) {j j' : OmegaReg d γ} (ν : {v : ℝ // 0 < v}) {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hjj' : ∀ x, anchoredStream hγ j' x = matTranspose R * anchoredStream hγ j (matVecMul R x) * R)
    {L L' : Vec d → PathLaw d} (hL : IsViscousPathFamily hγ j ν L)
    (hL' : IsViscousPathFamily hγ j' ν L') (lam : PositiveShift) (g : Vec d →ᵇ ℝ)
    (hg : ∀ x, 0 ≤ g x) (y : Vec d) :
    ∫ w, Pathtest.pathTest ![(lam : ℝ)] ![g] w ∂(L' y).toMeasure =
      ∫ w, Pathtest.pathTest ![(lam : ℝ)] ![g.compContinuous (rotVecMap R)] w
        ∂(L (matVecMul R y)).toMeasure := by
  have hA := lirotB1_tendsto_iterate hd hγ ν hL' lam g y
  have hB := lirotB1_tendsto_iterate hd hγ ν hL lam (g.compContinuous (rotVecMap R)) (matVecMul R y)
  refine le_antisymm ?_ ?_
  · refine le_of_tendsto_of_tendsto hA (hB.comp (tendsto_add_atTop_nat d)) ?_
    filter_upwards [lirotB1_eventually_mem_cube y] with m hm
    exact lirotB1_cubeIterate_le hd hγ ν hR hjj' lam g hg m hm
  · have hjj'' : ∀ x, anchoredStream hγ j x = matTranspose (matTranspose R) *
        anchoredStream hγ j' (matVecMul (matTranspose R) x) * matTranspose R := fun x => by
      rw [hjj' (matVecMul (matTranspose R) x), matVecMul_matVecMul_transpose hR]
      change _ = R * (matTranspose R * _ * R) * matTranspose R
      calc _ = (R * matTranspose R) * anchoredStream hγ j x * (R * matTranspose R) := by
            rw [orthogonal_mul_transpose hR, Matrix.one_mul, Matrix.mul_one]
        _ = _ := by simp only [Matrix.mul_assoc]
    have hdata : (g.compContinuous (rotVecMap R)).compContinuous (rotVecMap (matTranspose R)) = g := by
      ext x
      change g (matVecMul (matTranspose R) (matVecMul R x)) = g x
      rw [matVecMul_transpose_matVecMul hR]
    refine le_of_tendsto_of_tendsto hB (hA.comp (tendsto_add_atTop_nat d)) ?_
    filter_upwards [lirotB1_eventually_mem_cube (matVecMul R y)] with m hm
    have h := lirotB1_cubeIterate_le hd hγ ν (orthogonal_transpose_mem hR) hjj'' lam
      (g.compContinuous (rotVecMap R)) (fun x => hg _) m hm
    rwa [hdata, matVecMul_transpose_matVecMul hR] at h

private theorem lirotB1_pos (lam : PositiveShift) : ∀ i : Fin 1, 0 < (![(lam : ℝ)] : Fin 1 → ℝ) i :=
  fun i => by fin_cases i; exact lam.2

private theorem lirotB1_integrableOn (lam : PositiveShift) (f : Vec d →ᵇ ℝ)
    (w : MarkovProcess.ContinuousPath (Vec d)) :
    MeasureTheory.IntegrableOn (fun s : Fin 1 → ℝ => Pathtest.pathTestWeight ![(lam : ℝ)] s *
      Pathtest.pathTestProduct ![f] w s) (Set.Ici 0) := by
  refine Integrable.mono' ((Pathtest.integrableOn_pathTestWeight _ (lirotB1_pos lam)).mul_const
    (∏ i, ‖(![f] : Fin 1 → Vec d →ᵇ ℝ) i‖)) ((Pathtest.continuous_pathTestWeight _).mul
      ((Pathtest.continuous_pathTestProduct _).comp
        (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s => ?_)
  rw [norm_mul, Real.norm_eq_abs (Pathtest.pathTestWeight _ s),
    abs_of_nonneg (show 0 ≤ Pathtest.pathTestWeight _ s from (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_left (Pathtest.norm_pathTestProduct_le _ w s) (Real.exp_pos _).le

private theorem lirotB1_integral_pathTest_sub (μ : Measure (MarkovProcess.ContinuousPath (Vec d)))
    [IsProbabilityMeasure μ] (lam : PositiveShift) (f₁ f₂ : Vec d →ᵇ ℝ) :
    ∫ w, Pathtest.pathTest ![(lam : ℝ)] ![f₁ - f₂] w ∂μ =
      ∫ w, Pathtest.pathTest ![(lam : ℝ)] ![f₁] w ∂μ -
        ∫ w, Pathtest.pathTest ![(lam : ℝ)] ![f₂] w ∂μ := by
  have hint (f : Vec d →ᵇ ℝ) : Integrable (Pathtest.pathTest ![(lam : ℝ)] ![f]) μ :=
    Integrable.of_bound (C := ∏ i, ‖(![f] : Fin 1 → Vec d →ᵇ ℝ) i‖ / (![(lam : ℝ)] : Fin 1 → ℝ) i)
      (Pathtest.continuous_pathTest _ (lirotB1_pos lam) _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => Pathtest.norm_pathTest_le _ (lirotB1_pos lam) _ w)
  rw [← integral_sub (hint f₁) (hint f₂)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only [Pathtest.pathTest]
  rw [← integral_sub (lirotB1_integrableOn lam f₁ w) (lirotB1_integrableOn lam f₂ w)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  simp only [Pathtest.pathTestProduct, Fin.prod_univ_one, BoundedContinuousFunction.coe_sub,
    Pi.sub_apply, Matrix.cons_val_zero, mul_sub]

/-- B1.4: the one-time Laplace functionals of the two families agree up to the rotation `Rᵗ` of
the data (07:13–21). -/
theorem lirotB1_pathTest_rotation [NeZero d] (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    {j j' : OmegaReg d γ} (ν : {v : ℝ // 0 < v}) {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hjj' : ∀ x, anchoredStream hγ j' x = matTranspose R * anchoredStream hγ j (matVecMul R x) * R)
    {L L' : Vec d → PathLaw d} (hL : IsViscousPathFamily hγ j ν L)
    (hL' : IsViscousPathFamily hγ j' ν L') (lam : PositiveShift) (g : Vec d →ᵇ ℝ) (y : Vec d) :
    ∫ w, Pathtest.pathTest ![(lam : ℝ)] ![g] w ∂(L' y).toMeasure =
      ∫ w, Pathtest.pathTest ![(lam : ℝ)] ![g.compContinuous (rotVecMap R)] w
        ∂(L (matVecMul R y)).toMeasure := by
  have hg : g = g⁺ - (-g)⁺ := by
    ext x
    simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply, BoundedContinuousFunction.coe_posPart,
      BoundedContinuousFunction.coe_neg]
    simp only [Pi.posPart_apply, Pi.neg_apply]
    exact (posPart_sub_negPart (g x)).symm
  have hgR : g.compContinuous (rotVecMap R) =
      g⁺.compContinuous (rotVecMap R) - (-g)⁺.compContinuous (rotVecMap R) := by
    conv_lhs => rw [hg]
    rfl
  have h1 := lirotB1_pathTest_rotation_of_nonneg hd hγ ν hR hjj' hL hL' lam g⁺
    (fun x => posPart_nonneg _) y
  have h2 := lirotB1_pathTest_rotation_of_nonneg hd hγ ν hR hjj' hL hL' lam (-g)⁺
    (fun x => posPart_nonneg _) y
  conv_lhs => rw [hg, lirotB1_integral_pathTest_sub, h1, h2]
  rw [hgR, lirotB1_integral_pathTest_sub]

end LagrangianIntermittency.Paths
