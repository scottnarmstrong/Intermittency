module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cellOf
public import ScalarMultifractal.Dimension.Local.Setting.Objects
import AnomalousScaling.Exports.ABKCellP3
import AnomalousScaling.Exports.ShellPolish
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Weighted.Defs.ShellSums
import AnomalousScaling.Weighted.Shells.Tails
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Exponents.Dimension.Kernel
import IntermittentField.Exponents.Projections.ShellWeights
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Independence.Integration
import ScalarMultifractal.Cells.Cover

/-! # The shells above the cells of distinct scales (Lemma 5.6, (iii) and last assertion)

Source: `sections/05-dimension.tex:242`. The cells of distinct scales contain a common point `x` in
their closures. For `k > l + 2` the window `W_Q` of a cell `Q` of scale `l` lies in the neighbourhood
of the AZ window of scale `k - 1` around `x`, so `Z⁺_Q ≤ d^{3/2} ∑_k w_{l,k} ζ_k` with the sizes `ζ_k`
of the shells there. The row and the column sums of `w_{l,k} = 3^{-(1-γ)(k-l-2)}` are at most one. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.TwoLevel AnomalousScaling.Weighted IntermittentField
open ScalarMultifractal.Dimension.Local
open scoped ENNReal Matrix.Norms.Elementwise

namespace ScalarMultifractal.ExceptionalLeaves

variable {d : ℕ}

/-! ### Weights -/

/-- The sum of `3^{-(1-γ)a}` over distinct positive integers `a` is at most one. -/
private theorem sum_weight_le_one {γ : ℝ} (hγ : γ ≤ 1 / 4) (A : Finset ℤ) (hA : ∀ a ∈ A, 0 < a) :
    ∑ a ∈ A, (3 : ℝ) ^ (-((1 - γ) * (a : ℝ))) ≤ 1 := by
  have h := shellWeights_sum_le_one hγ 0 (∑ a ∈ A, a)
  simp only [Int.cast_zero, sub_zero] at h
  exact (Finset.sum_le_sum_of_subset_of_nonneg (fun a ha ↦ Finset.mem_Ioc.2 ⟨hA a ha,
    Finset.single_le_sum (fun b hb ↦ (hA b hb).le) ha⟩) fun _ _ _ ↦ by positivity).trans h

/-- `E exp(c ∑_k β_k X_k²) ≤ 2^{∑ β_k}` for independent `X_k` with `E exp(c X_k²) ≤ 2` and weights
`0 ≤ β_k ≤ 1`. -/
private theorem lintegral_exp_weighted {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {c : ℝ} {X : ℤ → Ω → ℝ} (hm : ∀ k, Measurable (X k))
    (hi : iIndepFun X μ) (hX : ∀ k, ∫⁻ ω, ENNReal.ofReal (Real.exp (c * X k ω ^ 2)) ∂μ ≤ 2)
    (K : Finset ℤ) {β : ℤ → ℝ} (h0 : ∀ k, 0 ≤ β k) (h1 : ∀ k, β k ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (c * ∑ k ∈ K, β k * X k ω ^ 2)) ∂μ ≤ 2 ^ ∑ k ∈ K, β k := by
  have hg (k : ℤ) : Measurable fun t : ℝ ↦ ENNReal.ofReal (Real.exp (c * t ^ 2)) ^ β k := by fun_prop
  have he (ω : Ω) : ENNReal.ofReal (Real.exp (c * ∑ k ∈ K, β k * X k ω ^ 2)) =
      ∏ k ∈ K, ENNReal.ofReal (Real.exp (c * X k ω ^ 2)) ^ β k := by
    rw [Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ Real.exp_nonneg _]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) (h0 k), ← Real.exp_mul]
    congr 2
    ring
  have hprod := lintegral_prod_eq_prod_lintegral_of_indepFun K _ (hi.comp _ hg)
    fun k ↦ (hg k).comp (hm k)
  simp only [Function.comp_apply] at hprod
  simp_rw [he]
  have h2 (T : Finset ℤ) : (2 : ℝ≥0∞) ^ ∑ k ∈ T, β k = ∏ k ∈ T, 2 ^ β k := by
    induction T using Finset.cons_induction with
    | empty => simp
    | cons k T hk ih =>
      rw [Finset.sum_cons, Finset.prod_cons, ← ih, ENNReal.rpow_add _ _ two_ne_zero (by norm_num)]
  rw [hprod, h2]
  refine Finset.prod_le_prod fun k _ ↦ ?_
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := μ) (g := fun _ ↦ 1)
    (((hm k).pow_const 2).const_mul c).exp.ennreal_ofReal.aemeasurable aemeasurable_const (h0 k)
    (sub_nonneg.2 (h1 k)) (add_sub_cancel _ _)
  simp only [ENNReal.one_rpow, mul_one, lintegral_one, measure_univ] at h
  exact h.trans (ENNReal.rpow_le_rpow (hX k) (h0 k))

/-! ### The windows around the common point -/

/-- The AZ window of scale `k - 1` around the point of `3^{k-3} ℤ^d` nearest to `x`. -/
private noncomputable def pointWindow (x : Vec d) (k : ℤ) : Root.Window d where
  rot := 1
  centre := latticePt (k - 3) (cellOf (k - 3) x)
  scale := k - 1
  centre_mem := ⟨cellOf (k - 3) x, by rw [show k - 1 - 2 = k - 3 by ring]; rfl⟩

private theorem window_subset_nbhd [NeZero d] {x : Vec d} {k l : ℤ} {v : Fin d → ℤ}
    (hx : x ∈ closure (cube (latticePt l v) l)) (hk : l + 2 < k) :
    cube (latticePt l v) (l + 2) ⊆ (pointWindow x k).nbhd (Root.rhoC d + 3) := by
  intro y hy
  rw [Dimension.closure_cube_eq, Metric.mem_closedBall, dist_eq_norm] at hx
  rw [mem_cube_iff_norm_sub_lt] at hy
  have h3 : (0 : ℝ) < 3 ^ (k - 1) := by positivity
  have hc := Cells.mem_closure_cube_cellOf (k - 3) x
  rw [Dimension.closure_cube_eq, Metric.mem_closedBall, dist_eq_norm] at hc
  have e1 : (3 : ℝ) ^ (l + 2) ≤ 3 ^ (k - 1) := zpow_le_zpow_right₀ (by norm_num) (by lia)
  have e2 : (3 : ℝ) ^ (k - 1) = 9 * 3 ^ (k - 3) := by
    rw [show k - 1 = 2 + (k - 3) by ring, zpow_add₀ three_ne_zero]; norm_num
  have e3 : (3 : ℝ) ^ l ≤ 3 ^ (k - 3) := zpow_le_zpow_right₀ (by norm_num) (by lia)
  have hn : ‖y - latticePt (k - 3) (cellOf (k - 3) x)‖ < 3 ^ (k - 1) := by
    have t1 := norm_sub_le_norm_sub_add_norm_sub y (latticePt l v)
      (latticePt (k - 3) (cellOf (k - 3) x))
    have t2 := norm_sub_le_norm_sub_add_norm_sub (latticePt l v) x
      (latticePt (k - 3) (cellOf (k - 3) x))
    rw [norm_sub_rev (latticePt l v) x] at t2
    linarith only [t1, t2, hx, hy, hc, e1, e2, e3, h3]
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos d))
  refine ⟨latticePt (k - 3) (cellOf (k - 3) x), ?_, ?_⟩
  · change _ ∈ rotCube (1 : Mat d) _ _
    rw [compare_rotCube_one]
    exact mem_cube_iff_norm_sub_lt.2 (by
      change ‖latticePt (k - 3) (cellOf (k - 3) x) - latticePt (k - 3) (cellOf (k - 3) x)‖ <
        (3 : ℝ) ^ (k - 1) / 2
      rw [sub_self, norm_zero]
      positivity)
  · refine (Dimension.vecNorm_le_sqrt_mul_norm _).trans_lt ((mul_lt_mul_of_pos_left hn hs).trans_le ?_)
    have hr : (1 : ℝ) ≤ Root.rhoC d + 3 := by
      have : (0 : ℝ) ≤ Root.rho2 d := by unfold Root.rho2; positivity
      unfold Root.rhoC
      linarith only [this]
    change _ ≤ (Root.rhoC d + 3) * Real.sqrt d * (3 : ℝ) ^ (k - 1)
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hr

/-- `Z⁺_Q ≤ d^{3/2} ∑_{l+2 < k ≤ 0} 3^{-(1-γ)(k-l-2)} ζ_k`. -/
private theorem upperShellSize_le_sum [NeZero d] (γ : ℝ) {x : Vec d} {l : ℤ} {v : Fin d → ℤ}
    (hx : x ∈ closure (cube (latticePt l v) l)) (hl : l + 2 ≤ 0) (ω : ℤ → ShellField d) :
    upperShellSize γ (latticePt l v) l ω ≤ (d : ℝ) ^ (3 / 2 : ℝ) *
      ∑ k ∈ Finset.Ioc (l + 2) 0, (3 : ℝ) ^ (-((1 - γ) * ((k - (l + 2) : ℤ) : ℝ))) *
        windowShellSize γ k (pointWindow x k) (ω k) := by
  have hD := cube_isDomain (latticePt l v) (l + 2)
  have h := exproj_skewSize_discount_le (σ := (3 : ℝ) ^ (γ * ((l + 2 : ℤ) : ℝ))) (by positivity) γ hl
    hD.1.measurableSet hD.2.1 (compare_cube_domain (latticePt l v) (l + 2)).1.convex ω
  simp only [inv_mul_cancel₀ (show (3 : ℝ) ^ (γ * ((l + 2 : ℤ) : ℝ)) ≠ 0 by positivity), one_mul] at h
  refine mul_le_mul_of_nonneg_left ((ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans ?_)
    (by positivity)
  have hS (f : Vec d → ℝ) (hf : Continuous f) (h0 : ∀ y, 0 ≤ f y) {k : ℤ} (hk : l + 2 < k) :
      sSup (f '' cube (latticePt l v) (l + 2)) ≤
        sSup (f '' (pointWindow x k).nbhd (Root.rhoC d + 3)) :=
    Real.sSup_le (fun _ ⟨y, hy, h⟩ ↦ h ▸ le_csSup (bddAbove_image_nbhd hf _ _)
      (Set.mem_image_of_mem _ (window_subset_nbhd hx hk hy)))
      (Real.sSup_nonneg fun _ ⟨y, _, h⟩ ↦ h ▸ h0 y)
  have hle : ∑ k ∈ Finset.Ioc (l + 2) 0, (3 : ℝ) ^ (-(1 - γ) * ((k - (l + 2) : ℤ) : ℝ)) *
      ((3 : ℝ) ^ (-(γ * k)) * ((3 : ℝ) ^ k * sSup ((fun y ↦ matrixDerivativeNorm
        (ShellField.deriv (ω k) y)) '' cube (latticePt l v) (l + 2)) +
        (3 : ℝ) ^ (2 * k) * sSup ((fun y ↦ matrixSecondDerivativeNorm
          (ShellField.secondDeriv (ω k) y)) '' cube (latticePt l v) (l + 2)))) ≤
      ∑ k ∈ Finset.Ioc (l + 2) 0, (3 : ℝ) ^ (-((1 - γ) * ((k - (l + 2) : ℤ) : ℝ))) *
        windowShellSize γ k (pointWindow x k) (ω k) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk := (Finset.mem_Ioc.1 hk).1
    rw [neg_mul]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (hS _ ?_ (fun _ ↦ matrixDerivativeNorm_nonneg _) hk)
        (by positivity))
      (mul_le_mul_of_nonneg_left (hS _ ?_ (fun _ ↦ matrixSecondDerivativeNorm_nonneg _) hk)
        (by positivity))) (by positivity)) (by positivity)
    · exact matrixDerivativeNorm_continuous.comp (ω k).deriv.continuous
    · exact matrixSecondDerivativeNorm_continuous.comp (ω k).secondDeriv.continuous
  exact ENNReal.toReal_le_of_le_ofReal (Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity)
    (windowShellSize_nonneg _ _ _ _)) (ENNReal.ofReal_le_ofReal hle)

/-! ### Measurability -/

private theorem measurable_essSup {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {ν : Measure α} [SFinite ν] {f : α → Ω → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    Measurable fun ω ↦ essSup (f · ω) ν := by
  refine measurable_of_Iic fun c ↦ ?_
  have h : (fun ω ↦ essSup (f · ω) ν) ⁻¹' Set.Iic c =
      (fun ω ↦ ν ((fun a ↦ (a, ω)) ⁻¹' {p | c < Function.uncurry f p})) ⁻¹' {0} := by
    ext ω
    have : essSup (f · ω) ν ≤ c ↔ ∀ᵐ a ∂ν, f a ω ≤ c :=
      ⟨fun h ↦ (ENNReal.ae_le_essSup _).mono fun _ ha ↦ ha.trans h, essSup_le_of_ae_le c⟩
    simp only [Set.mem_preimage, Set.mem_Iic, this, ae_iff, not_le, Set.mem_singleton_iff]
    rfl
  rw [h]
  exact measurable_measure_prodMk_right (measurableSet_lt measurable_const hf)
    (measurableSet_singleton 0)

/-- `Z⁺_I` is a measurable function of the environment up to a null set. -/
theorem aemeasurable_upperShellSize (M : ABKModel d) (γ : ℝ) (x : Vec d) {l : ℤ} (hl : l + 2 ≤ 0) :
    AEMeasurable (upperShellSize γ x l) M.P.toMeasure := by
  let I := Finset.Ioc (l + 2) 0
  let D₁ (y : Vec d) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
    ENNReal.ofReal (matrixDerivativeNorm (∑ k ∈ I, (ω k).deriv y))
  let D₂ (y : Vec d) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
    ENNReal.ofReal (matrixSecondDerivativeNorm (∑ k ∈ I, (ω k).secondDeriv y))
  have h₁ : Measurable (Function.uncurry D₁) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun ω ↦ ?_) fun y ↦ ?_
    · exact ENNReal.continuous_ofReal.comp (matrixDerivativeNorm_continuous.comp
        (continuous_finsetSum _ fun k _ ↦ (ω k).deriv.continuous))
    · exact (ENNReal.continuous_ofReal.comp (matrixDerivativeNorm_continuous.comp
        (continuous_finsetSum _ fun k _ ↦
          (ShellField.continuous_eval_deriv y).comp (continuous_apply k)))).measurable
  have h₂ : Measurable (Function.uncurry D₂) := by
    have : ContinuousAdd (MatrixSecondDerivative d) :=
      (SeminormedAddCommGroup.toIsTopologicalAddGroup
        (E := Vec d →L[ℝ] MatrixDerivative d)).toContinuousAdd
    refine measurable_uncurry_of_continuous_of_measurable (fun ω ↦ ?_) fun y ↦ ?_
    · exact ENNReal.continuous_ofReal.comp (matrixSecondDerivativeNorm_continuous.comp
        (continuous_finsetSum _ fun k _ ↦ (ω k).secondDeriv.continuous))
    · exact (ENNReal.continuous_ofReal.comp (matrixSecondDerivativeNorm_continuous.comp
        (continuous_finsetSum _ fun k _ ↦
          (ShellField.continuous_eval_secondDeriv y).comp (continuous_apply k)))).measurable
  refine ⟨fun ω ↦ (d : ℝ) ^ (3 / 2 : ℝ) * (ENNReal.ofReal ((3 : ℝ) ^ (γ * ((l + 2 : ℤ) : ℝ)))⁻¹ *
    (ENNReal.ofReal ((3 : ℝ) ^ (l + 2)) * essSup (D₁ · ω) (volume.restrict (cube x (l + 2))) +
      ENNReal.ofReal ((3 : ℝ) ^ (2 * (l + 2))) *
        essSup (D₂ · ω) (volume.restrict (cube x (l + 2))))).toReal, ?_, ?_⟩
  · exact (((((measurable_essSup h₁).const_mul _).add
      ((measurable_essSup h₂).const_mul _)).const_mul _).ennreal_toReal).const_mul _
  filter_upwards [Cutoff.ae_lowerTailGood M] with ω hω
  have hK : shellBand ω (l + 2) 0 = fun y ↦ ∑ k ∈ I, ω k y := funext fun y ↦ by
    simp only [shellBand, cutoffSum, dite_eq_left hω]
    exact (Cutoff.cutoff_sub_cutoff_eq_finiteShellIncrement ⟨ω, hω⟩ hl y).trans
      (Cutoff.finiteShellIncrement_apply ..)
  have e₁ : fderiv ℝ (shellBand ω (l + 2) 0) = fun y ↦ ∑ k ∈ I, (ω k).deriv y := by
    rw [hK]
    exact funext fun y ↦ (HasFDerivAt.fun_sum fun k _ ↦ (ω k).hasFDerivAt y).fderiv
  have e₂ : fderiv ℝ (fun y ↦ ∑ k ∈ I, (ω k).deriv y) = fun y ↦ ∑ k ∈ I, (ω k).secondDeriv y :=
    funext fun y ↦ (HasFDerivAt.fun_sum fun k _ ↦ (ω k).deriv_hasFDerivAt y).fderiv
  unfold upperShellSize skewSize
  simp only [e₁]
  erw [e₂]
  simp only [Provider.BadEvents.frozen_matrixDerivativeNorm_eq,
    Provider.BadEvents.frozen_matrixSecondDerivativeNorm_eq]
  rfl

/-! ### The Gaussian moment and the tail -/

/-- **Lemma 5.6, last assertion, and (iii).** There is `c = c(d) > 0` such that for cells of distinct
scales `l ∈ S`, `l ≤ -2`, whose closures contain a common point,
`E exp(c d⁻³ ∑_l (Z⁺_l)²) ≤ 2^{#S}`, and for `t ≥ 0` at least `r` of the `Z⁺_l` exceed `t` with
probability at most `2^{#S} exp(-c d⁻³ r t²)`. -/
theorem exists_upperShell_gaussian (d : ℕ) [NeZero d] :
    ∃ c : ℝ, 0 < c ∧ ∀ (γ cstar : ℝ) (M : ABKModel d), IsShellModel M γ cstar →
      ∀ (S : Finset ℤ), (∀ l ∈ S, l ≤ -2) → ∀ (v : ℤ → Fin d → ℤ) (x : Vec d),
      (∀ l ∈ S, x ∈ closure (cube (latticePt l (v l)) l)) →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (c / d ^ 3 *
          ∑ l ∈ S, upperShellSize γ (latticePt l (v l)) l ω ^ 2)) ∂M.P.toMeasure ≤ 2 ^ S.card ∧
      ∀ (r : ℕ) (t : ℝ), 0 ≤ t →
        M.P.toMeasure {ω | r ≤ (S.filter fun l ↦
            t < upperShellSize γ (latticePt l (v l)) l ω).card} ≤
          2 ^ S.card * ENNReal.ofReal (Real.exp (-(c / d ^ 3 * (r * t ^ 2)))) := by
  obtain ⟨c, hc, -, H⟩ := windowShellSum_gaussian d
  refine ⟨c / 9, by positivity, fun γ cstar M hM S hS v x hx ↦ ?_⟩
  obtain rfl : M.gamma = γ := hM.1
  have hγ := M.shellPrefix.gamma_le_quarter
  have hγ0 := M.shellPrefix.gamma_pos
  let X (k : ℤ) (ω : ℤ → ShellField d) := windowShellSize M.gamma k (pointWindow x k) (ω k)
  let w (l k : ℤ) : ℝ := if l + 2 < k then
    (3 : ℝ) ^ (-((1 - M.gamma) * ((k - (l + 2) : ℤ) : ℝ))) else 0
  let K := S.biUnion fun l ↦ Finset.Ioc (l + 2) 0
  have hw (l k : ℤ) : 0 ≤ w l k := ite_nonneg (by positivity) le_rfl
  have hrow (l : ℤ) : ∑ k ∈ K, w l k ≤ 1 := by
    rw [← Finset.sum_filter,
      ← Finset.sum_image (f := fun a : ℤ ↦ (3 : ℝ) ^ (-((1 - M.gamma) * (a : ℝ))))
        (g := fun k ↦ k - (l + 2)) fun _ _ _ _ h ↦ sub_left_injective h]
    refine sum_weight_le_one hγ _ fun a ha ↦ ?_
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ha
    exact sub_pos.2 (Finset.mem_filter.1 hk).2
  have hcol (k : ℤ) : ∑ l ∈ S, w l k ≤ 1 := by
    rw [← Finset.sum_filter,
      ← Finset.sum_image (f := fun a : ℤ ↦ (3 : ℝ) ^ (-((1 - M.gamma) * (a : ℝ))))
        (g := fun l ↦ k - (l + 2)) fun _ _ _ _ h ↦ add_right_cancel (sub_right_injective h)]
    refine sum_weight_le_one hγ _ fun a ha ↦ ?_
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 ha
    exact sub_pos.2 (Finset.mem_filter.1 hl).2
  have hd : (0 : ℝ) < (d : ℝ) ^ 3 := pow_pos (Nat.cast_pos.2 (NeZero.pos d)) 3
  have hd3 : ((d : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (d : ℝ) ^ 3 := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg d), ← Real.rpow_natCast]
    norm_num
  have hdet (ω : ℤ → ShellField d) : ∑ l ∈ S, upperShellSize M.gamma (latticePt l (v l)) l ω ^ 2 ≤
      (d : ℝ) ^ 3 * ∑ k ∈ K, (∑ l ∈ S, w l k) * X k ω ^ 2 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl ↦ ?_
    have h := upperShellSize_le_sum M.gamma (hx l hl) (by linarith only [hS l hl]) ω
    have hI : ∑ k ∈ Finset.Ioc (l + 2) 0, (3 : ℝ) ^ (-((1 - M.gamma) * ((k - (l + 2) : ℤ) : ℝ))) *
        windowShellSize M.gamma k (pointWindow x k) (ω k) ≤ ∑ k ∈ K, w l k * X k ω := by
      refine (Finset.sum_le_sum fun k hk ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_biUnion_of_mem (fun l ↦ Finset.Ioc (l + 2) 0) hl)
        fun k _ _ ↦ mul_nonneg (hw l k) (windowShellSize_nonneg _ _ _ _))
      simp only [w, ite_eq_left (Finset.mem_Ioc.1 hk).1]
      exact le_rfl
    have hCS : (∑ k ∈ K, w l k * X k ω) ^ 2 ≤ ∑ k ∈ K, w l k * X k ω ^ 2 :=
      (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul K (fun k _ ↦ hw l k)
        (fun k _ ↦ mul_nonneg (hw l k) (sq_nonneg (X k ω))) fun k _ ↦ (by ring_nf; exact le_rfl)).trans
        (mul_le_of_le_one_left (Finset.sum_nonneg fun k _ ↦
          mul_nonneg (hw l k) (sq_nonneg _)) (hrow l))
    refine (pow_le_pow_left₀ (upperShellSize_nonneg _ _ _ _)
      (h.trans (mul_le_mul_of_nonneg_left hI (by positivity))) 2).trans ?_
    rw [mul_pow, hd3]
    exact mul_le_mul_of_nonneg_left hCS hd.le
  have hXm (k : ℤ) : Measurable (X k) :=
    (measurable_windowShellSize M.gamma k _).comp (measurable_pi_apply k)
  have hXi : iIndepFun X M.P.toMeasure :=
    M.shellPrefix.independent.comp _ fun k ↦ measurable_windowShellSize M.gamma k _
  have hX (k : ℤ) : ∫⁻ ω, ENNReal.ofReal (Real.exp (c / 9 * X k ω ^ 2)) ∂M.P.toMeasure ≤ 2 := by
    refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)).trans
      ((H M (pointWindow x k)).2 k).1
    have hsum : windowShellSum M.gamma k (pointWindow x k) ω =
        (3 : ℝ) ^ (-(1 - M.gamma)) * X k ω := by
      have : Finset.Ioc (k - 1) k = {k} := by ext; simp only [Finset.mem_Ioc, Finset.mem_singleton]; lia
      rw [windowShellSum]
      change ∑ j ∈ Finset.Ioc (k - 1) k, _ = _
      rw [this, Finset.sum_singleton]
      change (3 : ℝ) ^ (-((1 - M.gamma) * ((k : ℝ) - ((k - 1 : ℤ) : ℝ)))) * _ = _
      push_cast
      rw [sub_sub_cancel, mul_one]
    have h3 : (1 / 3 : ℝ) ≤ (3 : ℝ) ^ (-(1 - M.gamma)) := by
      rw [show (1 / 3 : ℝ) = (3 : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one]; norm_num]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hγ0])
    rw [hsum, mul_pow, div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h3 2) (sq_nonneg (X k ω))
    linarith only [this]
  have hmain : ∫⁻ ω, ENNReal.ofReal (Real.exp (c / 9 / d ^ 3 *
      ∑ l ∈ S, upperShellSize M.gamma (latticePt l (v l)) l ω ^ 2)) ∂M.P.toMeasure ≤
      2 ^ S.card := by
    refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)).trans
      ((lintegral_exp_weighted hXm hXi hX K (β := fun k ↦ ∑ l ∈ S, w l k)
        (fun k ↦ Finset.sum_nonneg fun l _ ↦ hw l k) hcol).trans ?_)
    · refine (mul_le_mul_of_nonneg_left (hdet ω) (by positivity)).trans_eq ?_
      rw [← mul_assoc, div_mul_cancel₀ _ hd.ne']
    · rw [← ENNReal.rpow_natCast]
      refine ENNReal.rpow_le_rpow_of_exponent_le one_le_two ?_
      rw [Finset.sum_comm]
      exact (Finset.sum_le_sum fun l _ ↦ hrow l).trans_eq (by simp)
  refine ⟨hmain, fun r t ht ↦ ?_⟩
  have hae : AEMeasurable (fun ω ↦ ENNReal.ofReal (Real.exp (c / 9 / d ^ 3 *
      ∑ l ∈ S, upperShellSize M.gamma (latticePt l (v l)) l ω ^ 2))) M.P.toMeasure :=
    ((Finset.aemeasurable_fun_sum S fun l hl ↦ (aemeasurable_upperShellSize M M.gamma _
      (by linarith only [hS l hl])).pow_const 2).const_mul _).exp.ennreal_ofReal
  have hsub : {ω | r ≤ (S.filter fun l ↦ t < upperShellSize M.gamma (latticePt l (v l)) l ω).card} ⊆
      {ω | ENNReal.ofReal (Real.exp (c / 9 / d ^ 3 * (r * t ^ 2))) ≤ ENNReal.ofReal
        (Real.exp (c / 9 / d ^ 3 *
          ∑ l ∈ S, upperShellSize M.gamma (latticePt l (v l)) l ω ^ 2))} := by
    intro ω hω
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hω) (sq_nonneg t)).trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact (Finset.sum_le_sum fun l hl ↦ pow_le_pow_left₀ ht (Finset.mem_filter.1 hl).2.le 2).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _)
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div hae
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top).trans ?_)
  rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← div_eq_mul_inv]
  exact ENNReal.div_le_div_right hmain _

end ScalarMultifractal.ExceptionalLeaves
