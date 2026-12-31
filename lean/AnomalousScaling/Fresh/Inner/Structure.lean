module

public import AnomalousScaling.Frozen.Defs.structureFunction
public import AnomalousScaling.Frozen.Defs.betaAt
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import AnomalousScaling.Fresh.Inner.Cells
import AnomalousScaling.Fresh.Inner.Moments
import AnomalousScaling.Prelim.Pullback.Haar
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Common.SubGaussian.Lemma
import AnomalousScaling.Common.SubGaussian.Moments
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Algebra.Star.StarAlgHom

/-! # Structure function bounds from the inner matrix

Jensen's inequality gives the lower bound. On the first scale the inner cube is one cell,
so its upper bound follows from an exponential moment of the inner matrix deviation.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Fresh

variable {d : ℕ}

private noncomputable def innerVector (e' : Vec d) : Mat d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 e')).comp
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)).toAlgEquiv.toLinearMap.comp
      (Matrix.transposeLinearEquiv (Fin d) (Fin d) ℝ ℝ).toLinearMap).toContinuousLinearMap

private theorem innerVector_apply (e' : Vec d) (A : Mat d) :
    innerVector e' A = WithLp.toLp 2 (matVecMul (matTranspose A) e') := by
  change Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) A.transpose (WithLp.toLp 2 e') = _
  rw [Matrix.toEuclideanCLM_toLp]
  rfl

private theorem norm_innerVector_le (e' : Vec d) (A : Mat d) :
    ‖innerVector e' A‖ ≤ Book.Ch02.matrixOperatorNorm A * Book.Ch02.vecNorm e' := by
  change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) A.transpose (WithLp.toLp 2 e')‖ ≤ _
  refine (ContinuousLinearMap.le_opNorm _ _).trans_eq ?_
  have h : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) A.transpose‖ = Book.Ch02.matrixOperatorNorm A := by
    open scoped Matrix.Norms.L2Operator in
    rw [← Book.Ch02.matrixOperatorNorm, Book.Ch02.matrixOperatorNorm_eq_l2_opNorm,
      Book.Ch02.matrixOperatorNorm_eq_l2_opNorm]
    exact Matrix.l2_opNorm_conjTranspose A
  rw [h]
  rfl

private theorem norm_innerVector_one {e' : Vec d} (he' : Book.Ch02.vecNorm e' = 1) :
    ‖innerVector e' (1 : Mat d)‖ = 1 := by
  rw [innerVector_apply]
  change Book.Ch02.vecNorm ((1 : Mat d).transpose.mulVec e') = 1
  rwa [Matrix.transpose_one, Matrix.one_mulVec]

private theorem norm_innerVector_le_one_add {e' : Vec d} (he' : Book.Ch02.vecNorm e' = 1)
    (Q : Mat d) : ‖innerVector e' Q‖ ≤ 1 + Book.Ch02.matrixOperatorNorm (Q - 1) := by
  calc
    ‖innerVector e' Q‖ = ‖innerVector e' 1 + innerVector e' (Q - 1)‖ := by
      rw [← map_add, add_comm (1 : Mat d), sub_add_cancel]
    _ ≤ ‖innerVector e' 1‖ + ‖innerVector e' (Q - 1)‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_innerVector_one he']
      simpa only [he', mul_one] using add_le_add (le_refl 1) (norm_innerVector_le e' (Q - 1))

private theorem convexOn_innerVector_rpow (e' : Vec d) {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (fun A : Mat d ↦ ‖innerVector e' A‖ ^ p) := by
  refine ⟨convex_univ, fun A _ B _ a b ha hb hab ↦ ?_⟩
  have hn := (convexOn_univ_norm (E := EuclideanSpace ℝ (Fin d))).2
    (Set.mem_univ (innerVector e' A)) (Set.mem_univ (innerVector e' B)) ha hb hab
  change ‖innerVector e' (a • A + b • B)‖ ^ p ≤ a • ‖innerVector e' A‖ ^ p +
    b • ‖innerVector e' B‖ ^ p
  rw [map_add, map_smul, map_smul]
  exact (Real.rpow_le_rpow (norm_nonneg _) hn (zero_le_one.trans hp)).trans
    ((convexOn_rpow hp).2 (norm_nonneg _) (norm_nonneg _) ha hb hab)

/-- The expected central moment is bounded above by the structure function. -/
theorem inner_power_le_structureFunction_of_one_le (M : ABKModel d)
    (hR : IsRotationInvariant M) {n l : ℤ} (hl : n + 2 ≤ l)
    {e e' : Vec d} (he : Book.Ch02.vecNorm e = 1)
    (he' : Book.Ch02.vecNorm e' = 1) {p : ℝ} (hp : 1 ≤ p) :
    have := neZero_of_model M
    (∫⁻ ω, ENNReal.ofReal (Book.Ch02.vecNorm
      (matVecMul (matTranspose (innerMatrix M.nu_pos l 0 ω)) e') ^ p) ∂M.P.toMeasure) ≤
      structureFunction M n e e' p l := by
  classical
  have := neZero_of_model M
  let ι := cellIndex d n (l - 2)
  let : Fintype ι := (finite_cellIndex d n (l - 2)).fintype
  let : Nonempty ι := ⟨⟨0, by
    simp only [ι, cellIndex, Set.mem_ofPred_eq, Pi.zero_apply, Int.cast_zero, Pi.smul_apply,
      smul_eq_mul, mul_zero, mem_openCubeSet_originCube_iff]
    intro i
    have h : (0 : ℝ) < 3 ^ (l - 2) := zpow_pos (by norm_num) _
    exact ⟨mul_neg_of_neg_of_pos (by norm_num) h, mul_pos (by norm_num) h⟩⟩⟩
  let N : ℝ := Nat.card ι
  have hN : 0 < N := by
    dsimp only [N]
    exact_mod_cast Nat.card_pos (α := ι)
  have hc : ConvexOn ℝ Set.univ (fun A : Mat d ↦ ‖innerVector e' A‖ ^ p) :=
    convexOn_innerVector_rpow e' hp
  rw [structureFunction_eq_cellAvg_of_pos M hR hl he he' (zero_lt_one.trans_le hp)]
  refine lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_
  let Q : ι → Mat d := fun y ↦ cellMatrix M.nu_pos hl (z := 0) (z' := y.1) (by simp) ω
  have hsum : (∑ y : ι, N⁻¹ • Q y) = innerMatrix M.nu_pos l 0 ω := by
    ext i j
    rw [innerMatrix_eq_cell_sum M.nu_pos hl ω i j]
    change (∑ y : ι, N⁻¹ • Q y) i j = (∑ y : ι, Q y i j) / N
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul]
  have hw : (∑ _ : ι, N⁻¹) = 1 := by
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
      ← show N = Nat.card ι from rfl, mul_inv_cancel₀ hN.ne']
  have hj := hc.map_sum_le (t := Finset.univ) (w := fun _ : ι ↦ N⁻¹) (p := Q)
    (fun _ _ ↦ inv_nonneg.mpr hN.le) hw (fun _ _ ↦ Set.mem_univ _)
  rw [hsum] at hj
  simpa only [innerVector_apply, Book.Ch02.vecNorm, smul_eq_mul, ← Finset.mul_sum,
    ← div_eq_inv_mul, cellAvg, finsum_eq_sum_of_fintype, N, Q, ι, Finset.sum_div] using hj

/-- The expected central moment is bounded above by the structure function at order at least two. -/
theorem inner_power_le_structureFunction (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 256)
    (M : ABKModel d) (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M)
    {n l : ℤ} (hl : n + 2 ≤ l) {e e' : Vec d} (he : Book.Ch02.vecNorm e = 1)
    (he' : Book.Ch02.vecNorm e' = 1) {p : ℝ} (hp : 2 ≤ p) :
    have := neZero_of_model M
    (∫⁻ ω, ENNReal.ofReal (Book.Ch02.vecNorm
      (matVecMul (matTranspose (innerMatrix M.nu_pos l 0 ω)) e') ^ p) ∂M.P.toMeasure) ≤
      structureFunction M n e e' p l := by
  have := And.intro hd (And.intro hcstar (And.intro hγ hM))
  exact inner_power_le_structureFunction_of_one_le M hR hl he he' (one_le_two.trans hp)

theorem inner_power_of_mean_le_ae [NeZero d] (M : ABKModel d) (l : ℤ) {p : ℝ} (hp : 1 ≤ p)
    {e' : Vec d} (he' : Book.Ch02.vecNorm e' = 1) {A : ℝ}
    (hbound : ∀ᵐ ω ∂M.P.toMeasure,
      Book.Ch02.matrixOperatorNorm (innerMatrix M.nu_pos l 0 ω - 1) ≤ A)
    (hmean : (∫ ω, innerMatrix M.nu_pos l 0 ω ∂M.P.toMeasure) = (1 + betaAt M l) • (1 : Mat d))
    (hβ : 0 ≤ 1 + betaAt M l) :
    ENNReal.ofReal ((1 + betaAt M l) ^ p) ≤
      ∫⁻ ω, ENNReal.ofReal (Book.Ch02.vecNorm
        (matVecMul (matTranspose (innerMatrix M.nu_pos l 0 ω)) e') ^ p) ∂M.P.toMeasure := by
  let Q : (ℤ → ShellField d) → Mat d := innerMatrix M.nu_pos l 0
  let f : Mat d → ℝ := fun B ↦ ‖innerVector e' B‖ ^ p
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hQ : Integrable Q M.P.toMeasure := integrable_innerMatrix M M.nu_pos l 0
  have hf : Continuous f := (innerVector e').continuous.norm.rpow_const (fun _ ↦ Or.inr hp0)
  have hfn : ∀ B, 0 ≤ f B := fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hF : Integrable (fun ω ↦ f (Q ω)) M.P.toMeasure := by
    refine Integrable.mono' (integrable_const ((1 + A) ^ p))
      (hf.comp_aestronglyMeasurable hQ.aestronglyMeasurable) ?_
    filter_upwards [hbound] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (hfn _)]
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp0
    exact (norm_innerVector_le_one_add he' (Q ω)).trans (add_le_add (le_refl 1) hω)
  have hj := (convexOn_innerVector_rpow e' hp).map_integral_le
    hf.continuousOn isClosed_univ (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) hQ hF
  change f (∫ ω, Q ω ∂M.P.toMeasure) ≤ ∫ ω, f (Q ω) ∂M.P.toMeasure at hj
  rw [show (∫ ω, Q ω ∂M.P.toMeasure) = (1 + betaAt M l) • (1 : Mat d) from hmean] at hj
  have hval : f ((1 + betaAt M l) • (1 : Mat d)) = (1 + betaAt M l) ^ p := by
    simp only [f, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ,
      norm_innerVector_one he', mul_one]
  rw [hval] at hj
  have hie := ofReal_integral_eq_lintegral_ofReal hF (Filter.Eventually.of_forall fun _ ↦ hfn _)
  exact (ENNReal.ofReal_le_ofReal hj).trans_eq (hie.trans (lintegral_congr fun ω ↦ by
    rw [show f (Q ω) = Book.Ch02.vecNorm (matVecMul (matTranspose (Q ω)) e') ^ p by
      simp only [f, innerVector_apply, Book.Ch02.vecNorm]]))

theorem inner_power_of_mean_le [NeZero d] (M : ABKModel d) (l : ℤ) {p : ℝ} (hp : 1 ≤ p)
    {e' : Vec d} (he' : Book.Ch02.vecNorm e' = 1) {A : ℝ}
    (hbound : ∀ ω : ℤ → ShellField d, Book.Ch02.matrixOperatorNorm (innerMatrix M.nu_pos l 0 ω - 1) ≤ A)
    (hmean : (∫ ω, innerMatrix M.nu_pos l 0 ω ∂M.P.toMeasure) = (1 + betaAt M l) • (1 : Mat d))
    (hβ : 0 ≤ 1 + betaAt M l) :
    ENNReal.ofReal ((1 + betaAt M l) ^ p) ≤
      ∫⁻ ω, ENNReal.ofReal (Book.Ch02.vecNorm
        (matVecMul (matTranspose (innerMatrix M.nu_pos l 0 ω)) e') ^ p) ∂M.P.toMeasure :=
  inner_power_of_mean_le_ae M l hp he' (Filter.Eventually.of_forall hbound) hmean hβ

theorem structureFunction_base_eq_inner_power (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 256)
    (M : ABKModel d) (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M)
    (n : ℤ) {e e' : Vec d} (he : Book.Ch02.vecNorm e = 1)
    (he' : Book.Ch02.vecNorm e' = 1) {p : ℝ} (hp : 2 ≤ p) :
    have := neZero_of_model M
    structureFunction M n e e' p (n + 2) =
      ∫⁻ ω, ENNReal.ofReal (Book.Ch02.vecNorm
        (matVecMul (matTranspose (innerMatrix M.nu_pos (n + 2) 0 ω)) e') ^ p) ∂M.P.toMeasure := by
  classical
  have := neZero_of_model M
  let ι := cellIndex d n (n + 2 - 2)
  have hι : ι = {0} := by
    dsimp only [ι]
    rw [add_sub_cancel_right, cellIndex_self_eq_singleton]
  let : Unique ι := hι ▸ Set.uniqueSingleton (0 : Fin d → ℤ)
  let : Fintype ι := Unique.fintype
  rw [(Pullback.haar_stationarity d hd cstar hcstar γ hγ M hM hR n e e' he he').1 p hp (n + 2) le_rfl]
  refine lintegral_congr fun ω ↦ ?_
  have hQ : cellMatrix M.nu_pos (le_rfl : n + 2 ≤ n + 2) (z := 0) (z' := (default : ι).1)
      (by rw [sub_zero]; exact (default : ι).2) ω = innerMatrix M.nu_pos (n + 2) 0 ω := by
    ext i j
    rw [innerMatrix_eq_cell_sum M.nu_pos (le_rfl : n + 2 ≤ n + 2) ω i j]
    simp only [Fintype.sum_unique, Nat.card_eq_fintype_card, Fintype.card_unique,
      Nat.cast_one, div_one]
  simp only [cellAvg, finsum_eq_sum_of_fintype, Fintype.sum_unique, Nat.card_eq_fintype_card,
    Fintype.card_unique, Nat.cast_one, div_one, hQ]

/-- The upper moment estimate at the smallest scale, using exponential convexity
between zero and the parameter `1 / √γ`. -/
theorem inner_power_upper [NeZero d] (M : ABKModel d) (l : ℤ)
    {e' : Vec d} (he' : Book.Ch02.vecNorm e' = 1) {γ A p : ℝ} (hγ : 0 < γ) (hA : 0 ≤ A)
    (hp : 0 ≤ p) (hsmall : p * Real.sqrt γ ≤ 1)
    (hmom : ∀ q : ℝ, 1 ≤ q →
      eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm (innerMatrix M.nu_pos l 0 ω - 1))
        (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal (A * Real.sqrt (q * γ))) :
    (∫⁻ ω, ENNReal.ofReal (Book.Ch02.vecNorm
      (matVecMul (matTranspose (innerMatrix M.nu_pos l 0 ω)) e') ^ p) ∂M.P.toMeasure) ≤
      ENNReal.ofReal (1 + (2 * Real.exp (8 * A ^ 2)) * p * Real.sqrt γ) := by
  let s := Real.sqrt γ
  have hs : 0 < s := Real.sqrt_pos.2 hγ
  let X : (ℤ → ShellField d) → ℝ :=
    fun ω ↦ Book.Ch02.matrixOperatorNorm (innerMatrix M.nu_pos l 0 ω - 1)
  have hX0 (ω) : 0 ≤ X ω := Book.Ch02.matrixOperatorNorm_nonneg _
  have hX : Measurable X :=
    ShellField.continuous_matrixOperatorNorm.measurable.comp
      (Measurable.of_eval_matrix _ fun i j ↦
        ((measurable_innerMatrix M.nu_pos l (0 : Vec d)).eval_matrix (i := i) (j := j)).sub
          measurable_const)
  have hψ : SubGaussian.psi2Norm X M.P.toMeasure ≤ ENNReal.ofReal (4 * (A * s)) := by
    refine (SubGaussian.psi2Norm_le_iSup_moments hX.aestronglyMeasurable).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat]
    refine mul_le_mul' le_rfl (iSup₂_le fun q hq ↦ ?_)
    have hq0 : 0 < q := zero_lt_one.trans_le hq
    have hsq : 0 < Real.sqrt q := Real.sqrt_pos.2 hq0
    have hLp : eLpNorm X (ENNReal.ofReal q) M.P.toMeasure = eLpNorm' X q M.P.toMeasure := by
      rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top
        hX.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le]
    rw [← hLp]
    refine (mul_le_mul' le_rfl (hmom q hq)).trans_eq ?_
    rw [Real.sqrt_mul hq0.le, Real.rpow_neg hq0.le, ← Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hsq.le)]
    congr 1
    rw [show A * (Real.sqrt q * Real.sqrt γ) = Real.sqrt q * (A * Real.sqrt γ) by ring,
      ← mul_assoc, inv_mul_cancel₀ hsq.ne', one_mul]
  have hE := SubGaussian.lintegral_exp_mul_norm_le (X := X) (by positivity : 0 ≤ 4 * (A * s)) hψ s⁻¹
  have hE' : (∫⁻ ω, ENNReal.ofReal (Real.exp (s⁻¹ * X ω)) ∂M.P.toMeasure) ≤
      ENNReal.ofReal (2 * Real.exp (8 * A ^ 2)) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hX0 _), show s⁻¹ ^ 2 * (4 * (A * s)) ^ 2 / 2 =
      8 * A ^ 2 by field_simp; ring] using hE
  have hsmall' : p * s ≤ 1 := hsmall
  have hpt (ω) : Real.exp (p * X ω) ≤ 1 + (p * s) * Real.exp (s⁻¹ * X ω) := by
    have hcv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (s⁻¹ * X ω))
      (sub_nonneg.2 hsmall') (show 0 ≤ p * s by positivity) (sub_add_cancel 1 (p * s))
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hcv
    rw [show p * s * (s⁻¹ * X ω) = p * X ω by
      rw [mul_assoc, ← mul_assoc s, mul_inv_cancel₀ hs.ne', one_mul]] at hcv
    exact hcv.trans (add_le_add (sub_le_self (1 : ℝ) (mul_nonneg hp hs.le)) le_rfl)
  have hv (ω) : ‖innerVector e' (innerMatrix M.nu_pos l 0 ω)‖ ≤ 1 + X ω :=
    norm_innerVector_le_one_add he' _
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal 1 + ENNReal.ofReal (p * s) *
        ENNReal.ofReal (Real.exp (s⁻¹ * X ω)) ∂M.P.toMeasure := by
      refine lintegral_mono fun ω ↦ ?_
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ p * s), ← ENNReal.ofReal_add (by norm_num)
        (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      change ‖WithLp.toLp 2 (matVecMul (matTranspose (innerMatrix M.nu_pos l 0 ω)) e')‖ ^ p ≤ _
      rw [← innerVector_apply]
      refine (Real.rpow_le_rpow (norm_nonneg _) (hv ω) hp).trans ?_
      rw [Real.rpow_def_of_pos (by linarith only [hX0 ω] : 0 < 1 + X ω)]
      refine (Real.exp_le_exp.mpr ?_).trans (hpt ω)
      rw [mul_comm (Real.log _)]
      refine mul_le_mul_of_nonneg_left ?_ hp
      linarith only [Real.log_le_sub_one_of_pos (show 0 < 1 + X ω by linarith only [hX0 ω])]
    _ ≤ _ := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (add_le_add le_rfl (mul_le_mul' le_rfl hE')).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ p * s), ← ENNReal.ofReal_add (by norm_num)
        (by positivity)]
      congr 1
      dsimp only [s]
      ring

end AnomalousScaling.Fresh
