module

public import AZCondensed.Slopes.BandRowB.Range
import AZCondensed.Slopes.BandRowB.Stationarity
import AZCondensed.Prelim.Grid.Partition
import AZCondensed.Model.Law.Invariance
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Variance bounds for the matrix average over the comparison cells. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (triadicLatticePoint)
open scoped BigOperators ENNReal Matrix.Norms.L2Operator Pointwise

namespace AZCondensed.Slopes

noncomputable section

private theorem grid_covariance_le_second_moment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (V : ℝ)
    (hXV : (∫ ω, X ω ^ 2 ∂μ) ≤ V) (hYV : (∫ ω, Y ω ^ 2 ∂μ) ≤ V) :
    covariance X Y μ ≤ V := by
  let X₀ := fun ω ↦ X ω - ∫ ω', X ω' ∂μ
  let Y₀ := fun ω ↦ Y ω - ∫ ω', Y ω' ∂μ
  have hx : MemLp X₀ 2 μ := hX.sub (memLp_const _)
  have hy : MemLp Y₀ 2 μ := hY.sub (memLp_const _)
  have hx2 : Integrable (fun ω ↦ X₀ ω ^ 2) μ := (memLp_two_iff_integrable_sq hx.aestronglyMeasurable).1 hx
  have hy2 : Integrable (fun ω ↦ Y₀ ω ^ 2) μ := (memLp_two_iff_integrable_sq hy.aestronglyMeasurable).1 hy
  calc
    _ ≤ ∫ ω, (X₀ ω ^ 2 + Y₀ ω ^ 2) / 2 ∂μ :=
      integral_mono (hx.integrable_mul hy) ((hx2.add hy2).div_const _)
        (fun ω ↦ by
          change X₀ ω * Y₀ ω ≤ (X₀ ω ^ 2 + Y₀ ω ^ 2) / 2
          nlinarith only [sq_nonneg (X₀ ω - Y₀ ω)])
    _ = (variance X μ + variance Y μ) / 2 := by
      rw [integral_div, integral_add hx2 hy2, variance_eq_integral hX.aemeasurable,
        variance_eq_integral hY.aemeasurable]
    _ ≤ _ := by
      simp only [variance_eq_sub hX, variance_eq_sub hY, Pi.pow_apply]
      nlinarith only [hXV, hYV, sq_nonneg (∫ ω, X ω ∂μ), sq_nonneg (∫ ω, Y ω ∂μ)]

private theorem grid_variance_bound {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    (hX : ∀ i, MemLp (X i) 2 μ) (V : ℝ) (hV : 0 ≤ V)
    (hXV : ∀ i, (∫ ω, X i ω ^ 2 ∂μ) ≤ V)
    (near : ι → ι → Prop) [DecidableRel near] (B : ℕ)
    (hB : ∀ i, (Finset.univ.filter (near i)).card ≤ B)
    (hFar : ∀ i j, ¬ near i j → IndepFun (X i) (X j) μ) :
    (∫ ω, (((Fintype.card ι : ℝ)⁻¹ *
      ∑ i, (X i ω - ∫ ω', X i ω' ∂μ))) ^ 2 ∂μ) ≤
      (B : ℝ) * (Fintype.card ι : ℝ)⁻¹ * V := by
  let Z (ω : Ω) : ℝ := ∑ i, X i ω
  let N := (Fintype.card ι : ℝ)
  have hm : MemLp Z 2 μ := memLp_finsetSum _ (fun i _ ↦ hX i)
  have hmean : ∫ ω, Z ω ∂μ = ∑ i, ∫ ω, X i ω ∂μ :=
    integral_finsetSum _ (fun i _ ↦ (hX i).integrable (by norm_num))
  have hs : variance Z μ = ∑ i, ∑ j, covariance (X i) (X j) μ := variance_fun_sum hX
  have hr (i : ι) : (∑ j, covariance (X i) (X j) μ) ≤ B * V := by
    calc
      _ ≤ ∑ j, if near i j then V else 0 := by
        apply Finset.sum_le_sum
        intro j _
        split_ifs with h
        · exact grid_covariance_le_second_moment (hX i) (hX j) V (hXV i) (hXV j)
        · exact ((hFar i j h).covariance_eq_zero (hX i) (hX j)).le
      _ = ((Finset.univ.filter (near i)).card : ℝ) * V := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hB i) hV
  have hc : variance Z μ ≤ N * (B * V) := by
    rw [hs]
    calc
      _ ≤ ∑ _ : ι, (B : ℝ) * V := Finset.sum_le_sum fun i _ ↦ hr i
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
  calc
    _ = N⁻¹ ^ 2 * variance Z μ := by
      rw [variance_eq_integral hm.aemeasurable]
      simp only [Finset.sum_sub_distrib, ← hmean, mul_pow, integral_const_mul, Z, N]
    _ ≤ N⁻¹ ^ 2 * (N * (B * V)) := mul_le_mul_of_nonneg_left hc (sq_nonneg _)
    _ = _ := by
      change N⁻¹ ^ 2 * (N * (B * V)) = (B : ℝ) * N⁻¹ * V
      by_cases hN : N = 0
      · simp [hN]
      · field_simp

private def grid_matrix_entry {d : ℕ} (i j : Fin d) : Mat d →L[ℝ] ℝ :=
  let L : Mat d →ₗ[ℝ] ℝ :=
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  L.mkContinuous 1 fun A ↦ by
    change |A i j| ≤ 1 * ‖A‖
    rw [one_mul, ← matrixOperatorNorm_eq_l2_opNorm]
    exact abs_entry_le_matrixOperatorNorm A i j

local instance bandRowMatrixContinuousENorm {d : ℕ} : ContinuousENorm (Mat d) :=
  SeminormedAddGroup.toContinuousENorm

private theorem grid_matrix_variance_bound {d : ℕ} (hd : 0 < d)
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → Mat d} {X₀ : Ω → Mat d}
    (hX₀ : AEStronglyMeasurable X₀ μ)
    (hstationary : ∀ i, ∃ T : Ω → Ω, MeasurePreserving T μ μ ∧ X i = X₀ ∘ T)
    (near : ι → ι → Prop) [DecidableRel near] (B : ℕ) (hB₁ : 0 < B)
    (hB : ∀ i, (Finset.univ.filter (near i)).card ≤ B)
    (hFar : ∀ i j, ¬ near i j → IndepFun (X i) (X j) μ) :
    let A (ω : Ω) : Mat d := (Fintype.card ι : ℝ)⁻¹ • ∑ i, (X i ω - ∫ ω', X i ω' ∂μ)
    (∫⁻ ω, ENNReal.ofReal (‖A ω‖ ^ 2) ∂μ) ≤
      ENNReal.ofReal ((d : ℝ) ^ 2 * B * (Fintype.card ι : ℝ)⁻¹) *
        ∫⁻ ω, ENNReal.ofReal (‖X₀ ω‖ ^ 2) ∂μ := by
  intro A
  let V := ∫⁻ ω, ENNReal.ofReal (‖X₀ ω‖ ^ 2) ∂μ
  by_cases hv : V = ⊤
  · have hpos : (0 : ℝ) < (d : ℝ) ^ 2 * B * (Fintype.card ι : ℝ)⁻¹ := by positivity
    change _ ≤ ENNReal.ofReal ((d : ℝ) ^ 2 * B * (Fintype.card ι : ℝ)⁻¹) * V
    rw [hv, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos).ne']
    exact le_top
  have hI₀ : Integrable (fun ω ↦ ‖X₀ ω‖ ^ 2) μ :=
    (lintegral_ofReal_ne_top_iff_integrable (hX₀.norm.pow 2) (ae_of_all _ fun _ ↦ sq_nonneg _)).mp hv
  have hLp₀ : MemLp X₀ 2 μ := (memLp_two_iff_integrable_sq_norm hX₀).2 hI₀
  have hLp (a : ι) : MemLp (X a) 2 μ := by
    obtain ⟨T, hT, hX⟩ := hstationary a
    rw [hX]
    exact hLp₀.comp_measurePreserving hT
  have hSum : MemLp (fun ω ↦ ∑ i, (X i ω - ∫ ω', X i ω' ∂μ)) 2 μ :=
    memLp_finsetSum _ (fun i _ ↦ (hLp i).sub (memLp_const _))
  have hA : MemLp A 2 μ := by
    change MemLp ((Fintype.card ι : ℝ)⁻¹ • fun ω ↦ ∑ i, (X i ω - ∫ ω', X i ω' ∂μ)) 2 μ
    exact hSum.const_smul (Fintype.card ι : ℝ)⁻¹
  have hLp' (i j : Fin d) (a : ι) : MemLp (fun ω ↦ X a ω i j) 2 μ :=
    (grid_matrix_entry i j).comp_memLp' (hLp a)
  have he (a : ι) (i j : Fin d) :
      (∫ ω, X a ω ∂μ) i j = ∫ ω, X a ω i j ∂μ :=
    ((grid_matrix_entry i j).integral_comp_comm ((hLp a).integrable (by norm_num))).symm
  have heA (ω : Ω) (i j : Fin d) :
      A ω i j = (Fintype.card ι : ℝ)⁻¹ * ∑ a, (X a ω i j - ∫ ω', X a ω' i j ∂μ) := by
    simp only [A, Matrix.smul_apply, Matrix.sum_apply, Matrix.sub_apply, smul_eq_mul, he]
  let R := ∫ ω, ‖X₀ ω‖ ^ 2 ∂μ
  have hR : 0 ≤ R := integral_nonneg fun _ ↦ sq_nonneg _
  have hRbound (i j : Fin d) (a : ι) : (∫ ω, X a ω i j ^ 2 ∂μ) ≤ R := by
    obtain ⟨T, hT, he⟩ := hstationary a
    have hm : AEStronglyMeasurable (fun ω ↦ ‖X₀ ω‖ ^ 2) (μ.map T) := by
      rw [hT.map_eq]
      exact hI₀.aestronglyMeasurable
    have hmass : (∫ ω, ‖X a ω‖ ^ 2 ∂μ) = R := by
      calc
        _ = ∫ ω, ‖X₀ (T ω)‖ ^ 2 ∂μ := by simp only [he, Function.comp_apply]
        _ = ∫ ω, ‖X₀ ω‖ ^ 2 ∂μ.map T := (integral_map hT.measurable.aemeasurable hm).symm
        _ = R := by rw [hT.map_eq]
    refine (integral_mono ((memLp_two_iff_integrable_sq (hLp' i j a).aestronglyMeasurable).1
      (hLp' i j a)) ((hLp a).integrable_norm_pow (by decide)) ?_).trans_eq hmass
    intro ω
    change X a ω i j ^ 2 ≤ ‖X a ω‖ ^ 2
    rw [← sq_abs (X a ω i j), sq_le_sq₀ (abs_nonneg _) (norm_nonneg _),
      ← matrixOperatorNorm_eq_l2_opNorm]
    exact abs_entry_le_matrixOperatorNorm (X a ω) i j
  have hentry (i j : Fin d) :
      (∫ ω, A ω i j ^ 2 ∂μ) ≤ (B : ℝ) * (Fintype.card ι : ℝ)⁻¹ * R := by
    simp_rw [heA]
    refine grid_variance_bound (hLp' i j) R hR (hRbound i j) near B hB (fun a b hab ↦ ?_)
    exact (hFar a b hab).comp (grid_matrix_entry i j).continuous.measurable
      (grid_matrix_entry i j).continuous.measurable
  have hpoint (ω : Ω) :
      ‖A ω‖ ^ 2 ≤ ∑ i, ∑ j, A ω i j ^ 2 := by
    rw [← matrixOperatorNorm_eq_l2_opNorm]
    exact ((sq_le_sq₀ (matrixOperatorNorm_nonneg _) (matrixFrobeniusNorm_nonneg _)).2
      (matrixOperatorNorm_le_matrixFrobeniusNorm _)).trans_eq (Real.sq_sqrt (matrixFrobeniusNormSq_nonneg _))
  have hi (i j : Fin d) : Integrable (fun ω ↦ A ω i j ^ 2) μ :=
    (grid_matrix_entry i j).comp_memLp' hA |>.integrable_mul
      ((grid_matrix_entry i j).comp_memLp' hA) |>.congr (ae_of_all _ fun _ ↦ (pow_two _).symm)
  have hbound : (∫ ω, ‖A ω‖ ^ 2 ∂μ) ≤
      ((d : ℝ) ^ 2 * B * (Fintype.card ι : ℝ)⁻¹) * R := by
    calc
      _ ≤ ∫ ω, ∑ i, ∑ j, A ω i j ^ 2 ∂μ := integral_mono (hA.integrable_norm_pow (by decide))
        (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi i j) hpoint
      _ = ∑ i, ∑ j, ∫ ω, A ω i j ^ 2 ∂μ := by
        rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi i j)]
        exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ (fun j _ ↦ hi i j)
      _ ≤ ∑ _ : Fin d, ∑ _ : Fin d, (B : ℝ) * (Fintype.card ι : ℝ)⁻¹ * R :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [← ofReal_integral_eq_lintegral_ofReal (hA.integrable_norm_pow (by decide))
    (ae_of_all _ fun _ ↦ sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hI₀ (ae_of_all _ fun _ ↦ sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hbound

private theorem measurable_origin_band_matrix {d : ℕ} (M : ABKModel d)
    (n j : ℤ) (hj : n + 2 ≤ j) (p : ℝ) (hp : 2 ≤ p) (e' : Vec d) (obs : Observation d n)
    (hObs : ∀ b : cellIndex d n (j - 2),
      let y : Vec d := (3 : ℝ) ^ n • fun i ↦ (b.val i : ℝ)
      Measurable (observationVector M n e' none 0 j y) ∧
        ∀ r : ℝ, ∀ hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1),
          Measurable (fun t : (ℤ → ShellField d) × {v : Vec d // v ∈ cube 0 0} ↦
            observationVector M n e' (some ⟨(r, t.2.1), hr.1, hr.2, t.2.2⟩) 0 j y t.1)) :
    Measurable (fun ω i l ↦
      latticeAverage 0 n (j - 2) (fun y ↦ powerRankOne p (observationVector M n e' obs 0 j y ω) i l)) := by
  apply measurable_band_cell_matrix n j hj p hp 0 (fun ω y ↦ observationVector M n e' obs 0 j y ω)
  intro b
  let y : Vec d := (3 : ℝ) ^ n • fun i ↦ (b.val i : ℝ)
  have he : (0 : Vec d) + triadicLatticePoint n b.val = y := zero_add _
  rw [he]
  cases obs with
  | none => exact (hObs b).1
  | some rv =>
    let F (t : (ℤ → ShellField d) × {v : Vec d // v ∈ cube 0 0}) :=
      observationVector M n e' (some ⟨(rv.val.1, t.2.1), rv.property.1, rv.property.2.1,
        t.2.2⟩) 0 j y t.1
    have hF : Measurable F := (hObs b).2 rv.val.1 ⟨rv.property.1, rv.property.2.1⟩
    let v : {v : Vec d // v ∈ cube 0 0} := ⟨rv.val.2, rv.property.2.2⟩
    have hEq : (fun ω : ℤ → ShellField d ↦ F (ω, v)) =
        observationVector M n e' (some rv) 0 j y := by
      rcases rv with ⟨⟨r, v⟩, hr⟩
      rfl
    change Measurable (observationVector M n e' (some rv) 0 j y)
    rw [← hEq]
    exact hF.comp (measurable_id.prodMk measurable_const)


/-- Equation (8.41). The squared fluctuation of the interior cell matrix average gains the
reciprocal of the number of cells by finite-range independence. -/
theorem cell_matrix_variance_of_inputs (d : ℕ) (hd : 2 ≤ d)
    (l_obs :
      let completedShellRestrictionSigma (M : ABKModel d) (L : ℤ) (U : Set (Vec d)) :=
        (⨆ k ≤ L, ⨆ x ∈ U, MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k x)
          inferInstance) ⊔ MeasurableSpace.generateFrom {s | M.P.toMeasure s = 0}
      let observationNeighborhood (y : Vec d) (n : ℤ) :=
        {x : Vec d | ∀ i, |x i - y i| ≤ 5 * (3 : ℝ) ^ n / 6}
      ∃ C : ℝ, 0 < C ∧
      (∀ (M : ABKModel d) (γ cstar : ℝ)
      (_hM : IsShellModel M γ cstar) (n m : ℤ) (z y e' : Vec d) (_hm : n + 2 ≤ m)
      (_hz : ∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ))
      (_hy : ∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ))
      (_hyz : y ∈ cube z (m - 2)),
      Measurable (observationVector M n e' none z m y) ∧
      @Measurable _ _ (completedShellRestrictionSigma M m (cube z m)) _
        (observationVector M n e' none z m y) ∧
      (Book.Ch02.vecNorm e' = 1 →
        observationNeighborhood y n ⊆ cube z (m - 1) ∧
        ∀ r : ℝ, ∀ hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1),
        let f := fun t : (ℤ → ShellField d) × {v : Vec d // v ∈ cube 0 0} ↦
          observationVector M n e' (some ⟨(r, t.2.1), hr.1, hr.2, t.2.2⟩) z m y t.1
        Measurable f ∧ @Measurable _ _ ((completedShellRestrictionSigma M m (cube z m)).prod inferInstance) _ f)) ∧
      (∀ (M : ABKModel d) (γ cstar : ℝ)
      (_hM : IsShellModel M γ cstar) (_hR : IsRotationInvariant M)
      (n m : ℤ) (z : Fin d → ℤ) (e e' : Vec d) (_hm : n + 2 ≤ m)
      (_he : Book.Ch02.vecNorm e = 1) (_he' : e' ≠ 0) (p : ℝ) (_hp : 1 ≤ p),
      observationMoment M n e' none p m z =
        ENNReal.ofReal (Book.Ch02.vecNorm e' ^ p) * structureFunction M n e e' p m) ∧
      (∀ (n m : ℤ) (z y e' : Vec d), n + 2 ≤ m →
      (∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ)) →
      (∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ)) →
      y ∈ cube z (m - 2) → Book.Ch02.vecNorm e' = 1 →
      ∀ (r : ℝ) (υ : Vec d), (3 : ℝ) ^ (n - 2) < r → r ≤ (3 : ℝ) ^ (n - 1) →
      υ ∈ cube 0 0 → ∀ u : H1Function (cube z m), ContinuousOn u.toFun (cube z m) →
      let K := observationNeighborhood y n
      let yυ := y + (3 : ℝ) ^ n • υ
      max |vecDot e' (volumeAverageVec (cube y n) u.grad)| (|u (yυ + r • e') - u yυ| / r) ≤
        C * (3 : ℝ) ^ (-n) * (sSup (u.toFun '' K) - sInf (u.toFun '' K))) ∧
      (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
      ∀ (n m : ℤ) (z y e' : Vec d), n + 2 ≤ m →
      (∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ)) →
      (∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ)) →
      y ∈ cube z (m - 2) → Book.Ch02.vecNorm e' = 1 →
      ∀ (r : ℝ) (υ : Vec d), (3 : ℝ) ^ (n - 2) < r → r ≤ (3 : ℝ) ^ (n - 1) →
      υ ∈ cube 0 0 → ∀ (u : Ω → H1Function (cube z m)),
      (∀ ω, ContinuousOn (u ω).toFun (cube z m)) →
      Measurable (fun t : Ω × {x : Vec d // x ∈ cube z m} ↦ u t.1 t.2.1) →
      ∀ q : ℝ, 1 ≤ q →
      let K := observationNeighborhood y n
      let yυ := y + (3 : ℝ) ^ n • υ
      max (eLpNorm (fun ω ↦ vecDot e' (volumeAverageVec (cube y n) (u ω).grad)) (ENNReal.ofReal q) μ)
        (eLpNorm (fun ω ↦ u ω (yυ + r • e') - u ω yυ) (ENNReal.ofReal q) μ / ENNReal.ofReal r) ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ (-n)) *
          ⨆ x ∈ K, eLpNorm (fun ω ↦ u ω x) (ENNReal.ofReal q) μ)) :
    ∃ C > (0 : ℝ), ∀ (M : ABKModel d) (γ cstar : ℝ),
      IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n j L' : ℤ), n + 2 < j → j ≤ L' →
      ∀ (p : ℝ), 2 ≤ p → ∀ (e' : Vec d), vecNorm e' = 1 → ∀ obs : Observation d n,
      let H (z : Vec d) (ω : ℤ → ShellField d) : Mat d := fun i l ↦
        latticeAverage z n (j - 2) (fun y ↦
          powerRankOne p (observationVector M n e' obs z j y ω) i l)
      let A (ω : ℤ → ShellField d) : Mat d := fun i l ↦
        latticeAverage 0 (j - 2) (L' - 2) (fun z ↦
          (H z ω - ∫ ω', H z ω' ∂M.P.toMeasure) i l)
      Measurable (H 0) ∧ Measurable A ∧
      (∫⁻ ω, ENNReal.ofReal (‖A ω‖ ^ 2) ∂M.P.toMeasure) ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ (-(d : ℤ) * (L' - j))) *
          ∫⁻ ω, ENNReal.ofReal (‖H 0 ω‖ ^ 2) ∂M.P.toMeasure := by
  obtain ⟨B, hB⟩ := cell_matrix_range_count_of_inputs d l_obs
  obtain ⟨_, _, hobs, _⟩ := l_obs
  let B₁ := max B 1
  have hB₁ : 0 < B₁ := (by norm_num : 0 < (1 : ℕ)).trans_le (le_max_right B 1)
  refine ⟨(d : ℝ) ^ 2 * B₁, by positivity, ?_⟩
  intro M γ cstar hM hR n j L' hj hL p hp e' he' obs H A
  let μ := M.P.toMeasure
  let α := cellIndex d (j - 2) (L' - 2)
  have hc : α.ncard = 3 ^ (d * (L' - j).toNat) := by
    change (cellIndex d (j - 2) (L' - 2)).ncard = _
    rw [Prelim.ncard_cellIndex (by omega : j - 2 ≤ L' - 2)]
    congr 2
    omega
  have hα : α.Finite := Set.finite_of_ncard_ne_zero (by rw [hc]; positivity)
  let : Nonempty α := Set.nonempty_coe_sort.mpr
    ((Set.ncard_pos hα).mp (by rw [hc]; positivity))
  let := hα.fintype
  let z (a : α) : Vec d := (3 : ℝ) ^ (j - 2) • fun i ↦ (a.val i : ℝ)
  let near (a b : α) : Prop := ‖z a - z b‖ < (1 + Real.sqrt d) * (3 : ℝ) ^ j
  classical
  have hNear (a : α) : (Finset.univ.filter (near a)).card ≤ B₁ := by
    let s := {b ∈ α | ‖z a - triadicLatticePoint (j - 2) b‖ < (1 + Real.sqrt d) * (3 : ℝ) ^ j}
    have hs : s.Finite := hα.subset fun _ hb ↦ hb.1
    let : Finite s := hs.to_subtype
    let f (b : (↑(Finset.univ.filter (near a)) : Set α)) : s :=
      ⟨b.val.val, b.val.property, (Finset.mem_filter.mp b.property).2⟩
    have hf := Nat.card_le_card_of_injective f (fun b c hh ↦ by
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun t : s ↦ t.val) hh)
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_coe_set_eq] at hf
    exact hf.trans (((hB M γ cstar hM n j L' hj hL p hp e' he' obs a.val a.property).2).trans
      (le_max_left B 1))
  have hFar (a b : α) (hab : ¬ near a b) : IndepFun (H (z a)) (H (z b)) μ :=
    (hB M γ cstar hM n j L' hj hL p hp e' he' obs a.val a.property).1 b.val b.property
      (le_of_not_gt hab)
  have hstat (a : α) :
      ∃ T : (ℤ → ShellField d) → (ℤ → ShellField d),
        MeasurePreserving T μ μ ∧ H (z a) = H 0 ∘ T :=
    ⟨ShellField.translateSequence (z a),
      (shellLaw_invariant M hR (z a) 1 (Matrix.orthogonalGroup (Fin d) ℝ).one_mem).1,
      funext (observation_matrix_cube_translate M hR n j hj.le (z a) e' he' obs p)⟩
  have hObs : Measurable (H 0) := measurable_origin_band_matrix M n j hj.le p hp e' obs
    (fun b ↦ by
      let y : Vec d := (3 : ℝ) ^ n • fun i ↦ (b.val i : ℝ)
      have hz : ∃ k : Fin d → ℤ, (0 : Vec d) = (3 : ℝ) ^ (j - 2) • fun i ↦ (k i : ℝ) :=
        ⟨0, by simp only [Pi.zero_apply, Int.cast_zero]; exact (smul_zero _).symm⟩
      have hy : ∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ) := ⟨b.val, rfl⟩
      have hyz : y ∈ cube 0 (j - 2) := by
        rw [cube, zero_vadd]
        exact b.property
      have ho := hobs M γ cstar hM n j 0 y e' hj.le hz hy hyz
      exact ⟨ho.1, fun r hr ↦ ((ho.2.2 he').2 r hr).1⟩)
  have hA (ω : ℤ → ShellField d) :
      A ω = (Fintype.card α : ℝ)⁻¹ • ∑ a, (H (z a) ω - ∫ ω', H (z a) ω' ∂μ) := by
    ext i l
    simp only [A, latticeAverage, ← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype,
      Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, div_eq_inv_mul, Set.fintypeCard_eq_ncard,
      α, z, μ, zero_add]
  have hvolume : (Fintype.card α : ℝ)⁻¹ = (3 : ℝ) ^ (-(d : ℤ) * (L' - j)) := by
    calc
      _ = ((3 : ℝ) ^ ((d * (L' - j).toNat : ℕ) : ℤ))⁻¹ := by
        rw [zpow_natCast, Set.fintypeCard_eq_ncard, hc]
        norm_cast
      _ = _ := by
        rw [← zpow_neg, Nat.cast_mul, Int.toNat_of_nonneg (by omega : 0 ≤ L' - j), neg_mul]
  refine ⟨hObs, ?_, ?_⟩
  · have hm (a : α) : Measurable (H (z a)) := by
      obtain ⟨T, hT, he⟩ := hstat a
      rw [he]
      exact hObs.comp hT.measurable
    have hAe : A = fun ω ↦ (Fintype.card α : ℝ)⁻¹ • ∑ a, (H (z a) ω - ∫ ω', H (z a) ω' ∂μ) :=
      funext hA
    rw [hAe]
    have hf (a : α) : Measurable (fun ω ↦ H (z a) ω - ∫ ω', H (z a) ω' ∂μ) :=
      (hm a).sub measurable_const
    exact (Finset.measurable_sum Finset.univ fun a _ ↦ hf a).const_smul ((Fintype.card α : ℝ)⁻¹)
  · simp_rw [hA, ← hvolume]
    exact grid_matrix_variance_bound (by omega : 0 < d) hObs.aestronglyMeasurable
      hstat near B₁ hB₁ hNear hFar

end

end AZCondensed.Slopes
