module

public import AZCondensed.Frozen.Defs.freshPairMatrix
public import AZCondensed.Frozen.Defs.observationMoment
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Slopes.Matrix.Power
import AZCondensed.Frozen.eq_solution_iff
import AZCondensed.Frozen.ae_eq_freshTensor_iff
import AZCondensed.Prelim.Grid.Partition
import AZCondensed.Fresh.Real.Binomial
import Algsuperdiff.Section5.Support.ConstantInvariance

/-! The observation matrix at the endpoint of the ladder. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal BigOperators Matrix.Norms.L2Operator

namespace AZCondensed.Slopes

noncomputable section

variable {d : ℕ}

private theorem fresh_zeroTrace_base (M : ABKModel d) (m : ℤ)
    (ω : ℤ → ShellField d) (e : Vec d) :
    freshSolutionZeroTrace M 0 m 0 ω e = 0 := by
  let : NeZero d := neZero_of_model M
  unfold freshSolutionZeroTrace
  dsimp only
  symm
  apply (eq_solution_iff _ _ _ _ _ _ _).2
  intro v
  have hU : IsOpenBoundedConvexDomain (cube (0 : Vec d) m) := by
    rw [AZCondensed.Prelim.cube_eq_axisCube]
    exact isOpenBoundedConvexDomain_axisCube _ _
  obtain ⟨w, _, hw⟩ := ZeroTraceSobolev.exists_h10Function hU v
  have hgrad : (fun x ↦ hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) x) =ᵐ[volume.restrict (cube (0 : Vec d) m)]
      w.toH1Function.grad := by
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v),
      hw ▸ w.toH1Function.coeFn_gradToHilbertVectorL2] with x hx hwx
    rw [hx, hwx]
    rfl
  have hzero := Lp.coeFn_zero (E := Vec d) (p := (2 : ℝ≥0∞))
    (μ := volume.restrict (cube (0 : Vec d) m))
  have hleft : (∫ x in cube (0 : Vec d) m,
      vecDot (matVecMul ((sigmaBar M (m - (0 : ℕ))) • (1 : Mat d))
        (e + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient
          (0 : ZeroTraceSobolev (cube (0 : Vec d) m))) x))
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) x)) = 0 := by
    rw [map_zero, map_zero]
    rw [integral_congr_ae (show _ =ᵐ[volume.restrict (cube (0 : Vec d) m)]
      (fun x ↦ vecDot (matVecMul (sigmaBar M (m - (0 : ℕ)) • (1 : Mat d)) e)
        (w.toH1Function.grad x)) by
      filter_upwards [hgrad, hzero] with x hx hz
      rw [hx, hz]
      simp)]
    exact Algsuperdiff.Section5.Support.setIntegral_vecDot_const_H10_eq_zero
      (Model.cube_isDomain (0 : Vec d) m).2.1.measure_lt_top.ne w _
  rw [hleft]
  simp only [Nat.cast_zero, sub_zero, Finset.Ioc_self, ShellField.sum_empty]
  have hforcing (hf : MemLp (fun x : Vec d ↦ matVecMul ((ShellField.zero d : ShellField d) x) e) 2
      (volume.restrict (cube (0 : Vec d) m))) : hf.toLp _ = 0 := by
    have he : (fun x : Vec d ↦ matVecMul ((ShellField.zero d : ShellField d) x) e) = 0 := by
      funext x
      change matVecMul (0 : Mat d) e = 0
      exact Matrix.zero_mulVec _
    exact (hf.toLp_congr MemLp.zero (ae_of_all _ (congrFun he))).trans (MemLp.toLp_zero _)
  rw [hforcing, eq_comm, neg_eq_zero]
  rw [integral_congr_ae (show _ =ᵐ[volume.restrict (cube (0 : Vec d) m)] (fun _ ↦ (0 : ℝ)) by
    filter_upwards [hzero] with x hx
    rw [hx]
    simp [vecDot])]
  exact integral_zero _ _

private theorem average_freshTensor_base (M : ABKModel d) (n : ℤ)
    (ω : ℤ → ShellField d) :
    volumeAverageMat (cube (0 : Vec d) n) (freshTensor M 0 (n + 2) 0 ω) = 0 := by
  have ht := (ae_eq_freshTensor_iff M 0 (n + 2) 0 ω (fun _ ↦ 0)).2 (fun e ↦ by
    rw [fresh_zeroTrace_base, map_zero, map_zero]
    filter_upwards [Lp.coeFn_zero (E := Vec d) (p := 2)
      (μ := volume.restrict (cube (0 : Vec d) (n + 2)))] with x hx
    rw [hx]
    exact Matrix.zero_mulVec _)
  have hsub : cube (0 : Vec d) n ⊆ cube (0 : Vec d) (n + 2) := by
    rw [AZCondensed.Prelim.cube_subset_cube_iff (by omega)]
    simp only [sub_self, norm_zero, mul_zero, sub_nonneg]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  ext i j
  change volumeAverage (cube 0 n) (fun x ↦ freshTensor M 0 (n + 2) 0 ω x i j) = 0
  apply volumeAverage_eq_zero_of_integral_eq_zero
  rw [integral_congr_ae (show _ =ᵐ[volume.restrict (cube (0 : Vec d) n)] (fun _ ↦ (0 : ℝ)) by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub ht] with x hx
    rw [← hx]
    rfl)]
  exact integral_zero _ _

private theorem base_cellIndex_eq_singleton (d : ℕ) (n : ℤ) :
    cellIndex d n n = {0} := by
  have hc : (cellIndex d n n).ncard = 1 := by
    rw [AZCondensed.Prelim.ncard_cellIndex le_rfl]
    simp
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hc
  have hz : (0 : Fin d → ℤ) ∈ cellIndex d n n := by
    change (3 : ℝ) ^ n • (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) ∈
      openCubeSet (originCube d n)
    simp only [Pi.zero_apply, Int.cast_zero]
    rw [show (fun _ : Fin d ↦ (0 : ℝ)) = 0 by rfl, smul_zero, mem_openCubeSet_originCube_iff]
    intro i
    simp only [Pi.zero_apply]
    have hpos : (0 : ℝ) < (1 / 2) * (3 : ℝ) ^ n := by positivity
    exact ⟨by linarith only [hpos], hpos⟩
  rw [ha] at hz
  rw [ha, ← Set.mem_singleton_iff.mp hz]

private theorem exists_base_rankOne_perturbation_constant (K : ℝ) (hK : 0 < K) :
    ∃ B > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (p γ : ℝ) (_hp : 2 ≤ p) (_hγ : 0 < γ) (_hγp : p * Real.sqrt γ ≤ 1)
      (v : Ω → Vec d) (e' : Vec d) (_he' : vecNorm e' = 1)
      (_hv : AEMeasurable v μ),
      (∀ q : ℝ, 1 ≤ q → q ≤ 4 * p →
        (∫⁻ ω, (ENNReal.ofReal (vecNorm (v ω - e'))) ^ q ∂μ) ^ (1 / q) ≤
          ENNReal.ofReal (K * Real.sqrt (q * γ))) →
      ∫⁻ ω, ENNReal.ofReal ‖powerRankOne p (v ω) - powerRankOne p e'‖ ∂μ ≤
        ENNReal.ofReal (B * p * Real.sqrt γ) := by
  obtain ⟨A, hA, hbin⟩ := AZCondensed.Fresh.RealMoment.exists_integral_one_add_abs_rpow_le K
  refine ⟨2 * K * Real.sqrt 2 * Real.sqrt A, by positivity, ?_⟩
  intro Ω _ μ _ p γ hp hγ hγp v e' he' hv hmoment
  let Z (ω : Ω) := vecNorm (v ω - e')
  have hp0 : 0 < p := by linarith
  have hZ0 (ω) : 0 ≤ Z ω := vecNorm_nonneg _
  have hZmeas : AEStronglyMeasurable Z μ :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).norm.measurable.comp_aemeasurable
      (hv.sub aemeasurable_const)).aestronglyMeasurable
  have hscaled (q : ℝ) (hq : 1 ≤ q) (hqp : q ≤ 4 * p) :
      (∫⁻ ω, (ENNReal.ofReal (Z ω)) ^ q ∂μ) ^ (1 / q) ≤
        ENNReal.ofReal (K * Real.sqrt q / p) := by
    refine (hmoment q hq hqp).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.sqrt_mul (by linarith : 0 ≤ q), le_div_iff₀ hp0]
    calc
      _ = K * Real.sqrt q * (p * Real.sqrt γ) := by ring
      _ ≤ _ := by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hγp (by positivity : 0 ≤ K * Real.sqrt q)
  have hreal (q : ℕ) (hq : 1 ≤ q) (hqp : q ≤ ⌈3 * p⌉₊) :
      Integrable (fun ω ↦ |Z ω| ^ q) μ ∧
        (∫ ω, |Z ω| ^ q ∂μ) ^ (1 / (q : ℝ)) ≤ K * Real.sqrt q / p := by
    have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hqmax : (q : ℝ) ≤ 4 * p := (Nat.cast_le.mpr hqp).trans
      ((Nat.ceil_lt_add_one (by positivity : 0 ≤ 3 * p)).le.trans (by linarith))
    have hb := hscaled q hqR hqmax
    have hfinite : (∫⁻ ω, ENNReal.ofReal (Z ω) ^ (q : ℝ) ∂μ) ≠ ⊤ := by
      intro he
      rw [he, ENNReal.top_rpow_of_pos (by positivity)] at hb
      exact ENNReal.ofReal_ne_top (top_unique hb)
    have heq (ω : Ω) : ENNReal.ofReal (Z ω) ^ (q : ℝ) = ENNReal.ofReal (Z ω ^ q) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (hZ0 ω) (Nat.cast_nonneg q), Real.rpow_natCast]
    simp_rw [heq] at hfinite hb
    have hI : Integrable (fun ω ↦ Z ω ^ q) μ :=
      (lintegral_ofReal_ne_top_iff_integrable (hZmeas.pow _) (ae_of_all _ (fun ω ↦ pow_nonneg (hZ0 ω) _))).mp hfinite
    simp_rw [abs_of_nonneg (hZ0 _)]
    refine ⟨hI, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun ω ↦ pow_nonneg (hZ0 ω) _)) hI.aestronglyMeasurable,
      ENNReal.toReal_rpow]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq (ENNReal.toReal_ofReal (by positivity))
  obtain ⟨hI, hbound⟩ := hbin μ p hp Z hreal
  simp_rw [abs_of_nonneg (hZ0 _)] at hI hbound
  let W (ω : Ω) := (1 + Z ω) ^ (p - 1)
  have hW0 (ω) : 0 ≤ W ω := Real.rpow_nonneg (by linarith only [hZ0 ω] : 0 ≤ 1 + Z ω) _
  have hWm : AEMeasurable W μ :=
    (Real.continuous_rpow_const (by linarith : 0 ≤ p - 1)).measurable.comp_aemeasurable
      (aemeasurable_const.add hZmeas.aemeasurable)
  have hWbound : (∫⁻ ω, ENNReal.ofReal (W ω) ^ (2 : ℝ) ∂μ) ≤ ENNReal.ofReal A := by
    calc
      _ ≤ ∫⁻ ω, ENNReal.ofReal ((1 + Z ω) ^ (3 * p)) ∂μ := by
        apply lintegral_mono
        intro ω
        change ENNReal.ofReal (W ω) ^ (2 : ℝ) ≤ ENNReal.ofReal ((1 + Z ω) ^ (3 * p))
        rw [ENNReal.ofReal_rpow_of_nonneg (hW0 ω) (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        dsimp only [W]
        rw [← Real.rpow_mul (by linarith only [hZ0 ω] : 0 ≤ 1 + Z ω)]
        exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (hZ0 ω)) (by linarith)
      _ ≤ _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hI
          (ae_of_all _ (fun ω ↦ Real.rpow_nonneg (by linarith only [hZ0 ω]) _))]
        exact ENNReal.ofReal_le_ofReal hbound
  have hWroot : (∫⁻ ω, ENNReal.ofReal (W ω) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.sqrt A) := by
    rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hA.le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact ENNReal.rpow_le_rpow hWbound (by norm_num)
  have hpoint (ω) : ‖powerRankOne p (v ω) - powerRankOne p e'‖ ≤ 2 * p * Z ω * W ω := by
    have hvle : vecNorm (v ω) ≤ 1 + Z ω := by
      have h := norm_add_le (WithLp.toLp 2 (v ω - e') : EuclideanSpace ℝ (Fin d))
        (WithLp.toLp 2 e')
      change vecNorm (v ω - e' + e') ≤ vecNorm (v ω - e') + vecNorm e' at h
      rw [sub_add_cancel, he', add_comm] at h
      exact h
    have hV : vecNorm (v ω) ^ (p - 1) ≤ W ω :=
      Real.rpow_le_rpow (vecNorm_nonneg _) hvle (by linarith)
    have hW1 : 1 ≤ W ω := Real.one_le_rpow (le_add_of_nonneg_right (hZ0 ω)) (by linarith)
    rw [← matrixOperatorNorm_eq_l2_opNorm]
    refine (matrixOperatorNorm_powerRankOne_sub_le hp (v ω) e').trans ?_
    rw [he', Real.one_rpow]
    calc
      _ ≤ p * Z ω * (W ω + W ω) := by
        exact mul_le_mul_of_nonneg_left (add_le_add hV hW1) (mul_nonneg hp0.le (hZ0 ω))
      _ = _ := by ring
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (2 * p) * (ENNReal.ofReal (Z ω) * ENNReal.ofReal (W ω)) ∂μ := by
      apply lintegral_mono
      intro ω
      change ENNReal.ofReal ‖powerRankOne p (v ω) - powerRankOne p e'‖ ≤
        ENNReal.ofReal (2 * p) * (ENNReal.ofReal (Z ω) * ENNReal.ofReal (W ω))
      rw [← ENNReal.ofReal_mul (hZ0 ω), ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * p), ← mul_assoc]
      exact ENNReal.ofReal_le_ofReal (hpoint ω)
    _ = ENNReal.ofReal (2 * p) * (∫⁻ ω, ENNReal.ofReal (Z ω) * ENNReal.ofReal (W ω) ∂μ) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (2 * p) * (ENNReal.ofReal (K * Real.sqrt (2 * γ)) * ENNReal.ofReal (Real.sqrt A)) := by
      apply mul_le_mul' le_rfl
      refine (ENNReal.lintegral_mul_le_Lp_mul_Lq μ (p := 2) (q := 2)
        (by norm_num [Real.holderConjugate_iff]) (hZmeas.aemeasurable.ennreal_ofReal)
        hWm.ennreal_ofReal).trans ?_
      exact mul_le_mul' (hmoment 2 (by norm_num) (by linarith)) hWroot
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ K * Real.sqrt (2 * γ)),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * p), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring

/-- Proposition 8.4 (base cell perturbation). The endpoint observation is close to the deterministic
direction in each startup moment, and its matrix is close to the corresponding rank-one matrix. -/
theorem base_cell_matrix_perturbation_of_inputs (d J : ℕ) (cstar : ℝ)
    (e_obs_direct :
      ∃ C₀ C γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 0 < C ∧
        0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ (n : ℤ) (g : ℕ), (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ →
        ∀ a ∈ cellIndex d n (n + 2 + (g : ℤ) - 2),
        ∀ (e' : Vec d), vecNorm e' = 1 → ∀ obs : Observation d n,
        let y : Vec d := (3 : ℝ) ^ n • fun i ↦ (a i : ℝ)
        let m := n + 2 + (g : ℤ)
        let η := observationVector M n e' obs 0 m y
        AEMeasurable η M.P.toMeasure ∧
        ∀ q : ℝ, 1 ≤ q → q ≤ 4 * p →
          (∫⁻ ω, (ENNReal.ofReal
            (vecNorm (η ω - matVecMul (matTranspose (freshPairMatrix M 0 y m (n + 2) ω)) e'))) ^ q
            ∂M.P.toMeasure) ^ (1 / q) ≤ ENNReal.ofReal (C * Real.sqrt (q * γ))) :
    ∃ C₀ C γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 0 < C ∧
      0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ) (e' : Vec d), vecNorm e' = 1 → ∀ obs : Observation d n,
      let η := observationVector M n e' obs 0 (n + 2) 0
      let H (ω : ℤ → ShellField d) : Mat d := fun i j ↦
        latticeAverage 0 n (n + 2 - 2) (fun y ↦
          powerRankOne p (observationVector M n e' obs 0 (n + 2) y ω) i j)
      (∀ q : ℝ, 1 ≤ q → q ≤ 4 * p →
        (∫⁻ ω, (ENNReal.ofReal (vecNorm (η ω - e'))) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
          ENNReal.ofReal (C * Real.sqrt (q * γ)) ∧ C * Real.sqrt (q * γ) ≤ C * Real.sqrt q / p) ∧
      AEMeasurable H M.P.toMeasure ∧ Integrable (fun ω ↦ ‖H ω‖) M.P.toMeasure ∧
      (∫⁻ ω, ENNReal.ofReal ‖H ω - powerRankOne p e'‖ ∂M.P.toMeasure) ≤
        ENNReal.ofReal (C * p * Real.sqrt γ) := by
  obtain ⟨C₀, K, γ₀, hC₀, hK, hγ₀, hγ₀', hdir⟩ := e_obs_direct
  obtain ⟨B, hB, hmatrix⟩ := exists_base_rankOne_perturbation_constant (d := d) K hK
  refine ⟨C₀, max K B, γ₀, hC₀, hK.trans_le (le_max_left _ _), hγ₀, hγ₀', ?_⟩
  intro γ hγ hγmax p hp hrange M hM hR n e' he' obs η H
  have hC₀₁ : 1 ≤ C₀ := (by norm_num : (1 : ℝ) ≤ 256).trans ((le_max_left _ _).trans hC₀)
  have hγ₁ : γ < 1 := (hγmax.trans hγ₀').trans_lt
    (inv_lt_one_of_one_lt₀ (lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hC₀)))
  have hh : 0 < blockLength γ :=
    Int.ceil_pos.2 (mul_pos (by norm_num)
      (abs_pos.2 (Real.logb_neg (by norm_num) hγ hγ₁).ne))
  have hh₁ : (1 : ℝ) ≤ blockLength γ := by exact_mod_cast (show 1 ≤ blockLength γ by omega)
  have hγp : p * Real.sqrt γ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow, Real.sq_sqrt hγ.le, one_pow]
    exact (le_mul_of_one_le_right (by positivity) hh₁).trans
      (hrange.trans (inv_le_one_of_one_le₀ hC₀₁))
  have hindex : cellIndex d n (n + 2 + (0 : ℕ) - 2) = {0} := by
    rw [show n + 2 + (0 : ℕ) - 2 = n by omega]
    exact base_cellIndex_eq_singleton d n
  have h := hdir γ hγ hγmax p hp hrange M hM hR n 0 (by positivity) 0
    (by rw [hindex]; exact Set.mem_singleton _) e' he' obs
  have hy : (3 : ℝ) ^ n • (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) = 0 := by
    simp only [Pi.zero_apply, Int.cast_zero]
    exact smul_zero _
  have hpair (ω : ℤ → ShellField d) : freshPairMatrix M 0 0 (n + 2) (n + 2) ω = 1 := by
    unfold freshPairMatrix
    rw [sub_self, Int.toNat_zero, show n + 2 - 2 = n by omega, average_freshTensor_base, add_zero]
  have ht : matVecMul (matTranspose (1 : Mat d)) e' = e' :=
    show Matrix.mulVec (1 : Mat d).transpose e' = e' by rw [Matrix.transpose_one, Matrix.one_mulVec]
  dsimp only at h
  simp only [Nat.cast_zero, add_zero, hy, hpair, ht] at h
  have hH (ω : ℤ → ShellField d) : H ω = powerRankOne p (η ω) := by
    ext i j
    simp only [H, η, latticeAverage, show n + 2 - 2 = n by omega,
      base_cellIndex_eq_singleton, finsum_mem_singleton, Set.ncard_singleton,
      Nat.cast_one, div_one, hy, add_zero]
  constructor
  · intro q hq hqp
    refine ⟨(h.2 q hq hqp).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (Real.sqrt_nonneg _))), ?_⟩
    rw [Real.sqrt_mul (by linarith : 0 ≤ q), le_div_iff₀ (by linarith : 0 < p)]
    calc
      _ = max K B * Real.sqrt q * (p * Real.sqrt γ) := by ring
      _ ≤ _ := by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hγp (by positivity : 0 ≤ max K B * Real.sqrt q)
  · have hb := (hmatrix M.P.toMeasure p γ hp hγ hγp η e' he' h.1 h.2).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right K B) (by linarith)) (Real.sqrt_nonneg _)))
    have hh : AEMeasurable H M.P.toMeasure := by
      rw [funext hH]
      have hη : AEMeasurable η M.P.toMeasure := h.1
      have hn : AEMeasurable (fun ω ↦ vecNorm (η ω)) M.P.toMeasure :=
        (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).norm.measurable.comp_aemeasurable hη
      have hw := (Real.continuous_rpow_const (by linarith : 0 ≤ p - 2)).measurable.comp_aemeasurable hn
      refine aemeasurable_pi_iff.2 fun i ↦ aemeasurable_pi_iff.2 fun j ↦ ?_
      exact hw.mul (((measurable_pi_apply i).comp_aemeasurable hη).mul
        ((measurable_pi_apply j).comp_aemeasurable hη))
    have hbH : (∫⁻ ω, ENNReal.ofReal ‖H ω - powerRankOne p e'‖ ∂M.P.toMeasure) ≤
        ENNReal.ofReal (max K B * p * Real.sqrt γ) := by
      simp only [hH]
      exact hb
    have hm : AEStronglyMeasurable (fun ω ↦ ‖H ω - powerRankOne p e'‖) M.P.toMeasure :=
      (hh.sub aemeasurable_const).aestronglyMeasurable.norm
    have hD : Integrable (fun ω ↦ ‖H ω - powerRankOne p e'‖) M.P.toMeasure :=
      (lintegral_ofReal_ne_top_iff_integrable hm (ae_of_all _ fun _ ↦ norm_nonneg _)).mp
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbH)
    refine ⟨hh, ?_, hbH⟩
    refine (hD.add (integrable_const ‖powerRankOne p e'‖)).mono_nonneg
      hh.aestronglyMeasurable.norm (ae_of_all _ fun _ ↦ norm_nonneg _) (ae_of_all _ fun ω ↦ ?_)
    simpa only [Pi.add_apply, sub_add_cancel] using norm_add_le (H ω - powerRankOne p e') (powerRankOne p e')

end

end AZCondensed.Slopes
