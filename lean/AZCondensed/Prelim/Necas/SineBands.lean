module

public import AZCondensed.Prelim.Necas.SineFinite
public import AZCondensed.Frozen.Defs.cube
public import Homogenization.CoarseGraining.Definitions
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import AZCondensed.Prelim.Cubes.Geometry
import Homogenization.Sobolev.Foundations.ZeroTraceAverages
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Triadic spectral bands of the Dirichlet sine expansion

Each band contains finitely many modes, and grouping the graph Hilbert basis
series therefore yields convergence in H¹₀. Parseval gives the stated sharp
frequency estimates on each band. -/

public section

open MeasureTheory Homogenization Real Set Filter DivergenceFormProcess.Form
open scoped InnerProductSpace Topology Pointwise

namespace AZCondensed.Necas

variable {d : ℕ}

private noncomputable def sineBandIndex (L : ℤ) (ω : ℝ) : {j : ℤ // j ≤ L} :=
  ⟨min L (-⌈Real.logb 3 ω⌉), min_le_left _ _⟩

private theorem sineBand_bounds (L : ℤ) {ω : ℝ} (hω : 0 < ω) :
    let j := sineBandIndex L ω
    ω ≤ (3 : ℝ) ^ (-j.1) ∧ (j.1 < L → (3 : ℝ) ^ (-j.1 - 1) < ω) := by
  let n := ⌈Real.logb 3 ω⌉
  have hhi : ω ≤ (3 : ℝ) ^ n := by
    rw [← Real.rpow_intCast]
    exact (Real.logb_le_iff_le_rpow (by norm_num) hω).mp (Int.le_ceil _)
  have hlo : (3 : ℝ) ^ (n - 1) < ω := by
    rw [← Real.rpow_intCast]
    apply (Real.lt_logb_iff_rpow_lt (by norm_num) hω).mp
    push_cast
    have h := Int.ceil_lt_add_one (Real.logb 3 ω)
    linarith only [h]
  change ω ≤ (3 : ℝ) ^ (-min L (-n)) ∧
    (min L (-n) < L → (3 : ℝ) ^ (-min L (-n) - 1) < ω)
  by_cases hn : -n ≤ L
  · rw [min_eq_right hn, neg_neg]
    exact ⟨hhi, fun _ => hlo⟩
  · rw [min_eq_left (le_of_not_ge hn)]
    refine ⟨hhi.trans (zpow_le_zpow_right₀ (by norm_num) (by omega)), fun h => ?_⟩
    omega

private theorem finite_sineBand [NeZero d] {T : ℝ} (hT : 0 < T) (L : ℤ)
    (j : {j : ℤ // j ≤ L}) :
    ((fun k : Fin d → ℕ => sineBandIndex L (√(sineLambda T k))) ⁻¹' {j}).Finite := by
  let N := ⌈T * (3 : ℝ) ^ (-j.1) / π⌉₊
  refine (Set.Finite.pi' fun _ : Fin d => Set.finite_le_nat N).subset ?_
  intro k hk i
  have hk' : sineBandIndex L (√(sineLambda T k)) = j := hk
  have hb := (sineBand_bounds L (sqrt_pos.2 (sineLambda_pos hT k))).1
  rw [hk'] at hb
  have hwi : 0 ≤ sineFreq T k i := by unfold sineFreq; positivity
  have hi : sineFreq T k i ≤ √(sineLambda T k) := by
    apply (Real.le_sqrt hwi (sineLambda_nonneg T k)).2
    exact Finset.single_le_sum (f := fun l => sineFreq T k l ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hki : (k i : ℝ) ≤ T * (3 : ℝ) ^ (-j.1) / π := by
    have h := hi.trans hb
    unfold sineFreq at h
    rw [div_le_iff₀ hT] at h
    apply (le_div_iff₀ pi_pos).2
    linarith [pi_pos]
  exact_mod_cast hki.trans (Nat.le_ceil _)

private theorem hessian_operatorNorm_le_frobenius {U : Set (Vec d)} {w : H1Function U}
    (H : HasWeakHessianOn U w) :
    Integrable (fun x => Book.Ch02.matrixOperatorNorm (fun i j => H.hess i j x) ^ 2)
        (volume.restrict U) ∧
      √(∫ x in U, Book.Ch02.matrixOperatorNorm (fun i j => H.hess i j x) ^ 2) ≤
        √(∑ i, ∑ j, ‖H.hessCoordToScalarL2 i j‖ ^ 2) := by
  let A : Vec d → Mat d := fun x i j => H.hess i j x
  have hA : AEMeasurable A (volume.restrict U) :=
    AEMeasurable.of_eval fun i => AEMeasurable.of_eval fun j => (H.hess_memL2 i j).aemeasurable
  have hc : Continuous (fun M : Mat d => Book.Ch02.matrixOperatorNorm M ^ 2) := by
    let f := (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap
    exact (f.continuous_of_finiteDimensional.norm).pow 2
  have hF : Integrable (fun x => ∑ i, ∑ j, H.hess i j x ^ 2) (volume.restrict U) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (H.hess_memL2 i j).integrable_sq
  have hpt : ∀ x, Book.Ch02.matrixOperatorNorm (A x) ^ 2 ≤ ∑ i, ∑ j, H.hess i j x ^ 2 := by
    intro x
    have h := pow_le_pow_left₀ (Book.Ch02.matrixOperatorNorm_nonneg (A x))
      (Book.Ch02.matrixOperatorNorm_le_matrixFrobeniusNorm (A x)) 2
    rw [Book.Ch02.matrixFrobeniusNorm, sq_sqrt (Book.Ch02.matrixFrobeniusNormSq_nonneg _)] at h
    exact h
  have hI : Integrable (fun x => Book.Ch02.matrixOperatorNorm (A x) ^ 2) (volume.restrict U) :=
    hF.mono_nonneg (hc.measurable.comp_aemeasurable hA).aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ hpt)
  refine ⟨hI, Real.sqrt_le_sqrt ?_⟩
  refine (integral_mono hI hF hpt).trans_eq ?_
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← real_inner_self_eq_norm_sq, HasWeakHessianOn.hessCoordToScalarL2,
        Homogenization.toScalarL2, inner_toLp_eq_integral_mul]
      simp only [pow_two]
    · intro j _
      exact (H.hess_memL2 i j).integrable_sq
  · intro i _
    exact integrable_finsetSum _ fun j _ => (H.hess_memL2 i j).integrable_sq

/-- Lemma 3.2 (sine modes). The Dirichlet sine expansion grouped into triadic frequency bands
converges in H¹₀. Each finite band has the sharp Hessian and oscillation estimates, and its mean
gradient vanishes. We use the operator norm for the Hessian, as prescribed by the paper. Norm
inequalities may use unnormalized L² throughout. -/
theorem exists_dirichlet_sine_band_decomposition [NeZero d] (z : Vec d) (k L : ℤ)
    (_hLk : L ≤ k) (v : ZeroTraceSobolev (cube z k)) :
    let a : Vec d := fun i => z i - (3 : ℝ) ^ k / 2
    let T : ℝ := (3 : ℝ) ^ k
    ∃ V : {j : ℤ // j ≤ L} → ZeroTraceSobolev (cube z k),
      HasSum V v ∧ ∀ j : {j : ℤ // j ≤ L},
        ∃ (S : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℝ)
          (w : H10Function (cube z k)) (H : HasWeakHessianOn (cube z k) w.toH1Function)
          (hΔ : MemScalarL2 (cube z k) (fun x => ∑ i, H.hess i i x)),
          (∀ m ∈ S, √(sineLambda T m) ≤ (3 : ℝ) ^ (-j.1) ∧
            (j.1 < L → (3 : ℝ) ^ (-j.1 - 1) < √(sineLambda T m))) ∧
          w.toFun = (fun x => ∑ m ∈ S, c m * sineMode a T 0 m x) ∧
          ZeroTraceSobolev.ofH10Function w = V j ∧
          Integrable (fun x => Book.Ch02.matrixOperatorNorm (fun i l => H.hess i l x) ^ 2)
            (volume.restrict (cube z k)) ∧
          √(∫ x in cube z k, Book.Ch02.matrixOperatorNorm (fun i l => H.hess i l x) ^ 2) ≤
            ‖Homogenization.toScalarL2 hΔ‖ ∧
          ‖Homogenization.toScalarL2 hΔ‖ ≤ (3 : ℝ) ^ (-j.1) * ‖w.toH1Function.gradToHilbertVectorL2‖ ∧
          (j.1 < L → ‖w.toH1Function.toScalarL2‖ ≤ (3 : ℝ) ^ (j.1 + 1) * ‖w.toH1Function.gradToHilbertVectorL2‖) ∧
          volumeAverageVec (cube z k) w.grad = 0 := by
  classical
  dsimp only
  revert v
  rw [AZCondensed.Prelim.cube_eq_axisCube]
  intro v
  let a : Vec d := fun i => z i - (3 : ℝ) ^ k / 2
  let T : ℝ := (3 : ℝ) ^ k
  have hT : 0 < T := by dsimp [T]; positivity
  let b := sineGraphBasis (a := a) hT
  let idx := fun m : Fin d → ℕ => sineBandIndex L (√(sineLambda T m))
  let S := fun j : {j : ℤ // j ≤ L} => (finite_sineBand (d := d) hT L j).toFinset
  let c := fun m : Fin d → ℕ => b.repr v m * (√((T / 2) ^ d * (1 + sineLambda T m)))⁻¹
  let V := fun j : {j : ℤ // j ≤ L} => ∑ m ∈ S j, c m • sineGraphMode (a := a) hT m
  have hS : ∀ j, ↑(S j) = idx ⁻¹' {j} := fun j => Set.Finite.coe_toFinset _
  have hb : ∀ j m, m ∈ S j → √(sineLambda T m) ≤ (3 : ℝ) ^ (-j.1) ∧
      (j.1 < L → (3 : ℝ) ^ (-j.1 - 1) < √(sineLambda T m)) := by
    intro j m hm
    have he : idx m = j := by
      change m ∈ (↑(S j) : Set (Fin d → ℕ)) at hm
      rw [hS] at hm
      exact hm
    have h := sineBand_bounds L (sqrt_pos.2 (sineLambda_pos hT m))
    change idx m = j at he
    change √(sineLambda T m) ≤ (3 : ℝ) ^ (-(idx m).1) ∧
      ((idx m).1 < L → (3 : ℝ) ^ (-(idx m).1 - 1) < √(sineLambda T m)) at h
    rwa [he] at h
  have hsum : HasSum V v := by
    have h := (b.hasSum_repr v).tsum_fiberwise idx
    convert h using 1
    funext j
    rw [← hS j]
    change V j = ∑' m : ↥(S j), b.repr v m • b m
    calc V j = ∑ m ∈ S j, b.repr v m • b m := by
           refine Finset.sum_congr rfl fun m _ => ?_
           rw [show b m = sineGraphUnit (a := a) hT m from congrFun (coe_sineGraphBasis hT) m,
             sineGraphUnit, smul_smul]
      _ = _ := (Finset.tsum_subtype (S j) (fun m => b.repr v m • b m)).symm
  refine ⟨V, hsum, fun j => ?_⟩
  obtain ⟨w, H, hΔ, hw, hf, hval, hgrad, hhess, htrace⟩ :=
    exists_sineCombination_parseval (a := a) hT (S j) c
  obtain ⟨hHI, hHle⟩ := hessian_operatorNorm_le_frobenius H
  refine ⟨S j, c, w, H, hΔ, hb j, hf, hw, hHI, ?_, ?_, ?_, ?_⟩
  · refine hHle.trans_eq ?_
    rw [hhess, ← htrace, Real.sqrt_sq (norm_nonneg _)]
  · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))).mp
    rw [htrace, mul_pow, hgrad]
    calc
      (T / 2) ^ d * ∑ m ∈ S j, c m ^ 2 * sineLambda T m ^ 2 ≤
          (T / 2) ^ d * ∑ m ∈ S j, ((3 : ℝ) ^ (-j.1)) ^ 2 * (c m ^ 2 * sineLambda T m) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine Finset.sum_le_sum fun m hm => ?_
        have hlambda : sineLambda T m ≤ ((3 : ℝ) ^ (-j.1)) ^ 2 := by
          rw [← sq_sqrt (sineLambda_nonneg T m)]
          exact pow_le_pow_left₀ (sqrt_nonneg _) (hb j m hm).1 2
        calc c m ^ 2 * sineLambda T m ^ 2 = (c m ^ 2 * sineLambda T m) * sineLambda T m := by ring
          _ ≤ (c m ^ 2 * sineLambda T m) * ((3 : ℝ) ^ (-j.1)) ^ 2 :=
            mul_le_mul_of_nonneg_left hlambda (mul_nonneg (sq_nonneg _) (sineLambda_nonneg _ _))
          _ = _ := mul_comm _ _
      _ = _ := by rw [← Finset.mul_sum]; ring
  · intro hj
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))).mp
    rw [hval, mul_pow, hgrad]
    calc
      (T / 2) ^ d * ∑ m ∈ S j, c m ^ 2 ≤
          (T / 2) ^ d * ∑ m ∈ S j, ((3 : ℝ) ^ (j.1 + 1)) ^ 2 * (c m ^ 2 * sineLambda T m) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine Finset.sum_le_sum fun m hm => ?_
        have ha : 0 < (3 : ℝ) ^ (j.1 + 1) := by positivity
        have hl := (hb j m hm).2 hj
        have hident : (3 : ℝ) ^ (-j.1 - 1) = ((3 : ℝ) ^ (j.1 + 1))⁻¹ := by
          rw [← zpow_neg]
          congr 1
          omega
        have h1 := mul_le_mul_of_nonneg_left hl.le ha.le
        rw [hident, mul_inv_cancel₀ ha.ne'] at h1
        have h2 := pow_le_pow_left₀ zero_le_one h1 2
        rw [one_pow, mul_pow, sq_sqrt (sineLambda_nonneg T m)] at h2
        calc c m ^ 2 = c m ^ 2 * 1 := by rw [mul_one]
          _ ≤ c m ^ 2 * (((3 : ℝ) ^ (j.1 + 1)) ^ 2 * sineLambda T m) :=
            mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
          _ = _ := by ring
      _ = _ := by rw [← Finset.mul_sum]; ring
  · funext i
    apply volumeAverage_eq_zero_of_integral_eq_zero
    exact congrFun (w.isPotentialZeroTraceOn.integral_eq_zero) i

end AZCondensed.Necas
