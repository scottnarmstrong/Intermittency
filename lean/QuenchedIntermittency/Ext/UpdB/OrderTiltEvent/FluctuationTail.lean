module

public import AnomalousScaling.Fresh.Shell.Matrix
public import QuenchedIntermittency.Ext.UpdB.OrderTilt.Shells
public import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.FluctuationMoment
public import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Shell.Solution
import AnomalousScaling.Fresh.Cov.CubeMoments
import AnomalousScaling.Fresh.Shell.Displays
import AnomalousScaling.TwoLevel.B12.LocalizedPairing
import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.HilbertSum
import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.OneShellMean

/-! # The tail of the tilt fluctuation

Section 11, Step 6c. Under the tilted law the centred one-shell matrices of the shells of a block
are independent. The cosh estimate bounds the tail of the normalized `L²` norm of the columns of
their sum on the cube of the block and on every subset of positive measure.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization DivergenceFormProcess.Form
open Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Fresh AnomalousScaling.SubGaussian
open QuenchedIntermittency.OrderTilt
open scoped ENNReal

namespace QuenchedIntermittency.OrderTiltEvent

variable {d : ℕ} [NeZero d]

/-- The sum over the shells `k ∈ s` of the one-shell matrices on `□_l` of `ω_k - m_k`. -/
@[expose] noncomputable def blockFluctuation (l : ℤ) (s : Finset ℤ) (m : ℤ → ShellField d)
    (ω : ℤ → ShellField d) (x : Vec d) : Mat d :=
  ∑ k ∈ s, (oneShellMatrix (cube_isDomain (0 : Vec d) l) (ω k) x -
    oneShellMatrix (cube_isDomain (0 : Vec d) l) (m k) x)

/-- The columns of the fluctuation are the gradients of the Dirichlet solutions. -/
theorem blockFluctuation_mulVec_ae (l : ℤ) (s : Finset ℤ) (m ω : ℤ → ShellField d) (ξ : Vec d) :
    (∑ k ∈ s, (oneShellGrad (cube_isDomain (0 : Vec d) l) (ω k) ξ -
      oneShellGrad (cube_isDomain (0 : Vec d) l) (m k) ξ) : HilbertVectorL2 (cube (0 : Vec d) l))
      =ᵐ[volume.restrict (cube (0 : Vec d) l)]
        fun x ↦ HilbertVec.ofVec (matVecMul (blockFluctuation l s m ω x) ξ) := by
  classical
  have hlin (A : Finset ℤ) (B : ℤ → Mat d) :
      matVecMul (∑ k ∈ A, B k) ξ = ∑ k ∈ A, matVecMul (B k) ξ :=
    Matrix.sum_mulVec _ _ _
  have hone (j : ShellField d) : oneShellGrad (cube_isDomain (0 : Vec d) l) j ξ
      =ᵐ[volume.restrict (cube (0 : Vec d) l)] fun x ↦ HilbertVec.ofVec
        (matVecMul (oneShellMatrix (cube_isDomain (0 : Vec d) l) j x) ξ) := by
    filter_upwards [oneShellMatrix_mulVec_ae (cube_isDomain (0 : Vec d) l) j ξ] with x hx
    rw [hx, HilbertVec.ofVec_toVec]
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, blockFluctuation]
    filter_upwards [Lp.coeFn_zero (HilbertVec d) 2 (volumeMeasureOn (cube (0 : Vec d) l))] with x hx
    rw [hx, show matVecMul (0 : Mat d) ξ = 0 from Matrix.zero_mulVec _]
    exact ((HilbertVec.ofVecL d).map_zero).symm
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    filter_upwards [Lp.coeFn_add (oneShellGrad (cube_isDomain (0 : Vec d) l) (ω k) ξ -
        oneShellGrad (cube_isDomain (0 : Vec d) l) (m k) ξ)
        (∑ k ∈ s, (oneShellGrad (cube_isDomain (0 : Vec d) l) (ω k) ξ -
          oneShellGrad (cube_isDomain (0 : Vec d) l) (m k) ξ)),
      Lp.coeFn_sub (oneShellGrad (cube_isDomain (0 : Vec d) l) (ω k) ξ)
        (oneShellGrad (cube_isDomain (0 : Vec d) l) (m k) ξ), hone (ω k), hone (m k), ih]
      with x h1 h2 h3 h4 h5
    rw [h1, Pi.add_apply, h2, Pi.sub_apply, h3, h4, h5]
    simp only [blockFluctuation, Finset.sum_insert hk]
    have e : ∀ A B C : Mat d, matVecMul (A - B + C) ξ =
        matVecMul A ξ - matVecMul B ξ + matVecMul C ξ := fun A B C ↦ by
      change (A - B + C).mulVec ξ = _
      rw [Matrix.add_mulVec, Matrix.sub_mulVec]
      rfl
    rw [e]
    exact (((HilbertVec.ofVecL d).map_add _ _).trans
      (congrArg (· + _) ((HilbertVec.ofVecL d).map_sub _ _))).symm

omit [NeZero d] in
private theorem measurable_shell_eval : Measurable fun p : ShellField d × Vec d ↦ p.1 p.2 := by
  have h : Continuous fun p : ShellField d × Vec d ↦ p.1 p.2 :=
    ContinuousEval.continuous_eval.comp
      ((continuous_subtype_val.fst.comp continuous_fst).prodMk continuous_snd)
  exact h.measurable

private theorem measurable_oneShellMatrix_uncurry {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) :
    Measurable fun p : ShellField d × Vec d ↦ oneShellMatrix hU p.1 p.2 := by
  have hsw : Measurable fun p : ShellField d × Vec d ↦ (p.2, p.1) :=
    measurable_snd.prodMk measurable_fst
  refine measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ ?_
  have h := (measurable_uncurry_oneShellMatrix_apply hU i j).comp hsw
  exact h

omit [NeZero d] in
private theorem norm_eq_averageCLM {U : Set (Vec d)} (hU : MeasurableSet U) (hU0 : volume U ≠ 0)
    (hU1 : volume U ≠ ⊤) {F : HilbertVectorL2 U} {g : Vec d → Vec d}
    (hF : F =ᵐ[volume.restrict U] fun x ↦ HilbertVec.ofVec (g x)) :
    ‖F‖ = Real.sqrt (volume U).toReal * ‖averageCLM U U F‖ := by
  have hv : 0 < (volume U).toReal := ENNReal.toReal_pos hU0 hU1
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, norm_averageCLM_sq hU subset_rfl hF, Real.sq_sqrt hv.le, volumeAverage,
    mul_inv_cancel_left₀ hv.ne', ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (hF.mono fun x hx ↦ ?_)
  change inner ℝ _ _ = _
  rw [hx, HilbertVec.inner_def, HilbertVec.toVec_ofVec]
  rfl

/-- The forcing of the shell `k` is square integrable under the tilted law. -/
theorem memLp_oneShellForcing_shellTilt (cstar : ℝ) (hcstar : 0 < cstar) (M : ABKModel d) {γ : ℝ}
    (hM : IsShellModel M γ cstar) (r : ℕ) (x₀ : Vec d) (I : Finset ℤ) (K : ℝ) {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) (k : ℤ) {ξ : Vec d} (hξ : vecNorm ξ ≤ 1) :
    MemLp (fun ω : ℤ → ShellField d ↦ oneShellForcing hU.2.1 (ω k) ξ) 2
      (shellTilt M cstar r x₀ I K) := by
  obtain ⟨A, hA, hcen⟩ := exists_centred_exp_sq_le d cstar hcstar |K|
  have hU1 : volume U ≠ ⊤ := hU.2.1.measure_lt_top.ne
  have hU0 : volume U ≠ 0 := (hU.1.measure_pos _ hU.2.2).ne'
  have hF := continuous_oneShellForcing_shell hU.2.1 hU.1.measurableSet ξ
  have hτ : 0 < 2 * (3 : ℝ) ^ (M.gamma * k) := by positivity
  have h1 := integral_exp_averageCLM_le M k hU.1.measurableSet subset_rfl hU0 hU1
    (S := fun j x ↦ j x) measurable_shell_eval hξ (fun j ↦ coeFn_oneShellForcing hU.2.1 j ξ) hτ
    fun x _ ↦ TwoLevel.psi2Norm_twoLevel_shellValue_le M k x
  have h2 := (hcen M γ hM r x₀ I K le_rfl k _
    (fun j ↦ averageCLM U U (oneShellForcing hU.2.1 j ξ)) _
    ((averageCLM U U).continuous.comp hF).stronglyMeasurable hτ h1.1 h1.2).1
  exact h2.of_le_mul (c := Real.sqrt (volume U).toReal)
    (hF.stronglyMeasurable.comp_measurable (measurable_pi_apply k)).aestronglyMeasurable
    (.of_forall fun ω ↦ (norm_eq_averageCLM hU.1.measurableSet hU0 hU1
      (coeFn_oneShellForcing hU.2.1 (ω k) ξ)).le)

/-- Under the tilted law the mean of the solution for the shell `k` is the solution for the mean. -/
theorem integral_averageCLM_oneShellGrad (cstar : ℝ) (hcstar : 0 < cstar) (M : ABKModel d) {γ : ℝ}
    (hM : IsShellModel M γ cstar) (r : ℕ) (x₀ : Vec d) (I : Finset ℤ) (K : ℝ) {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) (D : Set (Vec d)) (k : ℤ) {ξ : Vec d}
    (hξ : vecNorm ξ ≤ 1) {f : ShellField d}
    (hf : ∀ x i j, Integrable (fun ω : ℤ → ShellField d ↦ ω k x i j) (shellTilt M cstar r x₀ I K) ∧
      f x i j = ∫ ω, ω k x i j ∂shellTilt M cstar r x₀ I K) :
    ∫ ω, averageCLM U D (oneShellGrad hU (ω k) ξ) ∂shellTilt M cstar r x₀ I K =
      averageCLM U D (oneShellGrad hU f ξ) := by
  have hprob := (shellTilt_spec cstar hcstar M hM r x₀ I K).1
  have h := memLp_oneShellForcing_shellTilt cstar hcstar M hM r x₀ I K hU k hξ
  obtain ⟨T, -, hT⟩ := AnomalousScaling.Prelim.Shell.exists_solutionZeroTrace_id_gradientCLM hU
    (isUniformlyElliptic_one U)
  have h4 : Integrable (fun ω : ℤ → ShellField d ↦ oneShellGrad hU (ω k) ξ)
      (shellTilt M cstar r x₀ I K) :=
    ((T.comp_memLp' h).integrable one_le_two).congr (.of_forall fun ω ↦ hT _)
  rw [(averageCLM U D).integral_comp_comm h4]
  exact congrArg _ (integral_oneShellGrad_eq hU (measurable_pi_apply k) ξ h hf)

/-- The exponential-square bound for the columns of the one-shell matrix under the model law. -/
theorem exists_column_exp_sq_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar → ∀ (k l : ℤ)
      (D : Set (Vec d)), MeasurableSet D → D ⊆ cube (0 : Vec d) l → volume D ≠ 0 →
      ∀ ξ : Vec d, vecNorm ξ ≤ 1 →
        Integrable (fun ω : ℤ → ShellField d ↦ Real.exp (‖averageCLM (cube (0 : Vec d) l) D
          (oneShellGrad (cube_isDomain (0 : Vec d) l) (ω k) ξ)‖ ^ 2 /
            (C * (3 : ℝ) ^ (γ * (k : ℝ))) ^ 2)) M.P.toMeasure ∧
        ∫ ω : ℤ → ShellField d, Real.exp (‖averageCLM (cube (0 : Vec d) l) D
          (oneShellGrad (cube_isDomain (0 : Vec d) l) (ω k) ξ)‖ ^ 2 /
            (C * (3 : ℝ) ^ (γ * (k : ℝ))) ^ 2) ∂M.P.toMeasure ≤ 2 := by
  obtain ⟨C, hC, hψ⟩ := exists_psi2Norm_oneShellMatrix_le d
  refine ⟨C, hC, fun M γ cstar hM k l D hD hDl hD0 ξ hξ ↦ ?_⟩
  have hU := cube_isDomain (0 : Vec d) l
  have hD1 : volume D ≠ ⊤ := ((measure_mono hDl).trans_lt hU.2.1.measure_lt_top).ne
  have hτ : 0 < C * (3 : ℝ) ^ (γ * (k : ℝ)) := by positivity
  have hZae (j : ShellField d) : oneShellGrad hU j ξ =ᵐ[volume.restrict (cube (0 : Vec d) l)]
      fun x ↦ HilbertVec.ofVec (matVecMul (oneShellMatrix hU j x) ξ) := by
    filter_upwards [oneShellMatrix_mulVec_ae hU j ξ] with x hx
    rw [hx, HilbertVec.ofVec_toVec]
  exact integral_exp_averageCLM_le M k hD hDl hD0 hD1 (Z := fun j ↦ oneShellGrad hU j ξ)
    (S := fun j x ↦ oneShellMatrix hU j x) (measurable_oneShellMatrix_uncurry hU) hξ hZae hτ
    fun x hx ↦ hψ M γ cstar hM k l 0 x (hDl hx)

/-- The exponential-square bound for the centred columns of the one-shell matrix of the shell `k`. -/
theorem exists_centred_column_exp_sq_le (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) (K₁ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ : ℝ), IsShellModel M γ cstar →
      ∀ (r : ℕ) (x₀ : Vec d) (I : Finset ℤ) (K : ℝ), |K| ≤ K₁ → ∀ (k l : ℤ) (f : ShellField d),
      let Q := shellTilt M cstar r x₀ I K
      (∀ x i j, Integrable (fun ω : ℤ → ShellField d ↦ ω k x i j) Q ∧
        f x i j = ∫ ω, ω k x i j ∂Q) →
      ∀ D : Set (Vec d), MeasurableSet D → D ⊆ cube (0 : Vec d) l → volume D ≠ 0 →
      ∀ ξ : Vec d, vecNorm ξ ≤ 1 → ∀ σ : ℝ, C * (3 : ℝ) ^ (γ * (k : ℝ)) ≤ σ →
      let W (j : ShellField d) := averageCLM (cube (0 : Vec d) l) D
        (oneShellGrad (cube_isDomain (0 : Vec d) l) j ξ)
      MemLp (fun ω : ℤ → ShellField d ↦ W (ω k)) 2 Q ∧ ∫ ω, W (ω k) ∂Q = W f ∧
      Integrable (fun ω : ℤ → ShellField d ↦ Real.exp (‖W (ω k) - W f‖ ^ 2 / σ ^ 2)) Q ∧
        ∫ ω, Real.exp (‖W (ω k) - W f‖ ^ 2 / σ ^ 2) ∂Q ≤ 2 := by
  obtain ⟨A, hA, hcen⟩ := exists_centred_exp_sq_le d cstar hcstar K₁
  obtain ⟨C, hC, hcol⟩ := exists_column_exp_sq_le d
  refine ⟨A * C, by positivity, ?_⟩
  intro M γ hM r x₀ I K hK k l f Q hf D hD hDl hD0 ξ hξ σ hσ W
  have hWm : StronglyMeasurable W :=
    (averageCLM (cube (0 : Vec d) l) D).continuous.comp_stronglyMeasurable
      (stronglyMeasurable_oneShellGrad _ ξ)
  have hW := hcol M γ cstar hM k l D hD hDl hD0 ξ hξ
  have hmean : ∫ ω, W (ω k) ∂Q = W f :=
    integral_averageCLM_oneShellGrad cstar hcstar M hM r x₀ I K _ D k hξ hf
  have h := hcen M γ hM r x₀ I K hK k _ W _ hWm (by positivity) hW.1 hW.2
  exact ⟨h.1, hmean, h.2 _ σ hmean (by rwa [← mul_assoc])⟩

/-- **The tail of the tilt fluctuation.** Let `m_k` be the mean of the shell `k` under the tilted
law. For `N = l - b` shells, the normalized `L²(D)` norm of each column of the fluctuation has a
Gaussian tail at the scale `√N 3^{γl}`. -/
theorem exists_blockFluctuation_tail (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) (K₁ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ : ℝ), IsShellModel M γ cstar →
      ∀ (r : ℕ) (x₀ : Vec d) (I : Finset ℤ) (K : ℝ), |K| ≤ K₁ → ∀ m : ℤ → ShellField d,
      let Q := shellTilt M cstar r x₀ I K
      (∀ k x i j, Integrable (fun ω : ℤ → ShellField d ↦ ω k x i j) Q ∧
        m k x i j = ∫ ω, ω k x i j ∂Q) →
      ∀ (b l : ℤ) (D : Set (Vec d)), MeasurableSet D → D ⊆ cube (0 : Vec d) l → volume D ≠ 0 →
      ∀ ξ : Vec d, vecNorm ξ ≤ 1 → ∀ t : ℝ, 0 < t →
        t ≤ 4 * (Finset.Ioc b l).card * (C * (3 : ℝ) ^ (γ * (l : ℝ))) →
        Q {ω | t < Real.sqrt (volumeAverage D fun x ↦
            vecNormSq (matVecMul (blockFluctuation l (Finset.Ioc b l) m ω x) ξ))} ≤
          ENNReal.ofReal (2 * Real.exp (-t ^ 2 /
            (8 * (Finset.Ioc b l).card * (C * (3 : ℝ) ^ (γ * (l : ℝ))) ^ 2))) := by
  obtain ⟨C, hC, hcol⟩ := exists_centred_column_exp_sq_le d cstar hcstar K₁
  refine ⟨C, hC, ?_⟩
  intro M γ hM r x₀ I K hK m Q hm b l D hD hDl hD0 ξ hξ t ht ht'
  have hprob : IsProbabilityMeasure Q := (shellTilt_spec cstar hcstar M hM r x₀ I K).1
  have hind := (shellTilt_spec cstar hcstar M hM r x₀ I K).2.1
  have hγ : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  let W (j : ShellField d) := averageCLM (cube (0 : Vec d) l) D
    (oneShellGrad (cube_isDomain (0 : Vec d) l) j ξ)
  have hW (k : ℤ) (hk : k ∈ Finset.Ioc b l) := hcol M γ hM r x₀ I K hK k l (m k) (hm k) D hD hDl
    hD0 ξ hξ (C * (3 : ℝ) ^ (γ * (l : ℝ))) (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left
        (by exact_mod_cast (Finset.mem_Ioc.1 hk).2) hγ.le)) hC.le)
  have hWm : StronglyMeasurable W :=
    (averageCLM (cube (0 : Vec d) l) D).continuous.comp_stronglyMeasurable
      (stronglyMeasurable_oneShellGrad _ ξ)
  let : MeasurableSpace (Lp (HilbertVec d) 2 ((volume.restrict (cube (0 : Vec d) l)).restrict D)) :=
    borel _
  have : BorelSpace (Lp (HilbertVec d) 2 ((volume.restrict (cube (0 : Vec d) l)).restrict D)) := ⟨rfl⟩
  have hYm (k : ℤ) : Measurable fun j : ShellField d ↦ W j - W (m k) :=
    (hWm.sub stronglyMeasurable_const).measurable
  have hlim := measure_norm_sum_gt_le (μ := Q)
    (Z := fun (k : ℤ) (ω : ℤ → ShellField d) ↦ W (ω k) - W (m k))
    (fun k ↦ (hYm k).comp (measurable_pi_apply k)) (hind.comp _ hYm) (Finset.Ioc b l)
    (by positivity : 0 < C * (3 : ℝ) ^ (γ * (l : ℝ)))
    (fun k hk ↦ by
      rw [integral_sub ((hW k hk).1.integrable one_le_two) (integrable_const _), (hW k hk).2.1,
        integral_const, probReal_univ, one_smul, sub_self])
    (fun k hk ↦ (hW k hk).2.2.1) (fun k hk ↦ (hW k hk).2.2.2) ht ht'
  refine le_of_eq_of_le (congrArg Q (Set.ext fun ω ↦ ?_)) hlim
  have he : ∑ k ∈ Finset.Ioc b l, (W (ω k) - W (m k)) = averageCLM (cube (0 : Vec d) l) D
      (∑ k ∈ Finset.Ioc b l, (oneShellGrad (cube_isDomain (0 : Vec d) l) (ω k) ξ -
        oneShellGrad (cube_isDomain (0 : Vec d) l) (m k) ξ)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (map_sub _ _ _).symm
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, he, ← norm_averageCLM_sq hD hDl
    (blockFluctuation_mulVec_ae l _ m ω ξ), Real.sqrt_sq (norm_nonneg _)]

end QuenchedIntermittency.OrderTiltEvent
