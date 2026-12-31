module

public import IntermittentField.Propagation.Step.Taylor
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.Probability.Independence.Integration
import AnomalousScaling.Proof.Recurrence.Sampling
import Mathlib.Algebra.Order.Chebyshev

/-! # Steps 2 and 3 of the one-step estimate 

**Mean-zero increments independent of the past.** `04:117`–`04:130` (Steps 2 and 3): the term of order one of the
Taylor expansion at the lagged cube has mean zero, because `P_i` is independent of `𝐔` and `E[P_i] = Id`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open scoped Matrix.Norms.Elementwise

namespace IntermittentField

section
open MeasureTheory ProbabilityTheory Homogenization
open scoped Matrix.Norms.Elementwise

variable {d N r : ℕ}

/-- A function of `(X, E)` which is linear in `E` has mean zero when `X ⟂ E` and `E` has mean zero. -/
theorem pgstep_mean_zero {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MeasurableSpace α] {X : Ω → α} {E : Ω → Fin N → Mat d} (hX : Measurable X)
    (hE : Measurable E) (hind : IndepFun X E μ) (hEi : ∀ ι a b, Integrable (fun ω ↦ E ω ι a b) μ)
    (hE0 : ∀ ι a b, ∫ ω, E ω ι a b ∂μ = 0)
    {G : α × (Fin N → Mat d) → ℝ} (hG : StronglyMeasurable G)
    (hadd : ∀ x s t, G (x, s + t) = G (x, s) + G (x, t))
    (hsmul : ∀ x (c : ℝ) t, G (x, c • t) = c * G (x, t))
    (hGi : Integrable (fun ω ↦ G (X ω, E ω)) μ) :
    ∫ ω, G (X ω, E ω) ∂μ = 0 := by
  classical
  rw [AnomalousScaling.Proof.recurrence_integral_indepFun hX.aemeasurable hE.aemeasurable hind hG hGi]
  refine integral_eq_zero_of_ae (ae_of_all _ fun ω ↦ ?_)
  let L : (Fin N → Mat d) →ₗ[ℝ] ℝ :=
    { toFun := fun t ↦ G (X ω, t)
      map_add' := hadd _
      map_smul' := fun c t ↦ by simpa using hsmul (X ω) c t }
  have hdec : ∀ t : Fin N → Mat d, t = ∑ ι, ∑ a, ∑ b,
      t ι a b • (Pi.single ι (Matrix.single a b (1 : ℝ)) : Fin N → Mat d) := fun t ↦ by
    ext ι' a' b'
    rw [Finset.sum_apply, Finset.sum_eq_single ι' (fun ι _ hι ↦ ?_) (by simp)]
    · simp [Finset.sum_apply, Matrix.sum_apply, Matrix.single_apply, ite_and]
    · simp [Finset.sum_apply, Pi.single_eq_of_ne (Ne.symm hι)]
  have hL : ∀ t, G (X ω, t) = ∑ ι, ∑ a, ∑ b, t ι a b * G (X ω, Pi.single ι (Matrix.single a b 1)) :=
    fun t ↦ by
    have := congrArg L (hdec t)
    simpa [map_sum, map_smul, L] using this
  show ∫ ω', G (X ω, E ω') ∂μ = 0
  rw [show (fun ω' ↦ G (X ω, E ω')) = fun ω' ↦ ∑ ι, ∑ a, ∑ b,
    E ω' ι a b * G (X ω, Pi.single ι (Matrix.single a b 1)) from funext fun ω' ↦ hL _]
  rw [integral_finsetSum _ fun ι _ ↦ integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _
    fun b _ ↦ (hEi ι a b).mul_const _]
  refine Finset.sum_eq_zero fun ι _ ↦ ?_
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ (hEi ι a b).mul_const _]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [integral_finsetSum _ fun b _ ↦ (hEi ι a b).mul_const _]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  rw [integral_mul_const, hE0, zero_mul]


/-- The size `∑_ι |t_ι − Id|` of a multiplicative increment. -/
@[expose] noncomputable def pgstepEps (t : Fin N → Mat d) : ℝ := ∑ ι, MatrixChaos.frobNorm (t ι - 1)

theorem pgstepEps_nonneg (t : Fin N → Mat d) : 0 ≤ pgstepEps t :=
  Finset.sum_nonneg fun _ _ ↦ MatrixChaos.frobNorm_nonneg _

theorem pgstepEps_le (t : Fin N → Mat d) (ι : Fin N) :
    MatrixChaos.frobNorm (t ι - 1) ≤ pgstepEps t :=
  Finset.single_le_sum (f := fun ι ↦ MatrixChaos.frobNorm (t ι - 1))
    (fun _ _ ↦ MatrixChaos.frobNorm_nonneg _) (Finset.mem_univ ι)

theorem measurable_pgstepEps : Measurable (pgstepEps : (Fin N → Mat d) → ℝ) := by
  have h := (MatrixChaos.continuous_frobNorm_rpow (d := d) (q := 1) zero_le_one).measurable
  simp only [Real.rpow_one] at h
  have hφ : ∀ ι : Fin N, Measurable fun t : Fin N → Mat d ↦ t ι - 1 := fun ι ↦
    (measurable_pi_apply ι).sub_const _
  exact Finset.measurable_sum _ fun ι _ ↦ h.comp (hφ ι)

/-- The second moment of `pgstepEps (P)`. -/
theorem pgstepEps_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Ω → Fin N → Mat d} (hP : Measurable P)
    (hmom : ∀ ι, Integrable (fun ω ↦ MatrixChaos.frobNorm (P ω ι - 1) ^ 2) μ) {c2 : ℝ}
    (hc2 : ∀ ι, ∫ ω, MatrixChaos.frobNorm (P ω ι - 1) ^ 2 ∂μ ≤ c2) :
    Integrable (fun ω ↦ pgstepEps (P ω) ^ 2) μ ∧ ∫ ω, pgstepEps (P ω) ^ 2 ∂μ ≤ N ^ 2 * c2 := by
  have hε2 (ω : Ω) : pgstepEps (P ω) ^ 2 ≤ N * ∑ ι, MatrixChaos.frobNorm (P ω ι - 1) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun ι ↦ MatrixChaos.frobNorm (P ω ι - 1))
    simpa [Finset.card_univ, Fintype.card_fin, pgstepEps] using this
  have hint2 : Integrable (fun ω ↦ pgstepEps (P ω) ^ 2) μ := by
    refine Integrable.mono' ((integrable_finsetSum Finset.univ fun ι _ ↦ hmom ι).const_mul (N : ℝ))
      ((measurable_pgstepEps.comp hP).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (pgstepEps_nonneg _) _)]
    exact hε2 ω
  refine ⟨hint2, ?_⟩
  calc ∫ ω, pgstepEps (P ω) ^ 2 ∂μ ≤ ∫ ω, (N : ℝ) * ∑ ι, MatrixChaos.frobNorm (P ω ι - 1) ^ 2 ∂μ :=
        integral_mono hint2 ((integrable_finsetSum Finset.univ fun ι _ ↦ hmom ι).const_mul _) hε2
    _ = (N : ℝ) * ∑ ι, ∫ ω, MatrixChaos.frobNorm (P ω ι - 1) ^ 2 ∂μ := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun ι _ ↦ hmom ι]
    _ ≤ (N : ℝ) * ∑ _ι : Fin N, c2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ι _ ↦ hc2 ι) (by positivity)
    _ = N ^ 2 * c2 := by simp; ring

/-- Steps 2 and 3 (`04:117`–`04:130`): Taylor's formula at the lagged cube.  For `U ⟂ P` with
`E[P_ι] = Id` and `E|P_ι − Id|² ≤ c₂`, and a family `g_u` of `C²` functions with
`|V|^l |D^l g_u(V)| ≤ B(u)`, the mean of `g_U(U·P) − g_U(U)` is at most `12 N² c₂ E[B(U)]`. -/
theorem pgstep_lagged {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Ω → Fin N → Fin r → Mat d} {P : Ω → Fin N → Mat d} (hU : Measurable U)
    (hP : Measurable P) (hind : IndepFun U P μ)
    (hP1 : ∀ ι a b, Integrable (fun ω ↦ P ω ι a b) μ ∧
      ∫ ω, P ω ι a b ∂μ = (1 : Mat d) a b)
    (hmom : ∀ ι, Integrable (fun ω ↦ MatrixChaos.frobNorm (P ω ι - 1) ^ 2) μ) {c2 : ℝ}
    (hc2 : ∀ ι, ∫ ω, MatrixChaos.frobNorm (P ω ι - 1) ^ 2 ∂μ ≤ c2)
    {g : (Fin N → Fin r → Mat d) → (Fin N → Fin r → Mat d) → ℝ}
    (hg : ∀ u, ContDiff ℝ 2 (g u))
    (hgc : Continuous fun p : (Fin N → Fin r → Mat d) × (Fin N → Fin r → Mat d) ↦ g p.1 p.2)
    (hGlin : Continuous fun p : (Fin N → Fin r → Mat d) × (Fin N → Mat d) ↦
      fderiv ℝ (g p.1) p.1 (fun k j ↦ p.1 k j * p.2 k))
    {B : (Fin N → Fin r → Mat d) → ℝ}
    (hB : ∀ u, ∀ l ≤ 2, ∀ (V : Fin N → Fin r → Mat d) (H : Fin l → Fin N → Fin r → Mat d),
      pgsemiFrob V ^ l * |iteratedFDeriv ℝ l (g u) V H| ≤ B u * ∏ i, pgsemiFrob (H i))
    (hBm : Measurable B) (hBi : Integrable (fun ω ↦ B (U ω)) μ) :
    |∫ ω, g (U ω) (fun i j ↦ U ω i j * P ω i) ∂μ - ∫ ω, g (U ω) (U ω) ∂μ| ≤
      12 * N ^ 2 * c2 * ∫ ω, B (U ω) ∂μ := by
  classical
  have : BorelSpace (Fin N → Fin r → Mat d) := inferInstance
  have : BorelSpace (Fin N → Mat d) := inferInstance
  have hB0 : ∀ u, 0 ≤ B u := fun u ↦ by
    have := hB u 0 (Nat.zero_le _) 0 (fun i ↦ Fin.elim0 i)
    simp only [pow_zero, one_mul, Finset.univ_eq_empty (α := Fin 0), Finset.prod_empty,
      mul_one] at this
    exact (abs_nonneg _).trans this
  have hgb : ∀ u V, |g u V| ≤ B u := fun u V ↦ by
    have := hB u 0 (Nat.zero_le _) V (fun i ↦ Fin.elim0 i)
    simpa only [pow_zero, one_mul, Finset.univ_eq_empty (α := Fin 0), Finset.prod_empty,
      mul_one, iteratedFDeriv_zero_apply] using this
  let E : Ω → Fin N → Mat d := fun ω ι ↦ P ω ι - 1
  have hEm : Measurable E := Measurable.of_eval fun ι ↦
    ((measurable_pi_apply ι).comp hP).sub_const _
  let ε : Ω → ℝ := fun ω ↦ pgstepEps (P ω)
  have hε0 (ω : Ω) : 0 ≤ ε ω := pgstepEps_nonneg _
  have hεle (ι : Fin N) (ω : Ω) : MatrixChaos.frobNorm (E ω ι) ≤ ε ω := pgstepEps_le _ ι
  obtain ⟨hint2, hE2⟩ := pgstepEps_moment hP hmom hc2
  let xt : (Fin N → Fin r → Mat d) → (Fin N → Mat d) → (Fin N → Fin r → Mat d) :=
    fun x t k j ↦ x k j * t k
  have hxt : Continuous (fun p : (Fin N → Fin r → Mat d) × (Fin N → Mat d) ↦ xt p.1 p.2) := by
    refine continuous_pi fun k ↦ continuous_pi fun j ↦ ?_
    exact ((continuous_apply j).comp ((continuous_apply k).comp continuous_fst)).matrix_mul
      ((continuous_apply k).comp continuous_snd)
  let Glin : (Fin N → Fin r → Mat d) × (Fin N → Mat d) → ℝ :=
    fun p ↦ fderiv ℝ (g p.1) p.1 (xt p.1 p.2)
  have hGlinc : Continuous Glin := hGlin
  have hΨ : Continuous (fun p : (Fin N → Fin r → Mat d) × (Fin N → Mat d) ↦
      g p.1 (fun i j ↦ p.1 i j * (1 + p.2 i))) := by
    refine hgc.comp (continuous_fst.prodMk ?_)
    refine continuous_pi fun k ↦ continuous_pi fun j ↦ ?_
    exact ((continuous_apply j).comp ((continuous_apply k).comp continuous_fst)).matrix_mul
      (continuous_const.add ((continuous_apply k).comp continuous_snd))
  have hUPeq : (fun ω i j ↦ U ω i j * P ω i) =
      fun ω i j ↦ U ω i j * (1 + E ω i) := by
    funext ω i j
    simp [E]
  have hUP : Measurable (fun ω ↦ fun i j ↦ U ω i j * P ω i) := by
    rw [hUPeq]
    exact (continuous_pi fun k ↦ continuous_pi fun j ↦
      ((continuous_apply j).comp ((continuous_apply k).comp continuous_fst)).matrix_mul
      (continuous_const.add ((continuous_apply k).comp continuous_snd)) :
      Continuous fun p : (Fin N → Fin r → Mat d) × (Fin N → Mat d) ↦
        fun i j ↦ p.1 i j * (1 + p.2 i)).measurable.comp (hU.prodMk hEm)
  have hi1 : Integrable (fun ω ↦ g (U ω) (fun i j ↦ U ω i j * P ω i)) μ :=
    Integrable.mono' hBi (hgc.measurable.comp (hU.prodMk hUP)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hgb _ _)
  have hi0 : Integrable (fun ω ↦ g (U ω) (U ω)) μ :=
    Integrable.mono' hBi (hgc.measurable.comp (hU.prodMk hU)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hgb _ _)
  let R : Ω → ℝ := fun ω ↦ g (U ω) (fun i j ↦ U ω i j * P ω i) - g (U ω) (U ω) - Glin (U ω, E ω)
  have hR : ∀ ω, |R ω| ≤ 12 * (B (U ω) * ε ω ^ 2) := fun ω ↦ by
    have h := pgstep_taylor (q := 2) (by norm_num) (hg (U ω)) (hB (U ω)) (U ω) (E ω) (hε0 ω)
      (hεle · ω)
    simp [Finset.sum_range_succ, Nat.factorial, iteratedFDeriv_one_apply] at h
    have e1 : (fun i j ↦ U ω i j * (1 + E ω i)) = fun i j ↦ U ω i j * P ω i := by
      funext i j
      simp [E]
    rw [e1] at h
    have : R ω = g (U ω) (fun i j ↦ U ω i j * P ω i) - (g (U ω) (U ω) +
        fderiv ℝ (g (U ω)) (U ω) (fun i j ↦ U ω i j * E ω i)) := by
      simp only [R, Glin, xt]; ring
    rw [this]
    refine h.trans (le_of_eq ?_)
    ring
  have hRm : Measurable R :=
    ((hgc.measurable.comp (hU.prodMk hUP)).sub (hgc.measurable.comp (hU.prodMk hU))).sub
      (hGlinc.measurable.comp (hU.prodMk hEm))
  have hindB : IndepFun (fun ω ↦ B (U ω)) (fun ω ↦ ε ω ^ 2) μ :=
    hind.comp hBm (measurable_pgstepEps.pow_const 2)
  have hBε : Integrable (fun ω ↦ B (U ω) * ε ω ^ 2) μ := hindB.integrable_mul hBi hint2
  have hRi : Integrable R μ :=
    (hBε.const_mul 12).mono' hRm.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hR ω)
  have hG1i : Integrable (fun ω ↦ Glin (U ω, E ω)) μ := by
    refine ((hi1.sub hi0).sub hRi).congr (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.sub_apply, R]
    ring
  have hφ' : Measurable fun t : Fin N → Mat d ↦ fun ι ↦ t ι - 1 :=
    Measurable.of_eval fun ι ↦ (measurable_pi_apply ι).sub_const _
  have hind' : IndepFun U E μ := hind.comp measurable_id hφ'
  have hmean : ∫ ω, Glin (U ω, E ω) ∂μ = 0 := by
    refine pgstep_mean_zero hU hEm hind' (fun ι a b ↦ ?_) (fun ι a b ↦ ?_) hGlinc.stronglyMeasurable
      (fun x s t ↦ ?_) (fun x c t ↦ ?_) hG1i
    · exact (hP1 ι a b).1.sub (integrable_const _)
    · have h1 : ∫ ω, E ω ι a b ∂μ = ∫ ω, P ω ι a b ∂μ - (1 : Mat d) a b := by
        change ∫ ω, (P ω ι a b - (1 : Mat d) a b) ∂μ = _
        rw [integral_sub (hP1 ι a b).1 (integrable_const _)]
        simp
      rw [h1, (hP1 ι a b).2, sub_self]
    · have : xt x (s + t) = xt x s + xt x t := by
        funext k j
        simp [xt, mul_add]
      simp only [Glin, this, map_add]
    · have : xt x (c • t) = c • xt x t := by
        funext k j
        simp [xt]
      simp only [Glin, this, map_smul, smul_eq_mul]
  have hsplit : ∫ ω, g (U ω) (fun i j ↦ U ω i j * P ω i) ∂μ - ∫ ω, g (U ω) (U ω) ∂μ =
      ∫ ω, R ω ∂μ := by
    rw [← integral_sub hi1 hi0]
    have : ∫ ω, (g (U ω) (fun i j ↦ U ω i j * P ω i) - g (U ω) (U ω)) ∂μ =
        ∫ ω, (Glin (U ω, E ω) + R ω) ∂μ :=
      integral_congr_ae (ae_of_all _ fun ω ↦ by simp only [R]; ring)
    rw [this, integral_add hG1i hRi, hmean, zero_add]
  rw [hsplit]
  have h1 := norm_integral_le_of_norm_le (hBε.const_mul 12) (ae_of_all _ fun ω ↦ by
    rw [Real.norm_eq_abs]; exact hR ω)
  rw [Real.norm_eq_abs, integral_const_mul] at h1
  have h2 : ∫ ω, B (U ω) * ε ω ^ 2 ∂μ = (∫ ω, B (U ω) ∂μ) * ∫ ω, ε ω ^ 2 ∂μ :=
    hindB.integral_mul_eq_mul_integral hBi.aestronglyMeasurable hint2.aestronglyMeasurable
  have hBint : 0 ≤ ∫ ω, B (U ω) ∂μ := integral_nonneg fun ω ↦ hB0 _
  rw [h2] at h1
  refine h1.trans ?_
  have := mul_le_mul_of_nonneg_left hE2 hBint
  nlinarith [this]

end

variable {d N r : ℕ}

/-- The Frobenius length of a tuple is continuous. -/
theorem pgstep_frob_continuous : Continuous (pgsemiFrob : (Fin N → Fin r → Mat d) → ℝ) := by
  unfold pgsemiFrob
  refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ ↦
    continuous_finsetSum _ fun j _ ↦ ?_)
  have h := MatrixChaos.continuous_frobNorm_rpow (d := d) (q := 2) (by norm_num)
  simp only [Real.rpow_two] at h
  exact h.comp ((continuous_apply j).comp (continuous_apply i))

/-- The derivative of `V ↦ Df(V)[H₀]` in the direction `K` is `D²f(V)[K, H₀]`. -/
theorem pgstep_fderiv_dir {f : (Fin N → Fin r → Mat d) → ℝ} (hf : ContDiff ℝ 4 f)
    (V H₀ K : Fin N → Fin r → Mat d) :
    fderiv ℝ (fun V ↦ fderiv ℝ f V H₀) V K = fderiv ℝ (fderiv ℝ f) V K H₀ := by
  have hc := hf.fderiv_right (m := 3) (by norm_num)
  have h := fderiv_clm_apply (𝕜 := ℝ) (c := fderiv ℝ f) (u := fun _ ↦ H₀) (x := V)
    (hc.differentiable (by norm_num) V) (differentiableAt_const H₀)
  have h2 := congrArg (fun L ↦ L K) h
  simp at h2
  convert h2 using 1 <;> rfl


/-- Steps 2 and 3b: `E[Df(U·P)[H_U]] = E[Df(U)[H_U]]` up to `12 N² c₂ ‖f‖* E|H_U|`, for a direction
`H_U = dir(U)` which depends continuously on the lagged cube. -/
theorem pgstep_lagged_dir {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Ω → Fin N → Fin r → Mat d} {P : Ω → Fin N → Mat d} (hU : Measurable U)
    (hP : Measurable P) (hind : IndepFun U P μ)
    (hP1 : ∀ ι a b, Integrable (fun ω ↦ P ω ι a b) μ ∧
      ∫ ω, P ω ι a b ∂μ = (1 : Mat d) a b)
    (hmom : ∀ ι, Integrable (fun ω ↦ MatrixChaos.frobNorm (P ω ι - 1) ^ 2) μ) {c2 : ℝ}
    (hc2 : ∀ ι, ∫ ω, MatrixChaos.frobNorm (P ω ι - 1) ^ 2 ∂μ ≤ c2)
    {f : (Fin N → Fin r → Mat d) → ℝ} (hf : ContDiff ℝ 4 f) (hfn : pgsemiNorm f ≠ ⊤)
    {dir : (Fin N → Fin r → Mat d) → Fin N → Fin r → Mat d} (hdir : Continuous dir)
    (hBi : Integrable (fun ω ↦ pgsemiFrob (dir (U ω))) μ) :
    |∫ ω, fderiv ℝ f (fun i j ↦ U ω i j * P ω i) (dir (U ω)) ∂μ -
        ∫ ω, fderiv ℝ f (U ω) (dir (U ω)) ∂μ| ≤
      12 * N ^ 2 * c2 * ((pgsemiNorm f).toReal * ∫ ω, pgsemiFrob (dir (U ω)) ∂μ) := by
  have : BorelSpace (Fin N → Fin r → Mat d) := inferInstance
  have hc := hf.fderiv_right (m := 3) (by norm_num)
  have h2 : Continuous (fderiv ℝ (fderiv ℝ f)) := hc.continuous_fderiv (by norm_num)
  have hxt : Continuous (fun p : (Fin N → Fin r → Mat d) × (Fin N → Mat d) ↦
      fun k j ↦ p.1 k j * p.2 k) := by
    refine continuous_pi fun k ↦ continuous_pi fun j ↦ ?_
    exact ((continuous_apply j).comp ((continuous_apply k).comp continuous_fst)).matrix_mul
      ((continuous_apply k).comp continuous_snd)
  have := pgstep_lagged (c2 := c2) (g := fun u V ↦ fderiv ℝ f V (dir u))
    (B := fun u ↦ (pgsemiNorm f).toReal * pgsemiFrob (dir u)) hU hP hind hP1 hmom hc2
    (fun u ↦ ((hc.clm_apply contDiff_const).of_le (by norm_num)))
    (((hf.continuous_fderiv (by norm_num)).comp continuous_snd).clm_apply
      (hdir.comp continuous_fst))
    (by
      simp only [pgstep_fderiv_dir hf]
      exact ((h2.comp continuous_fst).clm_apply hxt).clm_apply (hdir.comp continuous_fst))
    (fun u l hl V H ↦ pgstep_dirderiv_le hf hfn (dir u) hl V H)
    (continuous_const.mul (pgstep_frob_continuous.comp hdir)).measurable (hBi.const_mul _)
  rw [integral_const_mul] at this
  exact this

end IntermittentField
