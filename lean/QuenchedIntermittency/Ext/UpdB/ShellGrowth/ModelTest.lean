module

public import QuenchedIntermittency.Ext.UpdB.ShellGrowth.FieldFunctional
public import QuenchedIntermittency.Ext.UpdB.ShellGrowth.ModelEnergy
public import QuenchedIntermittency.Ext.UpdB.ShellGrowth.ModelLower
import QuenchedIntermittency.Ext.UpdB.ShellGrowth.FieldLower

/-! # The lower bound for the energy of (J4) by the functional `shellTest`

For a law of the zero shell with bounded entries, the second moment of `∫ ∇ζ · (𝐣 e₀)` is at most
`(∑_i ‖∂_iζ‖_{L¹}²) ‖P(𝐣(0) e₀)‖²`, where `P` is the stationary potential projection. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField
open Algsuperdiff.Probability.Stationary
open scoped RealInnerProductSpace ContDiff

namespace QuenchedIntermittency.ShellGrowth

variable {d : ℕ} {P : ProbabilityMeasure (ℤ → ShellField d)}

/-- Square integrability under the law of the regular field, tested on the shells. -/
private theorem memLp_reg {E : Type*} [NormedAddCommGroup E] {f : RegCoeffField d → E}
    (hf : AEStronglyMeasurable f (zeroShellRegLaw P).toMeasure)
    (h : MemLp (fun j ↦ f (forgetShell j)) 2 (zeroShellLaw P).toMeasure) :
    MemLp f 2 (zeroShellRegLaw P).toMeasure := by
  rw [zeroShellRegLaw_toMeasure_eq_map_forgetShell] at hf ⊢
  exact (memLp_map_measure_iff hf measurable_forgetShell.aemeasurable).2 h

private theorem inner_toLp_reg {f g : RegCoeffField d → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    (hf : MemLp f 2 (zeroShellRegLaw P).toMeasure) (hg : MemLp g 2 (zeroShellRegLaw P).toMeasure) :
    ⟪hf.toLp f, hg.toLp g⟫ =
      ∫ j, f (forgetShell j) * g (forgetShell j) ∂(zeroShellLaw P).toMeasure := by
  rw [L2.inner_def]
  have h : ∫ a, ⟪hf.toLp f a, hg.toLp g a⟫ ∂(zeroShellRegLaw P).toMeasure =
      ∫ a, f a * g a ∂(zeroShellRegLaw P).toMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with a h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [h, zeroShellRegLaw_toMeasure_eq_map_forgetShell]
  exact integral_map measurable_forgetShell.aemeasurable (hfm.mul hgm).aestronglyMeasurable

/-- If the entries of the zero shell are bounded, the forcing is square integrable. -/
theorem memLp_originForcing_of_bounded {K : ℝ}
    (hK : ∀ᵐ j ∂(zeroShellLaw P).toMeasure, ∀ x a b, |j x a b| ≤ K) (e : Vec d) :
    MemLp (originForcing e) 2 (zeroShellRegLaw P).toMeasure := by
  refine memLp_reg (measurable_originForcing e).aestronglyMeasurable
    (.of_bound ((measurable_originForcing e).comp measurable_forgetShell).aestronglyMeasurable
      (d * ∑ k, K * |e k|) ?_)
  filter_upwards [hK] with j hj
  refine (HilbertVec.norm_ofVec_le_mul_norm _).trans
    (mul_le_mul_of_nonneg_left ?_ d.cast_nonneg)
  have h (i : Fin d) : |matVecMul (j 0) e i| ≤ ∑ k, K * |e k| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hj 0 i k) (abs_nonneg _)
  have h0 : 0 ≤ ∑ k, K * |e k| := by
    rcases isEmpty_or_nonempty (Fin d) with hd | ⟨⟨i⟩⟩
    · simp
    · exact (abs_nonneg _).trans (h i)
  exact (pi_norm_le_iff_of_nonneg h0).2 h

variable [NeZero d]

/-- **The lower bound for the energy.** -/
theorem integral_shellTest_sq_le (hP : RegStationary P) {K : ℝ}
    (hK : ∀ᵐ j ∂(zeroShellLaw P).toMeasure, ∀ x a b, |j x a b| ≤ K)
    {ζ : Vec d → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ)
    (hint : Integrable (fun j ↦ shellTest ζ j ^ 2) (zeroShellLaw P).toMeasure)
    (hmem : MemLp (originForcing (Pi.single 0 1)) 2 (zeroShellRegLaw P).toMeasure) :
    ∫ j, shellTest ζ j ^ 2 ∂(zeroShellLaw P).toMeasure ≤
      derivMass ζ * ‖zeroShellPotentialCorrector P hP (Pi.single 0 1) hmem‖ ^ 2 := by
  let := zeroShellRegLaw_vaddInvariant P hP
  set ρ := (zeroShellLaw P).toMeasure
  set ν := (zeroShellRegLaw P).toMeasure
  have hcd (i : Fin d) := (contDiff_coordDeriv hζ i).continuous
  have hcc (i : Fin d) := hasCompactSupport_coordDeriv hc i
  -- the entries of the first column
  have hum (x : Vec d) (i : Fin d) : MemLp (fun a : RegCoeffField d ↦ a x i 0) 2 ν := by
    refine memLp_reg (measurable_apply_entry x i 0).aestronglyMeasurable
      (.of_bound (measurable_eval_entry x i 0).aestronglyMeasurable K ?_)
    filter_upwards [hK] with j hj using hj x i 0
  let u (x : Vec d) (i : Fin d) : ScalarL2 ν := (hum x i).toLp _
  have hshift (x y : Vec d) (i : Fin d) : koopman (μ := ν) x (u y i) = u (y + x) i :=
    Lp.toLp_compMeasurePreserving (hum y i) (measurePreserving_const_vadd (μ := ν) x)
  have hu (i : Fin d) : Continuous fun x ↦ u x i := by
    refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
    let N (x : Vec d) : ℝ := ∫ j : ShellField d, (j x i 0 - j x₀ i 0) * (j x i 0 - j x₀ i 0) ∂ρ
    have hN : Continuous N := by
      refine continuous_of_dominated (bound := fun _ ↦ (K + K) * (K + K)) (fun x ↦ ?_) (fun x ↦ ?_)
        (integrable_const _) (ae_of_all _ fun j ↦ ?_)
      · have h := (measurable_eval_entry (d := d) x i 0).sub (measurable_eval_entry x₀ i 0)
        exact (h.mul h).aestronglyMeasurable
      · filter_upwards [hK] with j hj
        have h : |j x i 0 - j x₀ i 0| ≤ K + K :=
          (abs_sub _ _).trans (add_le_add (hj x i 0) (hj x₀ i 0))
        rw [norm_mul]
        exact mul_le_mul h h (abs_nonneg _) ((abs_nonneg _).trans h)
      · have h : Continuous fun x : Vec d ↦ j x i 0 - j x₀ i 0 :=
          (j.1.1.continuous.matrix_elem i 0).sub continuous_const
        exact h.mul h
    have hnorm (x : Vec d) : ‖u x i - u x₀ i‖ = √(N x) := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq]
      refine congrArg Real.sqrt ?_
      have hm := (measurable_apply_entry (d := d) x i 0).sub (measurable_apply_entry x₀ i 0)
      exact inner_toLp_reg hm hm ((hum x i).sub (hum x₀ i)) ((hum x i).sub (hum x₀ i))
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    simp only [hnorm]
    have h0 : √(N x₀) = 0 := by simp [N]
    rw [← h0]
    exact hN.sqrt.tendsto x₀
  -- the functional on the regular fields
  let S (a : RegCoeffField d) : ℝ := ∑ i, entryTestR i 0 (coordDeriv i ζ) a
  have hSm : Measurable S := Finset.measurable_fun_sum _ fun i _ ↦ by
    obtain ⟨C, hC⟩ := (hcd i).bounded_above_of_compact_support (hcc i)
    exact measurable_entryTestR i 0 ⟨(hcd i).measurable, ⟨C, hC⟩, hcc i⟩
  have hentry (j : ShellField d) (i : Fin d) : Integrable fun y ↦ coordDeriv i ζ y * j y i 0 :=
    ((hcd i).mul (j.1.1.continuous.matrix_elem i 0)).integrable_of_hasCompactSupport
      (hcc i).mul_right
  have hS (j : ShellField d) : S (forgetShell j) = shellTest ζ j := by
    rw [shellTest, integral_finsetSum _ fun i _ ↦ hentry j i]
    exact Finset.sum_congr rfl fun i _ ↦
      integral_congr_ae (ae_of_all _ fun y ↦ mul_comm _ _)
  have hT2 : MemLp (shellTest ζ) 2 ρ :=
    (memLp_two_iff_integrable_sq (measurable_shellTest hζ).aestronglyMeasurable).2 hint
  have hS2 : MemLp S 2 ν := memLp_reg hSm.aestronglyMeasurable (by simpa only [hS] using hT2)
  have hTT : ⟪hS2.toLp S, hS2.toLp S⟫ = ∫ j, shellTest ζ j ^ 2 ∂ρ := by
    rw [inner_toLp_reg hSm hSm]
    simp only [hS, ← sq]
    rfl
  -- the class of the functional is the mollified divergence, tested against itself
  have hfub (i : Fin d) : Integrable
      (Function.uncurry fun (y : Vec d) (j : ShellField d) ↦
        coordDeriv i ζ y * j y i 0 * shellTest ζ j) (volume.prod ρ) := by
    have hm : StronglyMeasurable (Function.uncurry fun (y : Vec d) (j : ShellField d) ↦
        coordDeriv i ζ y * j y i 0) :=
      stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
        (fun j ↦ (hcd i).mul (j.1.1.continuous.matrix_elem i 0))
        fun y ↦ ((measurable_eval_entry y i 0).const_mul _).stronglyMeasurable
    refine Integrable.mono'
      ((((hcd i).integrable_of_hasCompactSupport (hcc i)).abs.mul_const K).mul_prod
        (hT2.integrable one_le_two).abs)
      (hm.aestronglyMeasurable.mul
        ((measurable_shellTest hζ).comp measurable_snd).aestronglyMeasurable) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hK] with p hp
    change |coordDeriv i ζ p.1 * p.2 p.1 i 0 * shellTest ζ p.2| ≤
      |coordDeriv i ζ p.1| * K * |shellTest ζ p.2|
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hp p.1 i 0) (abs_nonneg _)) (abs_nonneg _)
  have hTs : ⟪hS2.toLp S, ∑ i, ∫ y, coordDeriv i ζ y • u y i⟫ = ∫ j, shellTest ζ j ^ 2 ∂ρ := by
    have h1 (i : Fin d) : ⟪hS2.toLp S, ∫ y, coordDeriv i ζ y • u y i⟫ =
        ∫ j, (∫ y, coordDeriv i ζ y * j y i 0) * shellTest ζ j ∂ρ := by
      have hi : Integrable fun y ↦ coordDeriv i ζ y • u y i :=
        ((hcd i).smul (hu i)).integrable_of_hasCompactSupport (hcc i).smul_right
      rw [← integral_inner hi]
      simp only [← integral_mul_const]
      rw [← integral_integral_swap (hfub i)]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [real_inner_smul_right, inner_toLp_reg hSm (measurable_apply_entry y i 0),
        ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun j ↦ ?_)
      dsimp only
      rw [hS, forgetShell_apply]
      ring
    rw [inner_sum]
    simp only [h1]
    rw [← integral_finsetSum _ fun i _ ↦ ?_]
    · refine integral_congr_ae (ae_of_all _ fun j ↦ ?_)
      dsimp only
      rw [← Finset.sum_mul, ← integral_finsetSum _ fun i _ ↦ hentry j i, sq]
      rfl
    · have h := (hfub i).integral_prod_right
      simpa only [Function.uncurry_apply_pair, integral_mul_const] using h
  -- the lower bound for the projection
  have hF (i : Fin d) : vectorL2Coord (μ := ν) i (zeroShellForcingL2 P (Pi.single 0 1) hmem) =
      u 0 i := by
    refine Lp.ext ?_
    filter_upwards [coeFn_vectorL2Coord (zeroShellForcingL2 P (Pi.single 0 1) hmem),
      coeFn_zeroShellForcingL2 P (Pi.single 0 1) hmem, (hum 0 i).coeFn_toLp] with a h1 h2 h3
    rw [h1, h2, h3]
    change ∑ k, a 0 i k * (Pi.single 0 1 : Vec d) k = _
    simp [Pi.single_apply]
  have hlow := norm_sq_mollifiedDivergence_le hu hshift hF hζ hc
  have hcorr : ‖zeroShellPotentialCorrector P hP (Pi.single 0 1) hmem‖ =
      ‖stationaryPotentialProjection (μ := ν) (zeroShellForcingL2 P (Pi.single 0 1) hmem)‖ :=
    norm_neg _
  rw [hcorr]
  refine le_trans ?_ hlow
  set s := ∑ i, ∫ y, coordDeriv i ζ y • u y i
  have h1 := real_inner_le_norm (hS2.toLp S) s
  rw [hTs, ← hTT, real_inner_self_eq_norm_sq, sq] at h1
  rw [← hTT, real_inner_self_eq_norm_sq]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  by_contra hlt
  exact absurd h1 (not_le.2 (mul_lt_mul_of_pos_left (not_le.1 hlt)
    ((norm_nonneg s).trans_lt (not_le.1 hlt))))

end QuenchedIntermittency.ShellGrowth
