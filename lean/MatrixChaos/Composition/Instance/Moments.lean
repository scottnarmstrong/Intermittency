module

public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Composition.Driver.Measurable
import MatrixChaos.Composition.Instance.Covariance
import MatrixChaos.Separable.Smooth.Version.DerivativeNorm
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! Diffusive moment bounds for spatial jets of the composition noise (of every order). The coordinate
variances are bounded by the length of the time interval times a constant on the time
horizon. Scaling the standard Gaussian law then gives all integer moments. -/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
variable {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

private theorem compGaussian_integral_abs_pow {X : Ω → ℝ} (hg : HasGaussianLaw X P)
    (hm : ∫ ω, X ω ∂P = 0) (q : ℕ) {B : ℝ} (hB : ∫ ω, X ω ^ 2 ∂P ≤ B) :
    Integrable (fun ω => |X ω| ^ q) P ∧
      (∫ ω, |X ω| ^ q ∂P) ≤ (∫ z, |z| ^ q ∂gaussianReal 0 1) * B ^ ((q : ℝ) / 2) := by
  let := hg.isProbabilityMeasure
  have hvar : Var[X; P] ≤ B := by
    simpa only [variance_eq_integral hg.aemeasurable, hm, sub_zero] using hB
  let c := Real.sqrt (Var[X; P])
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hc₂ : (NNReal.mk (c ^ 2) (sq_nonneg c)) = (Var[X; P]).toNNReal := by
    ext
    simp [c, Real.sq_sqrt (variance_nonneg X P), Real.toNNReal_of_nonneg (variance_nonneg X P)]
  refine ⟨by simpa only [Real.norm_eq_abs] using
    (hg.memLp (p := (q : ℝ≥0∞)) (ENNReal.natCast_ne_top q)).integrable_norm_pow', ?_⟩
  have hmap : P.map X = (gaussianReal 0 1).map (c * ·) := by
    rw [hg.map_eq_gaussianReal, hm, gaussianReal_map_const_mul, hc₂, mul_zero, mul_one]
  calc
    _ = ∫ z, |z| ^ q ∂(P.map X) := (integral_map hg.aemeasurable (by fun_prop)).symm
    _ = c ^ q * (∫ z, |z| ^ q ∂gaussianReal 0 1) := by
      rw [hmap, integral_map (by fun_prop : Measurable (c * ·)).aemeasurable (by fun_prop)]
      simp_rw [abs_mul, abs_of_nonneg hc, mul_pow, integral_const_mul]
    _ ≤ _ := by
      rw [mul_comm, show c = (Var[X; P]) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _,
        ← Real.rpow_natCast, ← Real.rpow_mul (variance_nonneg X P),
        show (1 / 2 : ℝ) * q = q / 2 by ring]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (variance_nonneg X P) hvar (by positivity))
        (integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _)

private theorem compJet_norm_le {n : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin n => Space d) (Space d)) :
    ‖L‖ ≤ ∑ i : Fin d, ∑ a : Fin n → Fin d, |L (fun j => EuclideanSpace.single (a j) 1) i| := by
  let L' (i : Fin d) : ContinuousMultilinearMap ℝ (fun _ : Fin n => Space d) ℝ :=
    (EuclideanSpace.proj i).compContinuousMultilinearMap L
  have h (z : Space d) : ‖z‖ ≤ ∑ i : Fin d, |z i| := by
    calc
      ‖z‖ = ‖∑ i : Fin d, z i • EuclideanSpace.single i (1 : ℝ)‖ := by
        congr 1
        simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
          ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr z).symm
      _ ≤ _ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
        simp [norm_smul, Real.norm_eq_abs])
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => abs_nonneg _) fun v => ?_
  calc
    ‖L v‖ ≤ ∑ i : Fin d, |L v i| := h _
    _ ≤ ∑ i : Fin d, ‖L' i‖ * ∏ j, ‖v j‖ :=
      Finset.sum_le_sum fun i _ => (L' i).le_opNorm v
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        (Finset.sum_le_sum fun i _ => Smooth.norm_spatialMultilinear_le_sum (L' i))
        (Finset.prod_nonneg fun _ _ => norm_nonneg _)

private theorem compNoise_jet_variance (hW : IsCompNoise P W Q) (hQ : IsIsotropicDivFreeCov Q)
    (T : ℝ≥0) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {u u' : ℝ≥0}, u ≤ u' → u' ≤ T → ∀ (x : Space d) (i : Fin d)
      (a : Fin n → Fin d),
      ∫ ω, (iteratedFDeriv ℝ n (fun z => (W u' ω z - W u ω z) i) x
        (fun j => EuclideanSpace.single (a j) 1)) ^ 2 ∂P ≤ B * ((u' - u : ℝ≥0) : ℝ) := by
  let V (a : Fin n → Fin d) (j : Fin n) : Space d := EuclideanSpace.single (a j) 1
  let K (i : Fin d) (a : Fin n → Fin d) (r : ℝ) :=
    Real.exp (-2 * r) * Real.exp r ^ n * (-Real.exp r) ^ n *
      iteratedFDeriv ℝ n (fun z => iteratedFDeriv ℝ n (fun z' => Q z' i i) z (V a)) 0 (V a)
  have hc (i a) : Continuous (K i a) :=
    ((((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_exp.pow n)).mul (Real.continuous_exp.neg.pow n)).mul continuous_const)
  let H (r : ℝ) := ∑ i : Fin d, ∑ a : Fin n → Fin d, |K i a r|
  have hH : Continuous H :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun a _ => (hc i a).abs
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := (T : ℝ))).exists_bound_of_continuousOn
    hH.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun {u u'} hu hu' x i a => ?_⟩
  simp only [pow_two, hW.integral_iteratedFDeriv_increment_mul hQ hu, sub_self, smul_zero]
  change (∫ r in (u : ℝ)..(u' : ℝ), K i a r) ≤ max B 0 * ((u' - u : ℝ≥0) : ℝ)
  rw [NNReal.coe_sub hu, mul_comm, ← smul_eq_mul, ← intervalIntegral.integral_const]
  refine intervalIntegral.integral_mono_on (by exact_mod_cast hu)
    ((hc i a).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) fun r hr => ?_
  calc
    K i a r ≤ |K i a r| := le_abs_self _
    _ ≤ H r :=
      (Finset.single_le_sum (f := fun b => |K i b r|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)).trans
        (Finset.single_le_sum (f := fun j => ∑ b, |K j b r|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    _ ≤ B := (le_abs_self _).trans (hB r ⟨(NNReal.coe_nonneg u).trans hr.1,
      hr.2.trans (by exact_mod_cast hu')⟩)
    _ ≤ max B 0 := le_max_left _ _

private theorem compNoise_jet_moment_order (hW : IsCompNoise P W Q) (hQ : IsIsotropicDivFreeCov Q)
    (T : ℝ≥0) (q n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u u' : ℝ≥0}, u ≤ u' → u' ≤ T → ∀ x : Space d,
      Integrable (fun ω => ‖iteratedFDeriv ℝ n (fun z => W u' ω z - W u ω z) x‖ ^ q) P ∧
      ∫ ω, ‖iteratedFDeriv ℝ n (fun z => W u' ω z - W u ω z) x‖ ^ q ∂P ≤
        C * ((u' - u : ℝ≥0) : ℝ) ^ ((q : ℝ) / 2) := by
  let := hW.gaussian.isProbabilityMeasure
  by_cases hq : q = 0
  · subst q
    refine ⟨1, zero_le_one, ?_⟩
    intro u u' _ _ x
    simp only [pow_zero, Nat.cast_zero, zero_div, Real.rpow_zero, mul_one, integral_const,
      probReal_univ, smul_eq_mul, le_refl, and_true]
    exact integrable_const 1
  obtain ⟨B, hB, hvar⟩ := compNoise_jet_variance hW hQ T n
  let A := Fin d × (Fin n → Fin d)
  let M := (∫ z, |z| ^ q ∂gaussianReal 0 1) * B ^ ((q : ℝ) / 2)
  have hM : 0 ≤ M := mul_nonneg (integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _)
    (Real.rpow_nonneg hB _)
  let D := (Fintype.card A : ℝ) ^ (q - 1)
  have hD : 0 ≤ D := by positivity
  refine ⟨D * (Fintype.card A * M), by positivity, fun {u u'} hu hu' x => ?_⟩
  let f (ω : Ω) (z : Space d) := W u' ω z - W u ω z
  have hf (ω : Ω) : ContDiff ℝ (⊤ : ℕ∞) (f ω) := (hW.smooth u' ω).sub (hW.smooth u ω)
  let L (ω : Ω) := iteratedFDeriv ℝ n (f ω) x
  let V (a : A) (j : Fin n) : Space d := EuclideanSpace.single (a.2 j) 1
  let F (a : A) (ω : Ω) := iteratedFDeriv ℝ n (fun z => f ω z a.1) x (V a)
  have hF (a : A) (ω : Ω) : F a ω = L ω (V a) a.1 := by
    let proj : Space d →L[ℝ] ℝ := EuclideanSpace.proj a.1
    exact congrArg (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin n => Space d) ℝ => L (V a))
      (proj.iteratedFDeriv_comp_left (hf ω).contDiffAt (by simp))
  let δ : ℝ := (u' - u : ℝ≥0)
  have hm (a : A) : Integrable (fun ω => |F a ω| ^ q) P ∧
      (∫ ω, |F a ω| ^ q ∂P) ≤ M * δ ^ ((q : ℝ) / 2) := by
    obtain ⟨hg, hc⟩ := hW.gaussian_iteratedFDeriv_increment u u' n a.1 x (V a)
    simpa only [F, f, M, δ, Real.mul_rpow hB (NNReal.coe_nonneg _), mul_assoc] using
      compGaussian_integral_abs_pow hg hc q (hvar hu hu' x a.1 a.2)
  have hL : StronglyMeasurable L := measurable_jet_comp hf
    (fun z => ((hW.measurable u' z).sub (hW.measurable u z)).stronglyMeasurable)
    (by simp) measurable_const
  have hdom (ω : Ω) : ‖L ω‖ ^ q ≤ D * ∑ a : A, |F a ω| ^ q := by
    calc
      _ ≤ (∑ a : A, |F a ω|) ^ q := by
        apply pow_le_pow_left₀ (norm_nonneg _)
        change ‖L ω‖ ≤ ∑ a : Fin d × (Fin n → Fin d), |F a ω|
        simpa only [hF, Fintype.sum_prod_type, V] using compJet_norm_le (L ω)
      _ ≤ _ := by
        have he : q - 1 + 1 = q := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hq)
        simpa only [D, Finset.card_univ, he] using
          pow_sum_le_card_mul_sum_pow (s := Finset.univ) (f := fun a : A => |F a ω|)
            (fun a _ => abs_nonneg _) (q - 1)
  have hInt : Integrable (fun ω => D * ∑ a : A, |F a ω| ^ q) P :=
    (integrable_finsetSum _ fun a _ => (hm a).1).const_mul D
  have hi : Integrable (fun ω => ‖L ω‖ ^ q) P :=
    hInt.mono' (hL.norm.pow q).aestronglyMeasurable (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      exact hdom ω)
  refine ⟨hi, (integral_mono hi hInt hdom).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum _ (fun a _ => (hm a).1)]
  calc
    _ ≤ D * ∑ _a : A, M * δ ^ ((q : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => (hm a).2) hD
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc, δ]

/-- On a finite time horizon, the jets of every order `≤ N` satisfy diffusive moment bounds. -/
theorem IsCompNoise.increment_moment_le (hW : IsCompNoise P W Q) (hQ : IsIsotropicDivFreeCov Q)
    (T : ℝ≥0) (q N : ℕ) :
    ∃ C : ℝ, ∀ n ≤ N, ∀ {u u' : ℝ≥0}, u ≤ u' → u' ≤ T → ∀ x : EuclideanSpace ℝ (Fin d),
      Integrable (fun ω => ‖iteratedFDeriv ℝ n (fun z => W u' ω z - W u ω z) x‖ ^ q) P ∧
      ∫ ω, ‖iteratedFDeriv ℝ n (fun z => W u' ω z - W u ω z) x‖ ^ q ∂P ≤
        C * ((u' - u : ℝ≥0) : ℝ) ^ ((q : ℝ) / 2) := by
  choose C hC0 hC using fun n => compNoise_jet_moment_order hW hQ T q n
  refine ⟨∑ n ∈ Finset.range (N + 1), C n, fun n hn {_ _} hu hu' x => ?_⟩
  exact ⟨(hC n hu hu' x).1, (hC n hu hu' x).2.trans
    (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ => hC0 j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
      (Real.rpow_nonneg (NNReal.coe_nonneg _) _))⟩

/-- On a finite time horizon, the jets through order three satisfy diffusive moment bounds. -/
theorem IsCompNoise.increment_moment (hW : IsCompNoise P W Q) (hQ : IsIsotropicDivFreeCov Q)
    (T : ℝ≥0) (q : ℕ) :
    ∃ C : ℝ, ∀ n ≤ 3, ∀ {u u' : ℝ≥0}, u ≤ u' → u' ≤ T → ∀ x : EuclideanSpace ℝ (Fin d),
      Integrable (fun ω => ‖iteratedFDeriv ℝ n (fun z => W u' ω z - W u ω z) x‖ ^ q) P ∧
      ∫ ω, ‖iteratedFDeriv ℝ n (fun z => W u' ω z - W u ω z) x‖ ^ q ∂P ≤
        C * ((u' - u : ℝ≥0) : ℝ) ^ ((q : ℝ) / 2) :=
  hW.increment_moment_le hQ T q 3

end MatrixChaos
