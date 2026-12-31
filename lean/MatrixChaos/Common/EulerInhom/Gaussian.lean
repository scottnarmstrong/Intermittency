module

public import MatrixChaos.Frozen.Defs.frobNorm
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.IdentDistrib
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import MatrixChaos.Common.Gaussian.Law
import Mathlib.Analysis.MeanInequalities

/-! # Gaussian estimates for inhomogeneous Euler steps -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem inhom_real_gaussian_moment {X : Ω → ℝ} (hX : HasGaussianLaw X P)
    (hmean : ∫ ω, X ω ∂P = 0) {q v : ℝ} (hq : 0 ≤ q)
    (hv : ∫ ω, X ω ^ 2 ∂P ≤ v) :
    Integrable (fun ω => |X ω| ^ q) P ∧
      (∫ ω, |X ω| ^ q ∂P) ≤ (∫ x, |x| ^ q ∂gaussianReal 0 1) * v ^ (q / 2) := by
  have := hX.isProbabilityMeasure
  have hv' : Var[X; P] ≤ v := by
    simpa only [variance_eq_integral hX.aemeasurable, hmean, sub_zero] using hv
  let c := Real.sqrt (Var[X; P])
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hc₂ : (NNReal.mk (c ^ 2) (sq_nonneg c)) = (Var[X; P]).toNNReal := by
    ext
    simp [c, Real.sq_sqrt (variance_nonneg X P), Real.toNNReal_of_nonneg (variance_nonneg X P)]
  have hm := (continuous_abs.rpow_const (fun _ => Or.inr hq)).measurable
  refine ⟨?_, ?_⟩
  · simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq] using
      (hX.memLp (p := ENNReal.ofReal q) ENNReal.ofReal_ne_top).integrable_norm_rpow'
  · calc
      _ = ∫ x, |x| ^ q ∂(P.map X) := (integral_map hX.aemeasurable hm.aestronglyMeasurable).symm
      _ = ∫ x, |x| ^ q ∂((gaussianReal 0 1).map (c * ·)) := by
        rw [hX.map_eq_gaussianReal, hmean, gaussianReal_map_const_mul, hc₂, mul_zero, mul_one]
      _ = (Var[X; P]) ^ (q / 2) * (∫ x, |x| ^ q ∂gaussianReal 0 1) := by
        rw [integral_map (by fun_prop : Measurable (c * ·)).aemeasurable hm.aestronglyMeasurable]
        simp_rw [abs_mul, abs_of_nonneg hc, Real.mul_rpow hc (abs_nonneg _), integral_const_mul]
        rw [show c = (Var[X; P]) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _, ← Real.rpow_mul
          (variance_nonneg X P), show (1 / 2 : ℝ) * q = q / 2 by ring]
      _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (variance_nonneg X P) hv' (by positivity))
          (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)

/-- A centred Gaussian matrix whose entry variances are bounded by `v` has a Frobenius
moment of order `q` bounded by a constant times `v ^ (q / 2)`. -/
theorem exists_integral_frobNorm_rpow_le_of_gaussian {q : ℝ} (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      {P : Measure Ω} {Y : Ω → Matrix (Fin d) (Fin d) ℝ} {v : ℝ},
      HasGaussianLaw Y P → (∀ i j, ∫ ω, Y ω i j ∂P = 0) →
      (∀ i j, ∫ ω, Y ω i j ^ 2 ∂P ≤ v) →
      Integrable (fun ω => frobNorm (Y ω) ^ q) P ∧
        (∫ ω, frobNorm (Y ω) ^ q ∂P) ≤ C * v ^ (q / 2) := by
  let D := ((d : ℝ) * d) ^ (q / 2 - 1)
  let m := ∫ x, |x| ^ q ∂gaussianReal 0 1
  have hD : 0 ≤ D := by positivity
  have hm : 0 ≤ m := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  refine ⟨D * ((d : ℝ) * d) * m, by positivity, ?_⟩
  intro Ω _ P Y v hY hc hv
  have hY' : HasGaussianLaw (E := Fin d → Fin d → ℝ) Y P := hY
  have hi := fun i j => inhom_real_gaussian_moment ((hY'.eval i).eval j) (hc i j)
    (by linarith : 0 ≤ q) (hv i j)
  have hy := integrable_frobNorm_rpow_of_entries hq hY.aemeasurable fun i j => (hi i j).1
  let f := fun ω (p : Fin d × Fin d) => |Y ω p.1 p.2| ^ q
  have hf (p : Fin d × Fin d) : Integrable (fun ω => f ω p) P := (hi p.1 p.2).1
  have hsum : Integrable (fun ω => ∑ p, f ω p) P := integrable_finsetSum _ fun p _ => hf p
  refine ⟨hy, (integral_mono hy (hsum.const_mul D) fun ω => ?_).trans ?_⟩
  · change frobNorm (Y ω) ^ q ≤ D * ∑ p, f ω p
    have he (z : ℝ) : (z ^ (2 : ℕ)) ^ (q / 2) = |z| ^ q := by
      rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
      norm_num [mul_div_cancel₀]
    have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
      (s := (Finset.univ : Finset (Fin d × Fin d))) (p := q / 2)
      (f := fun p => Y ω p.1 p.2 ^ (2 : ℕ)) (by linarith) (fun _ _ => sq_nonneg _)
    simp only [he, Fintype.sum_prod_type, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Nat.cast_mul, ← frobNorm_sq_eq_sum_entries] at h
    simpa only [abs_of_nonneg (frobNorm_nonneg (Y ω)), f, D, Fintype.sum_prod_type] using h
  · change (∫ ω, D * ∑ p, f ω p ∂P) ≤ _
    rw [integral_const_mul, integral_finsetSum _ fun p _ => hf p]
    calc
      _ ≤ D * ∑ _p : Fin d × Fin d, m * v ^ (q / 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => (hi p.1 p.2).2) hD
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_prod, mul_assoc]

/-- A centred Gaussian matrix has the same law as its negative. -/
theorem identDistrib_neg_of_centredGaussian
    {Y : Ω → Matrix (Fin d) (Fin d) ℝ} (hY : HasGaussianLaw Y P)
    (hc : ∀ i j, ∫ ω, Y ω i j ∂P = 0) :
    IdentDistrib (fun ω => -Y ω) Y P P := by
  have := hY.isProbabilityMeasure
  have hY' : HasGaussianLaw (E := Fin d → Fin d → ℝ) Y P := hY
  have hneg : HasGaussianLaw (fun ω => -Y ω) P :=
    hY'.map_of_measurable (-ContinuousLinearMap.id ℝ (Fin d → Fin d → ℝ)) (by fun_prop)
  have hm (i j : Fin d) := ((hY'.eval i).eval j).memLp (p := 2) ENNReal.ofNat_ne_top
  apply Gaussian.identDistrib_of_hasCov hneg hY (T := covTensor P Y)
  · refine ⟨fun i j => ?_, ?_⟩
    · change MemLp (-fun ω => Y ω i j) 2 P ∧ (∫ ω, -(Y ω i j) ∂P) = 0
      exact ⟨(hm i j).neg, by rw [integral_neg, hc, neg_zero]⟩
    · funext i j k l
      simp only [covTensor, Matrix.neg_apply, neg_mul_neg]
  · exact ⟨fun i j => ⟨hm i j, hc i j⟩, rfl⟩

end MatrixChaos
