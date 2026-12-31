module

public import MatrixChaos.Composition.Double.Limit.Driver
public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Frozen.Defs.eulerProduct
import MatrixChaos.Composition.Double.Limit.TimeChange
import MatrixChaos.Composition.NvJacobian.Transfer
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # A continuous version of the double-limit driver

The driver `nvDriver` of the proof of Theorem 3.6(ii) is built from the transposed Jacobians of the
noise, which are continuous in time only up to modification (`IsCompNoise.exists_isEulerDriver_nvJac`).
Its continuous version `B_i(τ) = G_i((τ/c) ∧ t_i)` has the same finite-dimensional laws, the
hypotheses of Lemma 6.1(ii), and Euler products with the limit `N_{t_i}(y_i)`
(`sections/07-pf-composition.tex:71`).
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
variable {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- The continuous version of `nvDriver`, with the covariance data of Lemma 6.1(ii), and the
identification of its Euler products with those of the Jacobians. -/
theorem IsCompNoise.exists_nvEulerDriver (hW : IsCompNoise P W Q) (hQ : IsIsotropicDivFreeCov Q)
    (β : ℝ) (c : ℝ≥0) (hc : 0 < c) (hβ : β ^ 2 = c) (t : Fin m → ℝ≥0)
    (y : Fin m → EuclideanSpace ℝ (Fin d)) (Λ : ℝ≥0) (ht : ∀ i, t i ≤ Λ / c) :
    ∃ B : ℝ≥0 → Ω → Fin m → Matrix (Fin d) (Fin d) ℝ,
      (∀ τ, Measurable (B τ)) ∧ (∀ ω, ContinuousOn (fun τ => B τ ω) (Set.Iic Λ)) ∧
      (∀ᵐ ω ∂P, B 0 ω = 0) ∧
      IsGaussianProcess (E := Fin m → Fin d → Fin d → ℝ)
        (fun (τ : Set.Iic Λ) ω i => Matrix.of.symm (B τ ω i)) P ∧
      HasIndepIncrements (fun τ : Set.Iic Λ => B τ) P ∧
      (∀ τ i k l, ∫ ω, B τ ω i k l ∂P = 0) ∧
      (∀ τ i j k l k' l', ∫ ω, B τ ω i k l * B τ ω j k' l' ∂P =
        ∫ ρ in (0 : ℝ)..τ, nvSig Q c t y i j ρ k l k' l') ∧
      ∀ i (N : Ω → Matrix (Fin d) (Fin d) ℝ),
        TendstoInL2 P (fun n : ℕ => eulerProduct (nvJac W (y i)) β (t i) (2 ^ n)) atTop N →
        TendstoInL2 P (fun n : ℕ => eulerProduct (fun τ ω => B τ ω i) 1 Λ (2 ^ n)) atTop N := by
  have := hW.gaussian.isProbabilityMeasure
  choose G C₀ hae hG using fun i => hW.exists_isEulerDriver_nvJac hQ β (y i) (t i)
  let B : ℝ≥0 → Ω → Fin m → Matrix (Fin d) (Fin d) ℝ := fun τ ω i => G i (min (τ / c) (t i)) ω
  have hB (τ : ℝ≥0) : ∀ᵐ ω ∂P, B τ ω = nvDriver W β c t y τ ω := by
    filter_upwards [ae_all_iff.2 fun i => hae i (min (τ / c) (t i))] with ω h
    funext i
    exact h i
  refine ⟨B, fun τ => .of_eval fun i => (hG i).measurable _, fun ω => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine continuousOn_pi.2 fun i => ((hG i).continuousOn ω).comp
      ((continuous_id.div_const c).min continuous_const).continuousOn fun τ _ => min_le_right _ _
  · filter_upwards [ae_all_iff.2 fun i => (hG i).zero] with ω h
    funext i
    simpa [B] using h i
  · have g : IsGaussianProcess (E := Fin m → Fin d → Fin d → ℝ)
        (fun τ ω i => Matrix.of.symm (nvDriver W β c t y τ ω i)) P :=
      isGaussianProcess_nvDriver β c t y hW
    exact (g.congr fun τ => by
      filter_upwards [hB τ] with ω h
      funext i
      exact congrArg _ (congrFun h i).symm).restrict (Set.Iic Λ)
  · intro n s hs
    have h := hasIndepIncrements_nvDriver β c t y hW hQ n (fun i => (s i : ℝ≥0))
      (fun a b hab => hs hab)
    refine (iIndepFun_congr fun i => ?_).1 h
    filter_upwards [hB (s i.succ), hB (s i.castSucc)] with ω h1 h2
    simp only [h1, h2]
  · intro τ i k l
    rw [integral_congr_ae (g := fun ω => nvDriver W β c t y τ ω i k l)
      (by filter_upwards [hB τ] with ω h; simp only [h]), integral_nvDriver β c t y hW]
  · intro τ i j k l k' l'
    rw [integral_congr_ae (g := fun ω => nvDriver W β c t y τ ω i k l *
        nvDriver W β c t y τ ω j k' l') (by filter_upwards [hB τ] with ω h; simp only [h]),
      integral_nvDriver_mul β c t y hW hQ hc hβ]
  · intro i N hN
    have hfun (n : ℕ) : eulerProduct (fun s => β • nvJac W (y i) s) 1 (t i) (2 ^ n) =
        eulerProduct (nvJac W (y i)) β (t i) (2 ^ n) := by
      funext ω
      simp only [eulerProduct, meshIncrement, Pi.smul_apply, one_smul, smul_sub]
    have hspec : TendstoInL2 P (fun n : ℕ => eulerProd (G i) (uniformPartition (t i) (2 ^ n)))
        atTop N := by
      refine ⟨hN.1, fun a b => (hN.2 a b).congr fun n => eLpNorm_congr_ae ?_⟩
      have h1 := eulerProduct_ae_congr (hae i) 1 (t i) (2 ^ n)
      rw [hfun n] at h1
      filter_upwards [h1] with ω h
      rw [← h]
      simp only [eulerProduct_eq_eulerProd, one_smul]
    exact tendstoInL2_eulerProduct_timeChange (hG i) (ht i) hspec
