module

public import AnomalousScaling.SecondOrder.Chain23.Pair
public import AnomalousScaling.SecondOrder.Chain23.Shells

/-!
# Unweighted chain moments

The readout of the chain moment below the top, used in the induction
hypothesis and in the interpolation at AZ `sections/11-second-order.tex:183-185`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

/-- Identify the unweighted mixed moment with the integral of the individual cell moments, for
any two families of vectors. -/
theorem so_mixed_sections_of_vectors {d : ℕ} [NeZero d] (M : ABKModel d) {n L' L m : ℤ}
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (v u : (Fin d → ℤ) → (ℤ → ShellField d) → Vec d)
    (hv : ∀ y, Measurable[completedSigma M] (fun ω ↦ ENNReal.ofReal (vecNorm (v y ω))))
    (hu : ∀ y, Measurable[completedSigma M] (fun ω ↦ ENNReal.ofReal (vecNorm (u y ω))))
    {p q : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) :
    let I := Σ i : pairIndex d n L' L m, pairCells d n L' i.1
    let ν : Measure I := (Nat.card I : ℝ≥0∞)⁻¹ • Measure.count
    (∫⁻ ω, ENNReal.ofReal (pairCellAvg (fun (_ : pairIndex d n L' L m) y ↦
      vecNorm (v y.1 ω) ^ (p - q) * vecNorm (u y.1 ω) ^ q))
      ∂completedLaw M) =
    ∫⁻ i, (∫⁻ ω,
      ENNReal.ofReal (vecNorm (v i.2.1 ω)) ^ (p - q) *
        ENNReal.ofReal (vecNorm (u i.2.1 ω)) ^ q ∂completedLaw M) ∂ν := by
  intro I ν
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  let f (z : (ℤ → ShellField d) × I) :=
    vecNorm (v z.2.2.1 z.1) ^ (p - q) * vecNorm (u z.2.2.1 z.1) ^ q
  have hn (z : (ℤ → ShellField d) × I) : 0 ≤ f z :=
    mul_nonneg (Real.rpow_nonneg (vecNorm_nonneg _) _) (Real.rpow_nonneg (vecNorm_nonneg _) _)
  have he (z : (ℤ → ShellField d) × I) : ENNReal.ofReal (f z) =
      ENNReal.ofReal (vecNorm (v z.2.2.1 z.1)) ^ (p - q) *
        ENNReal.ofReal (vecNorm (u z.2.2.1 z.1)) ^ q := by
    dsimp only [f]
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (vecNorm_nonneg _) _),
      ENNReal.ofReal_rpow_of_nonneg (vecNorm_nonneg _) (sub_nonneg.2 hqp),
      ENNReal.ofReal_rpow_of_nonneg (vecNorm_nonneg _) hq]
  have hf (i : I) : AEMeasurable (fun ω ↦ f (ω, i)) (completedLaw M) := by
    have H := ((((hv i.2.1).pow_const (p - q)).mul ((hu i.2.1).pow_const q)).ennreal_toReal).aemeasurable (μ := completedLaw M)
    refine H.congr (ae_of_all _ fun ω ↦ ?_)
    change (ENNReal.ofReal (vecNorm (v i.2.1 ω)) ^ (p - q) *
        ENNReal.ofReal (vecNorm (u i.2.1 ω)) ^ q).toReal = f (ω, i)
    rw [← he (ω, i), ENNReal.toReal_ofReal (hn _)]
  rw [so_lintegral_pairCellAvg_sections hs hf hn]
  exact lintegral_congr fun i ↦ lintegral_congr fun ω ↦ he (ω, i)

end AnomalousScaling.SecondOrder
