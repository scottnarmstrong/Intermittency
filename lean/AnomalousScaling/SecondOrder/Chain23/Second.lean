module

public import AnomalousScaling.SecondOrder.Chain23.ModelTerm
public import AnomalousScaling.SecondOrder.Chain23.Pair
import AnomalousScaling.SecondOrder.Chain23.Integrate
import AnomalousScaling.SecondOrder.Chain23.TermMeasurable
import AnomalousScaling.Proof.Recurrence.Sampling
import Mathlib.Tactic.Linarith

/-!
# The summed second term of the chain induction

AZ `sections/11-second-order.tex:211-215,249-253`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

/-- Sum the bounds of Steps 2 and 3 on the pair-cell average of (e.so.two) (for every `p ≥ 1`), for any
vectors `v` and `u` in place of `η_{s-2}` and `r_{s-1}`. -/
theorem so_chain_second_moment_of_vectors {d : ℕ} [NeZero d] (M : ABKModel d) {γ cstar : ℝ}
    (hM : IsShellModel M γ cstar) (hrot : IsRotationInvariant M)
    {n k₀ k l L' L m : ℤ} (hs : n + 2 ≤ k₀ ∧ k₀ ≤ k ∧ k ≤ l)
    (hT : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (v u : (Fin d → ℤ) → (ℤ → ShellField d) → Vec d)
    (hv : ∀ y, Measurable[completedSigma M] (fun ω ↦ ENNReal.ofReal (vecNorm (v y ω))))
    (hu : ∀ y, Measurable[completedSigma M] (fun ω ↦ ENNReal.ofReal (vecNorm (u y ω))))
    (top s : ℕ)
    {p q C C' : ℝ} (hγ : 0 ≤ γ) (hp : 1 ≤ p) (hq : 1 ≤ q) (hqp : q ≤ p) (hC : 0 ≤ C) (hC' : 1 ≤ C')
    (P : ℝ≥0∞)
    (hsmall : C * Real.sqrt (2 * p * γ) ≤ 1) (hexp : 4 * Real.exp 1 * C * p * Real.sqrt γ ≤ 1)
    (hlarge : 128 * C' * Real.sqrt (p * γ) ≤ 1) :
    let I := Σ i : pairIndex d n L' L m, pairCells d n L' i.1
    let μ := completedLaw M
    let ν : Measure I := (Nat.card I : ℝ≥0∞)⁻¹ • Measure.count
    let F (z : I) (ω : ℤ → ShellField d) := matrixOperatorNorm (soFresh M hs.1 hs.2.1 z.2.1 ω)
    let U (z : I) (ω : ℤ → ShellField d) := ENNReal.ofReal (soUpsilon M hT z.1 top s ω)
    let A (ω : ℤ → ShellField d) (z : I) := ENNReal.ofReal (vecNorm (v z.2.1 ω))
    let R (ω : ℤ → ShellField d) (z : I) := ENNReal.ofReal (vecNorm (u z.2.1 ω))
    let S (ω : ℤ → ShellField d) (z : I) := ENNReal.ofReal (matrixOperatorNorm (so_chain_slope M hs z.2.1 ω))
    let W (ω : ℤ → ShellField d) (z : I) := U z ω ^ p * ENNReal.ofReal (Real.exp ((p - q) * F z ω))
    (∀ i, Measurable[sigmaIoc M L' m] (U i)) →
    (∀ u ∈ Set.Icc (0 : ℝ) (p - q),
      (∫⁻ i, (∫⁻ ω, W ω i * A ω i ^ (p - u) * R ω i ^ u * S ω i ^ q ∂μ) ∂ν) ≤
        ENNReal.ofReal C' * ENNReal.ofReal (C' ^ (2 : ℕ) * Real.sqrt (q * γ)) ^ q *
        (if u ≤ p / 2 then ENNReal.ofReal (C * Real.sqrt (max (2 * u) 1 * γ)) ^ u
          else ENNReal.ofReal (2 * C' * Real.sqrt (p * γ)) ^ u) * P) →
    (∫⁻ ω, ENNReal.ofReal (pairCellAvg (fun (i : pairIndex d n L' L m) y ↦
      soUpsilon M hT i top s ω ^ p * Real.exp ((p - q) * F ⟨i, y⟩ ω) *
      (vecNorm (v y.1 ω) + vecNorm (u y.1 ω)) ^ (p - q) *
      vecNorm (v y.1 ω) ^ q * matrixOperatorNorm (so_chain_slope M hs y.1 ω) ^ q))
      ∂μ) ≤
      5 * (ENNReal.ofReal C' * ENNReal.ofReal (C' ^ (2 : ℕ) * Real.sqrt (q * γ)) ^ q * P) := by
  classical
  intro I μ ν F U A R S W hU hterm
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  let : Fintype I := @Fintype.ofFinite I (Proof.finite_pairCellSigma d n L' L m)
  have hp₀ : 0 ≤ p := by linarith only [hp]
  have hq₀ := zero_le_one.trans hq
  have hpq := sub_nonneg.2 hqp
  have hA (i : I) : AEMeasurable (fun ω ↦ A ω i) μ := (hv i.2.1).aemeasurable
  have hR (i : I) : AEMeasurable (fun ω ↦ R ω i) μ := (hu i.2.1).aemeasurable
  let X (z : (ℤ → ShellField d) × I) := W z.1 z.2 * S z.1 z.2 ^ q
  have hX (i : I) : AEMeasurable (fun ω ↦ X (ω, i)) μ := by
    have hw := (hU i).mono (completion_le_completedSigma M (shellsSigma_le_pi (Set.Ioc L' m))) le_rfl
    obtain ⟨hS, hV⟩ := so_chain_slope_factors_measurable M hM hrot hs i.2.1 (p - q)
    have hE := hV.mono (completion_le_completedSigma M (shellsSigma_le_pi (Set.Ioc k₀ k))) le_rfl
    exact (((hw.pow_const p).mul hE).aemeasurable).mul (hS.aemeasurable.pow_const q)
  have hb := @so_cell_chain_binomial_of_one_le _ _ _ _ _ _ μ ν _ _ X
    (fun z ↦ A z.1 z.2) (fun z ↦ R z.1 z.2) hX hA hR p q C C' γ hp hq hqp
      hC (zero_le_one.trans hC') hγ hsmall hexp hlarge
      (ENNReal.ofReal C' * ENNReal.ofReal (C' ^ (2 : ℕ) * Real.sqrt (q * γ)) ^ q * P)
  have hbound := hb fun t ht ↦ by
    have H := hterm t ht
    have he : ENNReal.ofReal (if t ≤ p / 2 then (C * Real.sqrt (max (2 * t) 1 * γ)) ^ t
        else (2 * C' * Real.sqrt (p * γ)) ^ t) =
        if t ≤ p / 2 then ENNReal.ofReal (C * Real.sqrt (max (2 * t) 1 * γ)) ^ t
          else ENNReal.ofReal (2 * C' * Real.sqrt (p * γ)) ^ t := by
      split <;> simp only [ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ C * Real.sqrt (max (2 * t) 1 * γ)) ht.1,
        ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ 2 * C' * Real.sqrt (p * γ)) ht.1]
    rw [he]
    change (∫⁻ i, (∫⁻ ω, (W ω i * S ω i ^ q) * (A ω i ^ (p - t) * R ω i ^ t) ∂μ) ∂ν) ≤ _
    exact (le_of_eq (lintegral_congr fun _ ↦ lintegral_congr fun _ ↦ by ac_rfl)).trans
      (H.trans_eq (by ac_rfl))
  let f (z : (ℤ → ShellField d) × I) :=
    soUpsilon M hT z.2.1 top s z.1 ^ p * Real.exp ((p - q) * F z.2 z.1) *
      (vecNorm (v z.2.2.1 z.1) + vecNorm (u z.2.2.1 z.1)) ^ (p - q) *
        vecNorm (v z.2.2.1 z.1) ^ q * matrixOperatorNorm (so_chain_slope M hs z.2.2.1 z.1) ^ q
  have hU₀ (z : (ℤ → ShellField d) × I) : 0 ≤ soUpsilon M hT z.2.1 top s z.1 := by
    unfold soUpsilon
    split <;> positivity
  have he (z : (ℤ → ShellField d) × I) :
      ENNReal.ofReal (f z) = X z * ((A z.1 z.2 + R z.1 z.2) ^ (p - q) * A z.1 z.2 ^ q) := by
    have hw := mul_nonneg (Real.rpow_nonneg (hU₀ z) p) (Real.exp_nonneg ((p - q) * F z.2 z.1))
    have ha := Real.rpow_nonneg (vecNorm_nonneg (v z.2.2.1 z.1)) q
    have hrs := Real.rpow_nonneg
      (add_nonneg (vecNorm_nonneg (v z.2.2.1 z.1))
        (vecNorm_nonneg (u z.2.2.1 z.1))) (p - q)
    dsimp only [f, X, W, A, R, S, U]
    rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hw hrs) ha), ENNReal.ofReal_mul (mul_nonneg hw hrs),
      ENNReal.ofReal_mul hw, ENNReal.ofReal_mul (Real.rpow_nonneg (hU₀ z) p),
      ← ENNReal.ofReal_rpow_of_nonneg (hU₀ z) hp₀,
      ← ENNReal.ofReal_rpow_of_nonneg (add_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _)) hpq,
      ← ENNReal.ofReal_rpow_of_nonneg (vecNorm_nonneg _) hq₀,
      ← ENNReal.ofReal_rpow_of_nonneg (matrixOperatorNorm_nonneg _) hq₀,
      ENNReal.ofReal_add (vecNorm_nonneg _) (vecNorm_nonneg _)]
    ac_rfl
  have hf₀ (z : (ℤ → ShellField d) × I) : 0 ≤ f z :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (hU₀ z) _) (Real.exp_nonneg _))
      (Real.rpow_nonneg (add_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _)) _))
      (Real.rpow_nonneg (vecNorm_nonneg _) _)) (Real.rpow_nonneg (matrixOperatorNorm_nonneg _) _)
  have hf (i : I) : AEMeasurable (fun ω ↦ f (ω, i)) μ :=
    ((hX i).mul (((hA i).add (hR i)).pow_const (p - q) |>.mul ((hA i).pow_const q))).ennreal_toReal.congr
      (ae_of_all _ fun ω ↦ by
        change (X (ω, i) * ((A ω i + R ω i) ^ (p - q) * A ω i ^ q)).toReal = f (ω, i)
        rw [← he]
        exact ENNReal.toReal_ofReal (hf₀ _))
  change (∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦ f (ω, ⟨i, y⟩)) ∂μ) ≤ _
  rw [so_lintegral_pairCellAvg_sections hT hf hf₀]
  simp only [he]
  exact hbound

/-- Sum the bounds of Steps 2 and 3 on the pair-cell average of (e.so.two) for the cell vectors (for every `p ≥ 1`). -/
theorem so_chain_second_moment_of_one_le {d : ℕ} [NeZero d] (M : ABKModel d) {γ cstar : ℝ}
    (hM : IsShellModel M γ cstar) (hrot : IsRotationInvariant M)
    {n k₀ k l L' L m : ℤ} (hs : n + 2 ≤ k₀ ∧ k₀ ≤ k ∧ k ≤ l)
    (hT : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (e' : Vec d) (top s : ℕ)
    {p q C C' : ℝ} (hγ : 0 ≤ γ) (hp : 1 ≤ p) (hq : 1 ≤ q) (hqp : q ≤ p) (hC : 0 ≤ C) (hC' : 1 ≤ C')
    (P : ℝ≥0∞)
    (hsmall : C * Real.sqrt (2 * p * γ) ≤ 1) (hexp : 4 * Real.exp 1 * C * p * Real.sqrt γ ≤ 1)
    (hlarge : 128 * C' * Real.sqrt (p * γ) ≤ 1) :
    let I := Σ i : pairIndex d n L' L m, pairCells d n L' i.1
    let μ := completedLaw M
    let ν : Measure I := (Nat.card I : ℝ≥0∞)⁻¹ • Measure.count
    let F (z : I) (ω : ℤ → ShellField d) := matrixOperatorNorm (soFresh M hs.1 hs.2.1 z.2.1 ω)
    let U (z : I) (ω : ℤ → ShellField d) := ENNReal.ofReal (soUpsilon M hT z.1 top s ω)
    let A (ω : ℤ → ShellField d) (z : I) := ENNReal.ofReal (vecNorm (soEta M hs.1 e' z.2.1 ω))
    let R (ω : ℤ → ShellField d) (z : I) := ENNReal.ofReal (vecNorm (soRem M hs.1 hs.2.1 e' z.2.1 ω))
    let S (ω : ℤ → ShellField d) (z : I) := ENNReal.ofReal (matrixOperatorNorm (so_chain_slope M hs z.2.1 ω))
    let W (ω : ℤ → ShellField d) (z : I) := U z ω ^ p * ENNReal.ofReal (Real.exp ((p - q) * F z ω))
    (∀ i, Measurable[sigmaIoc M L' m] (U i)) →
    (∀ u ∈ Set.Icc (0 : ℝ) (p - q),
      (∫⁻ i, (∫⁻ ω, W ω i * A ω i ^ (p - u) * R ω i ^ u * S ω i ^ q ∂μ) ∂ν) ≤
        ENNReal.ofReal C' * ENNReal.ofReal (C' ^ (2 : ℕ) * Real.sqrt (q * γ)) ^ q *
        (if u ≤ p / 2 then ENNReal.ofReal (C * Real.sqrt (max (2 * u) 1 * γ)) ^ u
          else ENNReal.ofReal (2 * C' * Real.sqrt (p * γ)) ^ u) * P) →
    (∫⁻ ω, ENNReal.ofReal (pairCellAvg (fun (i : pairIndex d n L' L m) y ↦
      soUpsilon M hT i top s ω ^ p * Real.exp ((p - q) * F ⟨i, y⟩ ω) *
      (vecNorm (soEta M hs.1 e' y.1 ω) + vecNorm (soRem M hs.1 hs.2.1 e' y.1 ω)) ^ (p - q) *
      vecNorm (soEta M hs.1 e' y.1 ω) ^ q * matrixOperatorNorm (so_chain_slope M hs y.1 ω) ^ q))
      ∂μ) ≤
      5 * (ENNReal.ofReal C' * ENNReal.ofReal (C' ^ (2 : ℕ) * Real.sqrt (q * γ)) ^ q * P) :=
  so_chain_second_moment_of_vectors M hM hrot hs hT (soEta M hs.1 e') (soRem M hs.1 hs.2.1 e')
    (fun y ↦ (so_eta_norm_measurable M hs.1 e' y).mono (sigmaLE_le_completedSigma M k₀ _) le_rfl)
    (fun y ↦ (so_chain_term_factors_measurable M hM hrot hs e' y (p - q)).1)
    top s hγ hp hq hqp hC hC' P hsmall hexp hlarge

/-- Sum the bounds of Steps 2 and 3 on the actual pair-cell average of (e.so.two). -/
theorem so_chain_second_moment_le {d : ℕ} [NeZero d] (M : ABKModel d) {γ cstar : ℝ}
    (hM : IsShellModel M γ cstar) (hrot : IsRotationInvariant M)
    {n k₀ k l L' L m : ℤ} (hs : n + 2 ≤ k₀ ∧ k₀ ≤ k ∧ k ≤ l)
    (hT : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (e' : Vec d) (top s : ℕ)
    {p q C C' : ℝ} (hγ : 0 ≤ γ) (hp : 2 ≤ p) (hq : 1 ≤ q) (hqp : q ≤ p) (hC : 0 ≤ C) (hC' : 1 ≤ C')
    (P : ℝ≥0∞)
    (hsmall : C * Real.sqrt (2 * p * γ) ≤ 1) (hexp : 4 * Real.exp 1 * C * p * Real.sqrt γ ≤ 1)
    (hlarge : 128 * C' * Real.sqrt (p * γ) ≤ 1) :
    let I := Σ i : pairIndex d n L' L m, pairCells d n L' i.1
    let μ := completedLaw M
    let ν : Measure I := (Nat.card I : ℝ≥0∞)⁻¹ • Measure.count
    let F (z : I) (ω : ℤ → ShellField d) := matrixOperatorNorm (soFresh M hs.1 hs.2.1 z.2.1 ω)
    let U (z : I) (ω : ℤ → ShellField d) := ENNReal.ofReal (soUpsilon M hT z.1 top s ω)
    let A (ω : ℤ → ShellField d) (z : I) := ENNReal.ofReal (vecNorm (soEta M hs.1 e' z.2.1 ω))
    let R (ω : ℤ → ShellField d) (z : I) := ENNReal.ofReal (vecNorm (soRem M hs.1 hs.2.1 e' z.2.1 ω))
    let S (ω : ℤ → ShellField d) (z : I) := ENNReal.ofReal (matrixOperatorNorm (so_chain_slope M hs z.2.1 ω))
    let W (ω : ℤ → ShellField d) (z : I) := U z ω ^ p * ENNReal.ofReal (Real.exp ((p - q) * F z ω))
    (∀ i, Measurable[sigmaIoc M L' m] (U i)) →
    (∀ u ∈ Set.Icc (0 : ℝ) (p - q),
      (∫⁻ i, (∫⁻ ω, W ω i * A ω i ^ (p - u) * R ω i ^ u * S ω i ^ q ∂μ) ∂ν) ≤
        ENNReal.ofReal C' * ENNReal.ofReal (C' ^ (2 : ℕ) * Real.sqrt (q * γ)) ^ q *
        (if u ≤ p / 2 then ENNReal.ofReal (C * Real.sqrt (max (2 * u) 1 * γ)) ^ u
          else ENNReal.ofReal (2 * C' * Real.sqrt (p * γ)) ^ u) * P) →
    (∫⁻ ω, ENNReal.ofReal (pairCellAvg (fun (i : pairIndex d n L' L m) y ↦
      soUpsilon M hT i top s ω ^ p * Real.exp ((p - q) * F ⟨i, y⟩ ω) *
      (vecNorm (soEta M hs.1 e' y.1 ω) + vecNorm (soRem M hs.1 hs.2.1 e' y.1 ω)) ^ (p - q) *
      vecNorm (soEta M hs.1 e' y.1 ω) ^ q * matrixOperatorNorm (so_chain_slope M hs y.1 ω) ^ q))
      ∂μ) ≤
      5 * (ENNReal.ofReal C' * ENNReal.ofReal (C' ^ (2 : ℕ) * Real.sqrt (q * γ)) ^ q * P) :=
  so_chain_second_moment_of_one_le M hM hrot hs hT e' top s hγ (one_le_two.trans hp) hq hqp hC hC' P
    hsmall hexp hlarge

end AnomalousScaling.SecondOrder
