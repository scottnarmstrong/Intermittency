module

public import AnomalousScaling.Proof.Recurrence.MajorantS
public import AnomalousScaling.Proof.Recurrence.BlockExpansion
import AnomalousScaling.Proof.Recurrence.BlockMeasurable
import AnomalousScaling.Proof.Recurrence.Majorants
import AnomalousScaling.Proof.Recurrence.ErrorIntegral
import AnomalousScaling.Fresh.Vector.Moments
import Mathlib.Analysis.Matrix.MeasurableSpace
import Algsuperdiff.Assumptions.ShellField.J2Observable

/-! # The finite moments and Taylor error of a block -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Proof

/-- Steps 1, 3 and 4 of Proposition 4.1 for arbitrary families of vectors (AZ Lemma
`l.inc.recurrence`): `c` stands for the children, `x` for the grandchildren, `f` for the parents,
and `P`, `K`, `Q` for the lagged factors, the slopes and the fresh factors. -/
theorem recurrence_family_remainders (D A : ℝ) (hD : 1 ≤ D) (hA : 1 ≤ A) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ {d : ℕ} [NeZero d] {n L' L m : ℤ} {Ω : Type} [MeasurableSpace Ω] {P₀ : Measure Ω}
      [IsProbabilityMeasure P₀] {γ p : ℝ}, 0 < γ →
      2 ≤ p → p * Real.sqrt γ ≤ 1 → (p + 5) * γ ≤ 1 → p ^ 2 * γ ≤ 1 →
    ∀ (P K Q : pairIndex d n L' L m → Ω → Mat d)
      (x c f v w : ∀ i : pairIndex d n L' L m, pairCells d n L' i.1 → Ω → Vec d),
      (∀ i y ω, matVecMul (matTranspose (Q i ω)) (c i y ω) =
        matVecMul (matTranspose (P i ω)) (x i y ω) + v i y ω) →
      (∀ i y ω, f i y ω = matVecMul (matTranspose (Q i ω)) (c i y ω) +
        matVecMul (matTranspose (K i ω)) (x i y ω) + w i y ω) →
      (∀ i, AEMeasurable (P i) P₀) → (∀ i, AEMeasurable (Q i) P₀) → (∀ i, AEMeasurable (K i) P₀) →
      (∀ i y, AEMeasurable (x i y) P₀) → (∀ i y, AEMeasurable (c i y) P₀) →
      (∀ i y, AEMeasurable (f i y) P₀) → (∀ i y, AEMeasurable (v i y) P₀) →
      (∀ i y, AEMeasurable (w i y) P₀) →
    ∀ V : ℝ≥0∞,
    let s (ω : Ω) (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) :=
      Real.exp (matrixOperatorNorm (P i ω - 1)) * vecNorm (x i y ω)
    let t (ω : Ω) (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) :=
      vecNorm (v i y ω) + matrixOperatorNorm (K i ω) * vecNorm (x i y ω)
    let g (ω : Ω) (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) :=
      vecNorm (matVecMul (matTranspose (Q i ω)) (c i y ω)) ^ p
    let J (ω : Ω) (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) :=
      matInner (recurrenceTest p (x i y ω) (P i ω)) (K i ω)
    let U := ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦ vecNorm (f i y ω) ^ p) ∂P₀
    V < ⊤ →
    (∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦ s ω i y ^ p) ∂P₀) ≤ ENNReal.ofReal A * V →
    (∀ q : ℝ, 2 ≤ q → q ≤ p →
      (∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦
        Real.exp (2 * p * matrixOperatorNorm (P i ω - 1)) *
          vecNorm (x i y ω) ^ (p - q) * t ω i y ^ q) ∂P₀) ≤
        ENNReal.ofReal ((D * Real.sqrt (q * γ)) ^ q) * V) →
    (∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦ vecNorm (w i y ω) ^ p) ∂P₀) ≤
      ENNReal.ofReal ((D * p * γ) ^ p) * V →
    U < ⊤ ∧
    |U.toReal - (∫ ω, pairCellAvg (g ω) ∂P₀) - p * (∫ ω, pairCellAvg (J ω) ∂P₀)| ≤
        C * p ^ 2 * γ * V.toReal := by
  obtain ⟨C₀, hC₀, H⟩ := recurrence_majorants_from_mixed (2 * D) (by linarith)
  let K := C₀ * A
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le hC₀ hA
  let C := 2 * K + K * D * Real.exp D
  have hC : 1 ≤ C := by dsimp [C]; nlinarith [show 0 ≤ K * D * Real.exp D by positivity]
  refine ⟨C, hC, ?_⟩
  intro d _ n L' L m Ω _ P₀ _ γ p hγ hp hsqrt hγp hpg P K' Q' x c f v w hidv hidw hP hT hSlope hX hc
    hf hv hw V s t g J U₀ hV hsP hMix hW
  let : TopologicalSpace.PseudoMetrizableSpace (Mat d) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let ι := (Σ i : pairIndex d n L' L m, pairCells d n L' i.1)
  let : Fintype ι := @Fintype.ofFinite ι (finite_pairCellSigma d n L' L m)
  let μ : Measure (Ω × ι) := recurrenceCellLaw P₀
  let S (z : Ω × ι) := s z.1 z.2.1 z.2.2
  let T (z : Ω × ι) := t z.1 z.2.1 z.2.2
  let R (z : Ω × ι) := S z + 2 * T z
  let W (z : Ω × ι) := vecNorm (w z.2.1 z.2.2 z.1)
  let F (z : Ω × ι) := vecNorm (f z.2.1 z.2.2 z.1) ^ p
  let G (z : Ω × ι) := g z.1 z.2.1 z.2.2
  let Q (z : Ω × ι) := J z.1 z.2.1 z.2.2
  let U (z : Ω × ι) := vecNorm (x z.2.1 z.2.2 z.1)
  let δ (z : Ω × ι) := matrixOperatorNorm (P z.2.1 z.1 - 1)
  have hp0 : 0 ≤ p := by linarith
  have hU0 (z) : 0 ≤ U z := vecNorm_nonneg _
  have hδ0 (z) : 0 ≤ δ z := matrixOperatorNorm_nonneg _
  have hS0 (z) : 0 ≤ S z := mul_nonneg (Real.exp_pos _).le (hU0 z)
  have hT0 (z) : 0 ≤ T z :=
    add_nonneg (vecNorm_nonneg _) (mul_nonneg (matrixOperatorNorm_nonneg _) (hU0 z))
  have h2T0 (z) : 0 ≤ 2 * T z := mul_nonneg (by norm_num) (hT0 z)
  have hR0 (z) : 0 ≤ R z := add_nonneg (hS0 z) (mul_nonneg (by norm_num) (hT0 z))
  have hW0 (z) : 0 ≤ W z := vecNorm_nonneg _
  have hG0 (z) : 0 ≤ G z := Real.rpow_nonneg (vecNorm_nonneg _) _
  have hF0 (z) : 0 ≤ F z := Real.rpow_nonneg (vecNorm_nonneg _) _
  have hNorm : Measurable (vecNorm : Vec d → ℝ) := AnomalousScaling.Fresh.Vector.continuous_euclideanVecNorm.measurable
  have hOp : Measurable (matrixOperatorNorm : Mat d → ℝ) := ShellField.continuous_matrixOperatorNorm.measurable
  have hU (iy : ι) : AEMeasurable (fun ω ↦ U (ω, iy)) P₀ :=
    hNorm.comp_aemeasurable (hX iy.1 iy.2)
  have hδ (iy : ι) : AEMeasurable (fun ω ↦ δ (ω, iy)) P₀ :=
    hOp.comp_aemeasurable (recurrence_aemeasurable_matSub (hP iy.1) aemeasurable_const)
  have hmS (iy : ι) : AEMeasurable (fun ω ↦ S (ω, iy)) P₀ :=
    (hδ iy).exp.mul (hU iy)
  have hmT (iy : ι) : AEMeasurable (fun ω ↦ T (ω, iy)) P₀ :=
    (hNorm.comp_aemeasurable (hv iy.1 iy.2)).add
      ((hOp.comp_aemeasurable (hSlope iy.1)).mul (hU iy))
  have hmW (iy : ι) : AEMeasurable (fun ω ↦ W (ω, iy)) P₀ :=
    hNorm.comp_aemeasurable (hw iy.1 iy.2)
  have hmG (iy : ι) : AEMeasurable (fun ω ↦ G (ω, iy)) P₀ := by
    exact (hNorm.comp_aemeasurable
      (recurrence_aemeasurable_transposeMul (hT iy.1) (hc iy.1 iy.2))).pow_const p
  have hmQ (iy : ι) : AEMeasurable (fun ω ↦ Q (ω, iy)) P₀ :=
    recurrence_aemeasurable_matInner ((continuous_recurrenceTest hp).measurable.comp_aemeasurable
      ((hX iy.1 iy.2).prodMk (hP iy.1))) (hSlope iy.1)
  have hmF (iy : ι) : AEMeasurable (fun ω ↦ F (ω, iy)) P₀ :=
    (hNorm.comp_aemeasurable (hf iy.1 iy.2)).pow_const p
  have hmS' : AEMeasurable S μ := recurrence_aemeasurable_prod hmS
  have hmT' : AEMeasurable T μ := recurrence_aemeasurable_prod hmT
  have hmW' : AEMeasurable W μ := recurrence_aemeasurable_prod hmW
  have hmR : AEMeasurable R μ := hmS'.add (hmT'.const_mul 2)
  have hSup (f : Ω × ι → ℝ) (hf : ∀ iy, AEMeasurable (fun ω ↦ f (ω, iy)) P₀)
      (hn : ∀ z, 0 ≤ f z) :
      (∫⁻ z, ENNReal.ofReal (f z) ∂μ) =
        ∫⁻ ω, ENNReal.ofReal (pairCellAvg (fun i y ↦ f (ω, ⟨i, y⟩))) ∂P₀ :=
    (recurrence_lintegral_pairCellAvg hf hn).symm
  let L₀ := ENNReal.ofReal A * V
  have hs₀ : (∫⁻ z, ENNReal.ofReal (S z) ^ p ∂μ) ≤ L₀ := by
    simp_rw [ENNReal.ofReal_rpow_of_nonneg (hS0 _) hp0]
    rw [hSup _ (fun iy ↦ (hmS iy).pow_const _) (fun z ↦ Real.rpow_nonneg (hS0 z) _)]
    exact hsP
  have hmix (q : ℝ) (hq : 2 ≤ q) (hqp : q ≤ p) :
      (∫⁻ z, ENNReal.ofReal (S z) ^ (p - q) * ENNReal.ofReal (2 * T z) ^ q ∂μ) ≤
        ENNReal.ofReal (((2 * D) * Real.sqrt (q * γ)) ^ q) * L₀ := by
    have hq0 : 0 ≤ q := by linarith
    have hpq := sub_nonneg.mpr hqp
    let B (z : Ω × ι) := Real.exp (2 * p * δ z) * U z ^ (p - q) * T z ^ q
    have hB (iy : ι) : AEMeasurable (fun ω ↦ B (ω, iy)) P₀ :=
      (((hδ iy).const_mul _).exp.mul ((hU iy).pow_const _)).mul ((hmT iy).pow_const _)
    have hB0 (z) : 0 ≤ B z := by
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hU0 z) _))
        (Real.rpow_nonneg (hT0 z) _)
    have hpoint (z : Ω × ι) :
        (S z) ^ (p - q) * (2 * T z) ^ q ≤ (2 : ℝ) ^ q * B z := by
      change (Real.exp (δ z) * U z) ^ (p - q) * (2 * T z) ^ q ≤ _
      rw [Real.mul_rpow (Real.exp_pos _).le (hU0 z), Real.mul_rpow (by norm_num) (hT0 z), ← Real.exp_mul]
      have hδexp : Real.exp (δ z * (p - q)) ≤ Real.exp (2 * p * δ z) := Real.exp_le_exp.mpr (by
        calc
          _ = (p - q) * δ z := mul_comm _ _
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (hδ0 z))
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hδexp (Real.rpow_nonneg (hU0 z) (p - q)))
        (Real.rpow_nonneg (hT0 z) q)) (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) q)
      calc
        _ = Real.exp (δ z * (p - q)) * U z ^ (p - q) * T z ^ q * (2 : ℝ) ^ q := by ring
        _ ≤ _ := h
        _ = _ := by dsimp only [B]; ring
    have hcast (z : Ω × ι) : ENNReal.ofReal (S z) ^ (p - q) *
        ENNReal.ofReal (2 * T z) ^ q = ENNReal.ofReal (S z ^ (p - q) * (2 * T z) ^ q) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (hS0 z) hpq, ENNReal.ofReal_rpow_of_nonneg (h2T0 z) hq0,
        ENNReal.ofReal_mul (Real.rpow_nonneg (hS0 z) _)]
    simp_rw [hcast]
    refine (lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (hpoint z)).trans ?_
    simp_rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) q)]
    rw [lintegral_const_mul'' _ (recurrence_aemeasurable_prod hB).ennreal_ofReal, hSup B hB hB0]
    refine (mul_le_mul' le_rfl (hMix q hq hqp)).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) q),
      ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2)
        (mul_nonneg (by linarith : 0 ≤ D) (Real.sqrt_nonneg _)), mul_assoc]
    exact mul_le_mul' le_rfl (by dsimp only [L₀]; simpa only [one_mul, ENNReal.ofReal_one] using
      (mul_le_mul' (ENNReal.ofReal_le_ofReal hA) (le_refl V)))
  have hh := H hmS'.ennreal_ofReal ((hmT'.const_mul 2).ennreal_ofReal) hγ.le hp hsqrt hγp hs₀ hmix
  have hcastR (z : Ω × ι) : ENNReal.ofReal (R z) =
      ENNReal.ofReal (S z) + ENNReal.ofReal (2 * T z) :=
    ENNReal.ofReal_add (hS0 z) (h2T0 z)
  have hRp : (∫⁻ z, ENNReal.ofReal (R z ^ p) ∂μ) ≤ ENNReal.ofReal K * V := by
    simp_rw [← ENNReal.ofReal_rpow_of_nonneg (hR0 _) hp0, hcastR]
    refine hh.1.trans_eq ?_
    dsimp only [L₀, K]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have hRT : (∫⁻ z, ENNReal.ofReal (R z ^ (p - 2) * T z ^ 2) ∂μ) ≤ ENNReal.ofReal (K * γ) * V := by
    have hle (z : Ω × ι) : R z ^ (p - 2) * T z ^ 2 ≤ R z ^ (p - 2) * (2 * T z) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hT0 z) (by linarith only [hT0 z]) 2)
        (Real.rpow_nonneg (hR0 z) _)
    refine (lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (hle z)).trans ?_
    have hcast (z : Ω × ι) : ENNReal.ofReal (R z ^ (p - 2) * (2 * T z) ^ 2) =
        (ENNReal.ofReal (S z) + ENNReal.ofReal (2 * T z)) ^ (p - 2) *
          ENNReal.ofReal (2 * T z) ^ (2 : ℝ) := by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hR0 z) _),
        ← ENNReal.ofReal_rpow_of_nonneg (hR0 z) (sub_nonneg.mpr hp),
        ENNReal.ofReal_rpow_of_nonneg (h2T0 z) (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_two, hcastR]
    simp_rw [hcast]
    refine hh.2.trans_eq ?_
    dsimp only [L₀]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (by linarith : 0 ≤ C₀) hγ.le)]
    congr 2
    dsimp [K]
    ring
  have hWp : (∫⁻ z, ENNReal.ofReal (W z ^ p) ∂μ) ≤ ENNReal.ofReal ((D * p * γ) ^ p) * V := by
    rw [hSup _ (fun iy ↦ (hmW iy).pow_const _) (fun z ↦ Real.rpow_nonneg (hW0 z) _)]
    exact hW
  have hError (z : Ω × ι) :=
    recurrence_vector_pointwise_error hp (x z.2.1 z.2.2 z.1) (c z.2.1 z.2.2 z.1)
      (f z.2.1 z.2.2 z.1) (v z.2.1 z.2.2 z.1) (w z.2.1 z.2.2 z.1) (P z.2.1 z.1) (K' z.2.1 z.1)
      (Q' z.2.1 z.1) (hidv z.2.1 z.2.2 z.1) (hidw z.2.1 z.2.2 z.1)
  have hRint := (recurrence_integral_of_nonneg_bound (hmR.pow_const p)
    (fun z ↦ Real.rpow_nonneg (hR0 z) _) (by positivity) hV hRp).1
  have hGint := hRint.mono' (recurrence_aemeasurable_prod hmG).aestronglyMeasurable
    (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (hG0 z)]; exact (hError z).1)
  have hQint := hRint.mono' (recurrence_aemeasurable_prod hmQ).aestronglyMeasurable
    (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact (hError z).2.1)
  have hDone := recurrence_integrated_error hp hγ.le hK (by positivity : 0 ≤ D) hpg hV
    hmR hmT' hmW' hR0 hW0 (recurrence_aemeasurable_prod hmF) hGint hQint hRp hRT hWp
    (fun z ↦ (hError z).2.2)
  rw [show U₀ = _ from (hSup F hmF hF0).symm, ← ofReal_integral_eq_lintegral_ofReal hDone.1 (ae_of_all _ hF0)]
  refine ⟨ENNReal.ofReal_lt_top, ?_⟩
  rw [ENNReal.toReal_ofReal (integral_nonneg hF0)]
  rw [recurrence_integral_pairCellAvg hGint, recurrence_integral_pairCellAvg hQint]
  exact hDone.2

/-- Steps 1, 3 and 4 of Proposition 4.1. The hypotheses here are the instantiated
estimates from Proposition 3.13 and Theorem 3.14. -/
theorem recurrence_block_remainders (D A : ℝ) (hD : 1 ≤ D) (hA : 1 ≤ A) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ {d : ℕ} (M : ABKModel d) {γ cstar : ℝ}
      (_hγ : 0 < γ ∧ γ ≤ 1 / 256) (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
      (_hM : IsShellModel M γ cstar) (_hR : IsRotationInvariant M)
      {n L' L m : ℤ} {e e' : Vec d} (_he : vecNorm e = 1) (_he' : vecNorm e' = 1)
      {p : ℝ}, 2 ≤ p → p * Real.sqrt γ ≤ 1 → (p + 5) * γ ≤ 1 → p ^ 2 * γ ≤ 1 →
    ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m),
    let _ := neZero_of_model M
    let V := structureFunction M n e e' p L'
    let s (ω : ℤ → ShellField d) (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) :=
      Real.exp (matrixOperatorNorm (laggedFactor M hs i ω - 1)) * vecNorm (obsGrand M hs e' y ω)
    let t (ω : ℤ → ShellField d) (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) :=
      vecNorm (obsRemV M hs e' y ω) + matrixOperatorNorm (coarseSlope M hs i ω) *
        vecNorm (obsGrand M hs e' y ω)
    let g (ω : ℤ → ShellField d) (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) :=
      vecNorm (matVecMul (matTranspose (1 + blockFresh M hs i ω)) (obsChild M hs e' y ω)) ^ p
    let J (ω : ℤ → ShellField d) (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) :=
      matInner (recurrenceTest p (obsGrand M hs e' y ω) (laggedFactor M hs i ω)) (coarseSlope M hs i ω)
    V < ⊤ →
    (∀ i, AEMeasurable (laggedFactor M hs i) M.P.toMeasure) →
    (∀ i, AEMeasurable (blockFresh M hs i) M.P.toMeasure) →
    (∀ i, Integrable (coarseSlope M hs i) M.P.toMeasure) →
    (∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦ s ω i y ^ p) ∂M.P.toMeasure) ≤ ENNReal.ofReal A * V →
    (∀ q : ℝ, 2 ≤ q → q ≤ p →
      (∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦
        Real.exp (2 * p * matrixOperatorNorm (laggedFactor M hs i ω - 1)) *
          vecNorm (obsGrand M hs e' y ω) ^ (p - q) * t ω i y ^ q) ∂M.P.toMeasure) ≤
        ENNReal.ofReal ((D * Real.sqrt (q * γ)) ^ q) * V) →
    (∫⁻ ω, ENNReal.ofReal (pairCellAvg fun (_ : pairIndex d n L' L m) y ↦
      vecNorm (obsRemW M hs e' y ω) ^ p) ∂M.P.toMeasure) ≤ ENNReal.ofReal ((D * p * γ) ^ p) * V →
    structureFunction M n e e' p m < ⊤ ∧
    |(structureFunction M n e e' p m).toReal -
      (∫ ω, pairCellAvg (g ω) ∂M.P.toMeasure) - p * (∫ ω, pairCellAvg (J ω) ∂M.P.toMeasure)| ≤
        C * p ^ 2 * γ * V.toReal := by
  obtain ⟨C, hC, H⟩ := recurrence_family_remainders D A hD hA
  refine ⟨C, hC, ?_⟩
  intro d M γ cstar hγ hcstar hM hR n L' L m e e' he he' p hp hsqrt hγp hpg hs
    nd V s t g J hV hP hT hSlope hsP hMix hW
  let : TopologicalSpace.PseudoMetrizableSpace (Mat d) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hGrand (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) :
      AEMeasurable (obsGrand M hs e' y) M.P.toMeasure :=
    recurrence_aemeasurable_transposeMul (recurrence_measurable_grandCell M hs y).aemeasurable
      aemeasurable_const
  have hChild (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) :
      AEMeasurable (obsChild M hs e' y) M.P.toMeasure :=
    recurrence_aemeasurable_transposeMul (recurrence_measurable_childCell M hs y).aemeasurable
      aemeasurable_const
  have hK (i : pairIndex d n L' L m) := (hSlope i).1.aemeasurable
  rw [recurrence_parent_moment M hγ hcstar hM hR he he' hp hs]
  exact H hγ.1 hp hsqrt hγp hpg (laggedFactor M hs) (coarseSlope M hs)
    (fun i ω ↦ 1 + blockFresh M hs i ω) (fun _ y ↦ obsGrand M hs e' y) (fun _ y ↦ obsChild M hs e' y)
    (fun _ y ω ↦ matVecMul (matTranspose (parentCell M hs y ω)) e') (fun _ y ↦ obsRemV M hs e' y)
    (fun _ y ↦ obsRemW M hs e' y) (recurrence_child_eq_grand_add M hs e')
    (recurrence_parent_eq_child_add M hs e') hP (fun i ↦ (hT i).const_add 1) hK hGrand hChild
    (fun _ y ↦ recurrence_aemeasurable_transposeMul
      (recurrence_measurable_parentCell M hs y).aemeasurable aemeasurable_const)
    (fun i y ↦ recurrence_aemeasurable_obsRemV M hs e' i y (hT i) (hP i))
    (fun i y ↦ recurrence_aemeasurable_obsRemW M hs e' i y (hT i) (hK i))
    V hV hsP hMix hW

end AnomalousScaling.Proof
