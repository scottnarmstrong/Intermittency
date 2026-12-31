module

public import AZCondensed.Slopes.BandRowB.Base
import AZCondensed.Slopes.BandRowB.Stationarity
import AZCondensed.Model.Law.Invariance
import AZCondensed.Prelim.Grid.Partition
import Homogenization.Book.Ch01.Theorems.NormScaling
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! The average fluctuation of the endpoint observation matrices. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (triadicLatticePoint)
open scoped BigOperators ENNReal Matrix.Norms.L2Operator

namespace AZCondensed.Slopes

noncomputable section

private theorem integral_norm_centered_average_le {Ω E ι : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Fintype ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → E) (B : E) (hX : ∀ i, Integrable (X i) μ)
    (R : ℝ) (hR : 0 ≤ R) (hClose : ∀ i, (∫ ω, ‖X i ω - B‖ ∂μ) ≤ R) :
    let Y (ω : Ω) : E := (Fintype.card ι : ℝ)⁻¹ • ∑ i, (X i ω - ∫ ω', X i ω' ∂μ)
    Integrable (fun ω ↦ ‖Y ω‖) μ ∧ (∫ ω, ‖Y ω‖ ∂μ) ≤ 2 * R := by
  intro Y
  let Z (i : ι) (ω : Ω) := X i ω - ∫ ω', X i ω' ∂μ
  have hZ (i : ι) : Integrable (Z i) μ := (hX i).sub (integrable_const _)
  have hc (i : ι) : ‖(∫ ω, X i ω ∂μ) - B‖ ≤ R := by
    have he : (∫ ω, X i ω ∂μ) - B = ∫ ω, (X i ω - B) ∂μ := by
      rw [integral_sub (hX i) (integrable_const B), integral_const, probReal_univ, one_smul]
    exact (he ▸ norm_integral_le_integral_norm (fun ω ↦ X i ω - B)).trans (hClose i)
  have hbound (i : ι) : (∫ ω, ‖Z i ω‖ ∂μ) ≤ 2 * R := by
    have hpt (ω : Ω) : ‖Z i ω‖ ≤ ‖X i ω - B‖ + R := by
      rw [show Z i ω = (X i ω - B) - ((∫ ω', X i ω' ∂μ) - B) by dsimp only [Z]; abel]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (hc i))
    have hInt : Integrable (fun ω ↦ ‖X i ω - B‖) μ := ((hX i).sub (integrable_const B)).norm
    calc
      _ ≤ ∫ ω, ‖X i ω - B‖ + R ∂μ := integral_mono (hZ i).norm (hInt.add (integrable_const R)) hpt
      _ = (∫ ω, ‖X i ω - B‖ ∂μ) + R := by
        rw [integral_add hInt (integrable_const R), integral_const, probReal_univ, one_smul]
      _ ≤ _ := by linarith only [hClose i]
  let a := (Fintype.card ι : ℝ)⁻¹
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hsum : Integrable (fun ω ↦ ∑ i, Z i ω) μ :=
    integrable_finsetSum _ (fun i _ ↦ hZ i)
  have hY : Integrable Y μ := Integrable.smul a hsum
  refine ⟨hY.norm, ?_⟩
  calc
    _ ≤ ∫ ω, a * ∑ i, ‖Z i ω‖ ∂μ := by
      refine integral_mono hY.norm ((integrable_finsetSum _ fun i _ ↦ (hZ i).norm).const_mul a)
        (fun ω ↦ ?_)
      change ‖a • ∑ i, Z i ω‖ ≤ a * ∑ i, ‖Z i ω‖
      rw [norm_smul, Real.norm_of_nonneg ha]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) ha
    _ = a * ∑ i, ∫ ω, ‖Z i ω‖ ∂μ := by
      rw [integral_const_mul, integral_finsetSum _ (fun i _ ↦ (hZ i).norm)]
    _ ≤ a * ∑ _ : ι, 2 * R :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hbound i) ha
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, a, ← mul_assoc]
      by_cases hcard : Fintype.card ι = 0
      · simp only [hcard, Nat.cast_zero, inv_zero, mul_zero, zero_mul]
        positivity
      · rw [inv_mul_cancel₀ (by exact_mod_cast hcard), one_mul]

local instance endpointMatrixContinuousENorm {d : ℕ} : ContinuousENorm (Mat d) :=
  SeminormedAddGroup.toContinuousENorm

/-- Equation (8.40). At the clipped endpoint the average of the centered cell matrices is bounded by
twice the origin perturbation, and hence by a constant times p√γ. -/
theorem base_cell_matrix_fluctuation_of_inputs (d J : ℕ) (cstar : ℝ)
    (e_obs_direct :
      ∃ C₀ C γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 0 < C ∧
        0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ (n : ℤ) (g : ℕ), (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ →
        ∀ a ∈ cellIndex d n (n + 2 + (g : ℤ) - 2),
        ∀ (e' : Vec d), vecNorm e' = 1 → ∀ obs : Observation d n,
        let y : Vec d := (3 : ℝ) ^ n • fun i ↦ (a i : ℝ)
        let m := n + 2 + (g : ℤ)
        let η := observationVector M n e' obs 0 m y
        AEMeasurable η M.P.toMeasure ∧
        ∀ q : ℝ, 1 ≤ q → q ≤ 4 * p →
          (∫⁻ ω, (ENNReal.ofReal
            (vecNorm (η ω - matVecMul (matTranspose (freshPairMatrix M 0 y m (n + 2) ω)) e'))) ^ q
            ∂M.P.toMeasure) ^ (1 / q) ≤ ENNReal.ofReal (C * Real.sqrt (q * γ))) :
    ∃ C₀ C γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 0 < C ∧
      0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ) (e' : Vec d), vecNorm e' = 1 → ∀ obs : Observation d n,
      ∀ L' : ℤ, n + 2 ≤ L' →
      let H (z : Vec d) (ω : ℤ → ShellField d) : Mat d := fun i j ↦
        latticeAverage z n (n + 2 - 2) (fun y ↦
          powerRankOne p (observationVector M n e' obs z (n + 2) y ω) i j)
      let A (ω : ℤ → ShellField d) : Mat d := fun i j ↦
        latticeAverage 0 n (L' - 2) (fun z ↦
          (H z ω - ∫ ω', H z ω' ∂M.P.toMeasure) i j)
      Integrable (fun ω ↦ ‖A ω‖) M.P.toMeasure ∧
      (∫ ω, ‖A ω‖ ∂M.P.toMeasure) ≤ 2 * (∫ ω, ‖H 0 ω - powerRankOne p e'‖ ∂M.P.toMeasure) ∧
      2 * (∫ ω, ‖H 0 ω - powerRankOne p e'‖ ∂M.P.toMeasure) ≤ C * p * Real.sqrt γ := by
  obtain ⟨C₀, K, γ₀, hC₀, hK, hγ₀, hγ₀', hbase⟩ :=
    base_cell_matrix_perturbation_of_inputs d J cstar e_obs_direct
  refine ⟨C₀, 2 * K, γ₀, hC₀, by positivity, hγ₀, hγ₀', ?_⟩
  intro γ hγ hγmax p hp hrange M hM hR n e' he' obs L' hL H A
  let Ω := ℤ → ShellField d
  let μ := M.P.toMeasure
  let G := powerRankOne p e'
  obtain ⟨_, hHmeas, hHnorm, hClose⟩ := hbase γ hγ hγmax p hp hrange M hM hR n e' he' obs
  have hI₀ : Integrable (H 0) μ :=
    (integrable_norm_iff hHmeas.aestronglyMeasurable).mp hHnorm
  have hShift (z : Vec d) : H z = H 0 ∘ ShellField.translateSequence z :=
    funext fun ω ↦ observation_matrix_cube_translate M hR n (n + 2) le_rfl z e' he' obs p ω
  have hmp (z : Vec d) : MeasurePreserving (ShellField.translateSequence z) μ μ :=
    (shellLaw_invariant M hR z 1 (Matrix.orthogonalGroup (Fin d) ℝ).one_mem).1
  let D (z : Vec d) (ω : Ω) : ℝ := ‖H z ω - G‖
  let R := ∫ ω, D 0 ω ∂μ
  have hD₀ : Integrable (D 0) μ := (hI₀.sub (integrable_const G)).norm
  have hD (z : Vec d) : (∫ ω, D z ω ∂μ) = R := by
    let T := ShellField.translateSequence z
    have hm : AEStronglyMeasurable (D 0) (μ.map T) := by
      rw [(hmp z).map_eq]
      exact hD₀.aestronglyMeasurable
    calc
      _ = ∫ ω, D 0 (T ω) ∂μ := by simp only [D, hShift z, Function.comp_apply, T]
      _ = ∫ ω, D 0 ω ∂μ.map T := (integral_map (hmp z).measurable.aemeasurable hm).symm
      _ = R := by rw [(hmp z).map_eq]
  let α := cellIndex d n (L' - 2)
  have hα : α.Finite := Set.finite_of_ncard_ne_zero (by
    change (cellIndex d n (L' - 2)).ncard ≠ 0
    rw [Prelim.ncard_cellIndex (by omega : n ≤ L' - 2)]
    positivity)
  let := hα.fintype
  let z (a : α) : Vec d := (3 : ℝ) ^ n • fun i ↦ (a.val i : ℝ)
  have hA (ω : Ω) : A ω = (Fintype.card α : ℝ)⁻¹ • ∑ a, (H (z a) ω - ∫ ω', H (z a) ω' ∂μ) := by
    ext i j
    simp only [A, latticeAverage, ← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype,
      Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, div_eq_inv_mul, Set.fintypeCard_eq_ncard,
      α, z, μ, zero_add]
  have hAvg := integral_norm_centered_average_le μ (fun a : α ↦ H (z a)) G
    (fun a ↦ hShift (z a) ▸ (hmp (z a)).integrable_comp_of_integrable hI₀)
    R (integral_nonneg fun _ ↦ norm_nonneg _) (fun a ↦ (hD (z a)).le)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hA] using hAvg.1
  · simpa only [hA, R, D, μ, G] using hAvg.2
  · have hbClose : (∫⁻ ω, ENNReal.ofReal (D 0 ω) ∂μ) ≤ ENNReal.ofReal (K * p * Real.sqrt γ) := hClose
    rw [← ofReal_integral_eq_lintegral_ofReal hD₀ (ae_of_all _ fun _ ↦ norm_nonneg _)] at hbClose
    have hr := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ K * p * Real.sqrt γ)).mp hbClose
    exact (mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

end

end AZCondensed.Slopes
