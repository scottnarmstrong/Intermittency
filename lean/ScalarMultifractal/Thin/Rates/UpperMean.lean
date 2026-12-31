module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import ScalarMultifractal.Thin.Rates.Slopes
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Exponents.Projections.Face
import IntermittentField.Zero.Cells.Seq
import QuenchedIntermittency.Zero.Limits.Matrix
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.Dimension.Upper.Average
import ScalarMultifractal.Points.Similarity.Neighbours
import ScalarMultifractal.Points.Similarity.PairMoment
import ScalarMultifractal.Thin.Rates.CellMoment
import ScalarMultifractal.Thin.Rates.EnergySums
import ScalarMultifractal.Thin.Rates.Enlarged
import ScalarMultifractal.Thin.Rates.Measurable

/-! # The mean gradients and increments (Theorem 3.14, Step 2)

Source: `sections/09-thin.tex`, proof of Theorem 3.14, Step 2. For `p = 2q < 1` and `A = q - 2q(1 - q)/(d + 2)` the means
of the averages of the gradients and of the increments are at most `C e^{(A + η)H}`. The bounds for one cell are averaged
by concavity, and the averages of the energies are those of `EnergySums`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField ScalarMultifractal.Thin.Block ScalarMultifractal.Increments
open scoped ENNReal

namespace ScalarMultifractal.Thin.Rates

variable {d : ℕ}

/-- Averages of concave powers. -/
private theorem average_rpow_le {α : Type*} (C : Finset α) (hC : 0 < C.card) (Y : α → ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t)
    (ht1 : t ≤ 1) : (∑ y ∈ C, Y y ^ t) / (C.card : ℝ≥0∞) ≤ ((∑ y ∈ C, Y y) / (C.card : ℝ≥0∞)) ^ t := by
  have h := Dimension.Upper.average_rpow_mul_rpow_le C Y (fun _ ↦ 1) ht (sub_nonneg.2 ht1) (by ring)
  have hc : (C.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hC.ne'
  simpa [ENNReal.div_self hc (ENNReal.natCast_ne_top _)] using h

/-- The mean of an average over the cells and the slopes. -/
private theorem lintegral_average_le {α ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω} {C : Finset α}
    (hC : 0 < C.card) {f : α → ι → Ω → ℝ≥0∞} (hf : ∀ y ∈ C, ∀ a, AEMeasurable (f y a) P) {Y : α → ℝ≥0∞} {K Z : ℝ≥0∞}
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (h : ∀ y ∈ C, ∀ a, ∫⁻ ω, f y a ω ∂P ≤ K * Y y ^ t)
    (hY : (∑ y ∈ C, Y y) / (C.card : ℝ≥0∞) ≤ Z) :
    ∫⁻ ω, (∑ y ∈ C, ∑ a, f y a ω) / (C.card : ℝ≥0∞) ∂P ≤ Fintype.card ι * (K * Z ^ t) := by
  have hm (y) (hy : y ∈ C) : AEMeasurable (fun ω ↦ ∑ a, f y a ω) P :=
    Finset.aemeasurable_fun_sum _ fun a _ ↦ hf y hy a
  simp only [div_eq_mul_inv]
  rw [lintegral_mul_const'' _ (Finset.aemeasurable_fun_sum _ hm), lintegral_finsetSum' _ hm, ← div_eq_mul_inv]
  calc _ ≤ (∑ y ∈ C, Fintype.card ι * (K * Y y ^ t)) / (C.card : ℝ≥0∞) := by
        refine ENNReal.div_le_div_right (Finset.sum_le_sum fun y hy ↦ ?_) _
        rw [lintegral_finsetSum' _ fun a _ ↦ hf y hy a]
        refine (Finset.sum_le_sum fun a _ ↦ h y hy a).trans_eq ?_
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    _ = Fintype.card ι * (K * ((∑ y ∈ C, Y y ^ t) / (C.card : ℝ≥0∞))) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, mul_div_assoc, mul_div_assoc]
    _ ≤ _ := by
        gcongr
        exact (average_rpow_le C hC Y ht ht1).trans (ENNReal.rpow_le_rpow hY ht)

/-- The exponents: with `t = 1/(1 + ς)` the bound is `e^{(A + η)H}`. -/
private theorem exponent_le {D q η ς B γ N H : ℝ} (hD : 0 < D) (hq : 0 < q) (hq1 : 2 * q < 1) (hη : 0 < η)
    (hς : 0 < ς) (hςη : ς ≤ η / 2) (hB : 0 < B) (hγ1 : γ ≤ 1) (hH0 : 0 ≤ H)
    (hH : H = (N - 2) * γ * Real.log 3) :
    (3 : ℝ) ^ (γ * N * q) * (B * Real.exp (-((2 * (q * (1 + ς)) * (1 - q * (1 + ς)) / (D + 2) - η / 2) * H))) ^
        (1 / (1 + ς)) ≤
      9 ^ q * B ^ (1 / (1 + ς)) * Real.exp ((q - 2 * q * (1 - q) / (D + 2) + η) * H) := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have e1 : (3 : ℝ) ^ (γ * N * q) ≤ 9 ^ q * Real.exp (q * H) := by
    rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos (by norm_num), ← Real.exp_add,
      show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
    refine Real.exp_le_exp.2 ?_
    have : γ * (2 * q * Real.log 3) ≤ 1 * (2 * q * Real.log 3) := mul_le_mul_of_nonneg_right hγ1 (by positivity)
    rw [hH]
    push_cast
    linarith only [this]
  have e2 : -((2 * (q * (1 + ς)) * (1 - q * (1 + ς)) / (D + 2) - η / 2) * H) * (1 / (1 + ς)) ≤
      (-(2 * q * (1 - q) / (D + 2)) + η) * H := by
    have h1 : (2 * (q * (1 + ς)) * (1 - q * (1 + ς)) / (D + 2) - η / 2) * (1 / (1 + ς)) =
        2 * q * (1 - q) / (D + 2) - 2 * q ^ 2 * ς / (D + 2) - η / 2 / (1 + ς) := by
      field_simp
      ring
    have h2 : 2 * q ^ 2 * ς / (D + 2) ≤ ς := by
      rw [div_le_iff₀ (by positivity)]
      have : 2 * q ^ 2 ≤ D + 2 := by nlinarith only [hq, hq1, hD]
      nlinarith only [mul_le_mul_of_nonneg_right this hς.le]
    have h3 : η / 2 / (1 + ς) ≤ η / 2 := div_le_self (by positivity) (by linarith only [hς])
    have h4 : -(2 * q * (1 - q) / (D + 2)) + η ≥
        -((2 * (q * (1 + ς)) * (1 - q * (1 + ς)) / (D + 2) - η / 2) * (1 / (1 + ς))) := by
      rw [h1]
      linarith only [h2, h3, hςη]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h4 hH0)
    ring
  rw [Real.mul_rpow hB.le (Real.exp_pos _).le, ← Real.exp_mul]
  calc _ ≤ 9 ^ q * Real.exp (q * H) * (B ^ (1 / (1 + ς)) *
        Real.exp ((-(2 * q * (1 - q) / (D + 2)) + η) * H)) :=
        mul_le_mul e1 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 e2) (by positivity)) (by positivity) (by positivity)
    _ = 9 ^ q * B ^ (1 / (1 + ς)) * (Real.exp (q * H) * Real.exp ((-(2 * q * (1 - q) / (D + 2)) + η) * H)) := by ring
    _ = _ := by rw [← Real.exp_add]; ring_nf

/-- The increments of one cell against its oscillation. -/
private theorem increment_le [NeZero d] (ξ : Vec d) (ω : ℤ → ShellField d) (c : Vec d) (l : ℤ) {q : ℝ} (hq : 0 < q)
    (hq1 : 2 * q ≤ 1) :
    ENNReal.ofReal (((3 : ℝ) ^ l) ^ (2 * q))⁻¹ * pairMean (inviscidSolution 0 ξ ω) (2 * q) (cube c l) ≤
      2 * ENNReal.ofReal (cubeOscillation (cube c l) l (inviscidSolution 0 ξ ω)) ^ (2 * q) := by
  have h3 : (0 : ℝ) < 3 ^ l := by positivity
  have h4 : ENNReal.ofReal (((3 : ℝ) ^ l) ^ (2 * q))⁻¹ = ENNReal.ofReal ((3 : ℝ) ^ (-l)) ^ (2 * q) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), zpow_neg, Real.inv_rpow h3.le]
  refine (mul_le_mul' le_rfl (Points.pairMean_le (continuous_inviscidSolution 0 ξ ω) c l (by positivity) hq1)).trans_eq ?_
  rw [cubeOscillation, ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ (by positivity), h4]
  ring

/-- **The mean gradients and increments.** -/
theorem exists_upper_means (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) {q η : ℝ}
    (hq : 0 < q) (hq1 : 2 * q < 1) (hη : 0 < η) :
    ∃ (C : ℝ≥0∞) (γ₀ H₀ : ℝ), C ≠ ⊤ ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar →
      IsRotationInvariant M → ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ N : ℕ, 4 ≤ N → H₀ ≤ ((N : ℝ) - 2) * γ * Real.log 3 → ∀ (ι : Type) [Fintype ι] (S₀ : ι → Vec d),
      (∀ a, vecNorm (S₀ a) = 1) →
      let D := Real.exp ((q - 2 * q * (1 - q) / ((d : ℝ) + 2) + η) * (((N : ℝ) - 2) * γ * Real.log 3))
      ∫⁻ ω, gradAvg S₀ q N ω ∂M.P.toMeasure ≤ Fintype.card ι * (C * ENNReal.ofReal D) ∧
      ∫⁻ ω, incrSum S₀ q N ω ∂M.P.toMeasure ≤ Fintype.card ι * (C * ENNReal.ofReal D) := by
  obtain ⟨ς, hς, hς1, hς2, hς3⟩ : ∃ ς : ℝ, 0 < ς ∧ ς ≤ 2 * q ∧ ς ≤ η / 2 ∧ ς ≤ 1 / 2 :=
    ⟨min (2 * q) (min (η / 2) (1 / 2)), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hr : 1 ≤ 2 * q * ((1 + ς) / ς) := by
    rw [← mul_div_assoc, le_div_iff₀ hς]
    nlinarith only [hς1, mul_pos hq hς]
  have hq' : 0 < q * (1 + ς) := by positivity
  have hq'1 : q * (1 + ς) < 1 := by nlinarith only [hq, hq1, hς3, hς]
  obtain ⟨C, γ₁, hC, hγ₁, H₁⟩ := exists_cell_upper d hd cstar hc hq hς hr
  obtain ⟨B, γ₂, H₀, hB, hγ₂, H₂⟩ := exists_energy_sums d hd cstar hc hq' hq'1 (half_pos hη)
  obtain ⟨γ₃, hγ₃, H₃⟩ := zcells_aemeasurable_inviscidCellMatrix d hd cstar hc
  obtain ⟨γ₄, hγ₄, H₄⟩ := exists_aemeasurable_pairMean d hd cstar hc
  obtain ⟨γ₅, hγ₅, H₅⟩ := Cells.exists_ae_energyMeasureOf_faces d hd cstar hc
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set t : ℝ := 1 / (1 + ς) with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := div_le_one_of_le₀ (by linarith only [hς]) (by positivity)
  refine ⟨2 * C * ENNReal.ofReal (9 ^ q * B ^ t), min (min (min γ₁ γ₂) (min γ₃ γ₄)) (min γ₅ 1), H₀, by finiteness,
    by positivity, ?_⟩
  intro γ hγ hle M hM hR μ hμ N hN hH ι _ S₀ hS D
  have g12 := hle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have g34 := hle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have g5 : γ ≤ γ₅ := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have g6 : γ ≤ 1 := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hH0 : 0 ≤ ((N : ℝ) - 2) * γ * Real.log 3 :=
    mul_nonneg (mul_nonneg (by linarith only [hN4]) hγ.le) hl3.le
  set 𝒞 := cellFin d (-(N : ℤ)) (-2) with h𝒞
  have hcard : 0 < 𝒞.card := card_cellFin_pos d (by omega)
  set K : ℝ≥0∞ := C * ENNReal.ofReal ((3 : ℝ) ^ (γ * N * q)) with hK
  set Z : ℝ≥0∞ := ENNReal.ofReal (B * Real.exp (-((2 * (q * (1 + ς)) * (1 - q * (1 + ς)) / ((d : ℝ) + 2) - η / 2) *
    (((N : ℝ) - 2) * γ * Real.log 3)))) with hZ
  have hKZ : K * Z ^ t ≤ C * ENNReal.ofReal (9 ^ q * B ^ t) * ENNReal.ofReal D := by
    rw [hK, hZ, ENNReal.ofReal_rpow_of_nonneg (by positivity) ht0, mul_assoc C, mul_assoc C,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
      (exponent_le (by exact_mod_cast NeZero.pos d) hq hq1 hη hς hς2 hB g6 hH0 rfl))
  -- the energies of `ξ` are at most those of the trace
  let Y (n : ℤ) (y : Fin d → ℤ) : ℝ≥0∞ := ∫⁻ ω, (energyCellMass none (μ ω) (cube (latticePt (-(N : ℤ)) y) n) /
    volume (cube (latticePt (-(N : ℤ)) y) n)) ^ (q * (1 + ς)) ∂M.P.toMeasure
  have hY (ξ : {ξ : Vec d // vecNorm ξ = 1}) (n : ℤ) (y : Fin d → ℤ) :
      (∫⁻ ω, (energyCellMass (some ξ) (μ ω) (cube (latticePt (-(N : ℤ)) y) n) /
        volume (cube (latticePt (-(N : ℤ)) y) n)) ^ (q * (1 + ς)) ∂M.P.toMeasure) ^ t ≤ Y n y ^ t := by
    refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) ht0
    filter_upwards [H₅ γ hγ g5 M hM hR μ hμ] with ω ⟨hA, _⟩
    refine ENNReal.rpow_le_rpow (ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal ?_) _) hq'.le
    exact (QuenchedIntermittency.Zero.qizero_quad_bounds (hA _ (measurableSet_cube _ _)) ξ.2).2
  have hsub (y) (hy : y ∈ 𝒞) : cube (latticePt (-(N : ℤ)) y) (2 - (N : ℤ)) ⊆ cube 0 0 :=
    (nine_cell_subset (by omega) (mem_cellFin.1 hy)).trans (TwoLevel.chainA_cube_subset _ (by norm_num))
  have hcell (y) (hy : y ∈ 𝒞) (a : ι) := H₁ γ hγ (g12.trans (min_le_left _ _)) M hM hR μ hμ ⟨S₀ a, hS a⟩ N
    (by omega) y (hsub y hy)
  have hsum (n : ℤ) (hn : n = -(N : ℤ) ∨ n = 2 - (N : ℤ)) : (∑ y ∈ 𝒞, Y n y) / (𝒞.card : ℝ≥0∞) ≤ Z :=
    H₂ γ hγ (g12.trans (min_le_right _ _)) M hM hR μ hμ N hN hH n hn
  constructor
  · -- the gradients
    refine le_trans (lintegral_mono fun ω ↦ ?_) ((lintegral_average_le hcard (Y := Y (-(N : ℤ))) (Z := Z) (K := K)
      (f := fun y a ω ↦ ENNReal.ofReal (vecNormSq (matVecMul
        (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω) (S₀ a))) ^ q) (fun y hy a ↦ ?_) ht0 ht1
      (fun y hy a ↦ (hcell y hy a).1.trans (mul_le_mul' le_rfl (hY _ _ _))) (hsum _ (Or.inl rfl))).trans ?_)
    · refine ENNReal.div_le_div_right (Finset.sum_le_sum fun y _ ↦ ?_) _
      have h0 (a : ι) : 0 ≤ vecNormSq (matVecMul
          (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω) (S₀ a)) := vecNormSq_nonneg _
      rw [slopeSq, ← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun a _ ↦ h0 a) hq.le,
        ENNReal.ofReal_sum_of_nonneg fun a _ ↦ h0 a]
      exact Points.rpow_sum_le _ _ hq (by linarith only [hq, hq1])
    · have hcont : Continuous fun B : Mat d ↦ vecNormSq (matVecMul B (S₀ a)) := by
        unfold vecNormSq vecDot matVecMul
        fun_prop
      exact ((hcont.measurable.comp_aemeasurable (H₃ γ hγ (g34.trans (min_le_left _ _)) M hM hR 0 _ y
        ((TwoLevel.chainA_cube_subset _ (by omega)).trans (hsub y hy)))).ennreal_ofReal).pow_const _
    · refine mul_le_mul' le_rfl (hKZ.trans ?_)
      rw [mul_assoc 2 C, mul_assoc 2]
      exact le_mul_of_one_le_left zero_le one_le_two
  · -- the increments
    simp only [incrSum_eq]
    refine (lintegral_average_le hcard (Y := Y (2 - (N : ℤ))) (Z := Z) (K := 2 * K) (fun y hy a ↦ ?_) ht0 ht1
      (fun y hy a ↦ ?_) (hsum _ (Or.inr rfl))).trans ?_
    · exact (H₄ γ M hγ (g34.trans (min_le_right _ _)) hM hR (S₀ a) _ _).const_mul _
    · refine (lintegral_mono fun ω ↦ increment_le (S₀ a) ω _ _ hq hq1.le).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, mul_assoc 2 K]
      exact mul_le_mul' le_rfl ((hcell y hy a).2.trans (mul_le_mul' le_rfl (hY _ _ _)))
    · refine mul_le_mul' le_rfl ?_
      rw [mul_assoc 2 K, mul_assoc 2 C, mul_assoc 2 (C * _)]
      exact mul_le_mul' le_rfl hKZ

end ScalarMultifractal.Thin.Rates
