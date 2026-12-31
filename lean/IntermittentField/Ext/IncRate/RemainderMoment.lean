module

public import IntermittentField.Ext.IncRate.BlockMain
public import AnomalousScaling.Frozen.Defs.AlmostMonotone
public import AnomalousScaling.Frozen.Defs.residueScale
public import AnomalousScaling.Frozen.Defs.parentCell
import IntermittentField.Ext.IncRate.Weighted
import IntermittentField.Exponents.Oscillation.Limit
import AnomalousScaling.Ext.Range.Block
import AnomalousScaling.Fresh.Vector.Moments
import AnomalousScaling.Frozen.coarse_slope_mean
import AnomalousScaling.Frozen.second_order
import AnomalousScaling.Proof.Recurrence.BlockMeasurable
import AnomalousScaling.Proof.Recurrence.Observations
import AnomalousScaling.Proof.Recurrence.MajorantS
import AnomalousScaling.Proof.Recurrence.Parameters

/-!
# Weighted remainder in a viscous block

The two estimates of AZ Theorem 3.14 act on the cell law in the
weighted (L^2) argument of *The intermittent field*, 08-exponents.tex:416–420.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Block AnomalousScaling.Proof
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ} {n L' L m : ℤ}

/-- The total weighted mass is the viscous structure function at the grandchild scale. -/
theorem incrate_grand_mass (M : ABKModel d) {γ cstar : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 256)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M)
    {e v : Vec d} (he : vecNorm e = 1) (hv : vecNorm v = 1) {p : ℝ} (hp : 2 ≤ p)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (hS : let _ := neZero_of_model M; structureFunction M n e v p L' < ⊤) :
    let _ := neZero_of_model M
    (∫⁻ ω, ENNReal.ofReal (pairCellAvg fun _ y ↦
      vecNorm (obsGrand M hs v y ω) ^ p) ∂M.P.toMeasure) = structureFunction M n e v p L' := by
  classical
  let : NeZero d := neZero_of_model M
  let I := pairIndex d n L' L m
  let : Fintype I := @Fintype.ofFinite I (finite_pairIndex d n L' L m)
  let : Nonempty I := recurrence_nonempty_pairIndex d n L' L m
  have H := recurrence_grand_moments M hγ hcstar hM hR he hv hp hs hS
  have hI := fun (i : I) y ↦ (H i).1 y
  let f (ω : ℤ → ShellField d) (i : I) (y : pairCells d n L' i.1) :=
    vecNorm (obsGrand M hs v y ω) ^ p
  have hn : ∀ᵐ ω ∂M.P.toMeasure, 0 ≤ pairCellAvg (f ω) := .of_forall fun ω ↦ by
    refine le_trans (le_of_eq ?_) (recurrence_pairCellAvg_mono fun i y ↦
      Real.rpow_nonneg (vecNorm_nonneg _) _)
    simp [pairCellAvg]
  change (∫⁻ ω, ENNReal.ofReal (pairCellAvg (f ω)) ∂M.P.toMeasure) = _
  rw [← ofReal_integral_eq_lintegral_ofReal (recurrence_integrable_pairCellAvg hI) hn,
    recurrence_integral_pairCellAvg_sections hI, pairCellAvg_eq_pairAvg]
  simp only [H, finsum_eq_sum_of_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Nat.card_eq_fintype_card]
  rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.ofReal_toReal hS.ne]

private theorem incrate_projected_remainder_pointwise (M : ABKModel d)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) {e : Vec d} (he : vecNorm e = 1) (v : Vec d)
    (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) (ω : ℤ → ShellField d) :
    |vecDot (obsGrand M hs v y ω) (matVecMul (laggedFactor M hs i ω) e) -
      vecDot v (matVecMul (parentCell M hs y ω) e)| ≤
        (vecNorm (obsRemV M hs v y ω) + matrixOperatorNorm (coarseSlope M hs i ω) *
          vecNorm (obsGrand M hs v y ω)) + vecNorm (obsRemW M hs v y ω) := by
  let Q := grandCell M hs y ω
  let P := laggedFactor M hs i ω
  let V := remainderV M hs y ω
  let W := remainderW M hs y ω
  let S := coarseSlope M hs i ω
  let D := parentCell M hs y ω
  have hD : D = Q * P + (V + Q * S) + W := by
    dsimp only [D, Q, P, V, W, S, remainderV, remainderW]
    abel
  let ℓ (A : Mat d) := vecDot v (matVecMul A e)
  have hadd (A B : Mat d) : ℓ (A + B) = ℓ A + ℓ B := by
    change dotProduct v ((A + B).mulVec e) = _
    rw [Matrix.add_mulVec, dotProduct_add]
    rfl
  have hcomp (A B : Mat d) :
      ℓ (A * B) = vecDot (matVecMul (matTranspose A) v) (matVecMul B e) := by
    dsimp only [ℓ]
    rw [← matVecMul_mul, vecDot_comm (matVecMul (matTranspose A) v),
      vecDot_matVecMul_transpose, vecDot_comm v]
  have hnorm (A : Mat d) : |ℓ A| ≤ vecNorm (matVecMul (matTranspose A) v) := by
    dsimp only [ℓ]
    rw [vecDot_comm, ← vecDot_matVecMul_transpose, vecDot_comm]
    simpa only [he, mul_one] using abs_vecDot_le_vecNorm_mul_vecNorm (matVecMul (matTranspose A) v) e
  have hS : |ℓ (Q * S)| ≤ matrixOperatorNorm S * vecNorm (matVecMul (matTranspose Q) v) := by
    rw [hcomp]
    calc
      _ ≤ vecNorm (matVecMul (matTranspose Q) v) * vecNorm (matVecMul S e) :=
        abs_vecDot_le_vecNorm_mul_vecNorm _ _
      _ ≤ _ := by
        rw [mul_comm (matrixOperatorNorm S)]
        exact mul_le_mul_of_nonneg_left (by
          simpa only [he, mul_one] using vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm S e)
          (vecNorm_nonneg _)
  change |vecDot (matVecMul (matTranspose Q) v) (matVecMul P e) - ℓ D| ≤ _
  rw [← hcomp, hD, hadd, hadd, hadd, show ℓ (Q * P) - (ℓ (Q * P) + (ℓ V + ℓ (Q * S)) + ℓ W) =
    -((ℓ V + ℓ (Q * S)) + ℓ W) by ring, abs_neg]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hnorm V) hS)) (hnorm W))

/-- The weighted square of the projected remainder is at most (6 C^2gamma)
times the grandchild structure function. -/
theorem incrate_block_remainder (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e v : Vec d), vecNorm e = 1 → vecNorm v = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
    AlmostMonotone M n e v p κ r 2 (b - 1) →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
      L = residueScale n (blockLength κ M.gamma) r (b - 1) →
      L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
    ∀ hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m,
      let _ := neZero_of_model M
      (∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦
        vecNorm (obsGrand M hs v y ω) ^ (p - 2) *
          (vecDot (obsGrand M hs v y ω) (matVecMul (laggedFactor M hs i ω) e) -
            vecDot v (matVecMul (parentCell M hs y ω) e)) ^ 2) ∂M.P.toMeasure) ≤
        ENNReal.ofReal (6 * C ^ 2 * γ) * structureFunction M n e v p L' := by
  obtain ⟨Jₛ, HS⟩ := second_order d hd cstar hcstar κ hκ
  obtain ⟨Jₘ, HM⟩ := coarse_slope_mean d hd cstar hcstar κ hκ
  refine ⟨max Jₛ Jₘ, fun J j J₀ hJ hj hJ₀ ↦ ?_⟩
  obtain ⟨C, c₀, hC, hc₀, hc₁, H⟩ := HS J j J₀ ((le_max_left _ _).trans hJ) hj hJ₀
  obtain ⟨_, γₘ, hγₘ, HM⟩ := HM J j J₀ ((le_max_right _ _).trans hJ) hj hJ₀
  refine ⟨C, c₀, hC, hc₀, hc₁, fun c hc hcc ↦ ?_⟩
  obtain ⟨γₛ, hγₛ, hγₛmax, H⟩ := H c hc hcc
  refine ⟨min γₛ γₘ, lt_min hγₛ hγₘ, (min_le_left _ _).trans hγₛmax, ?_⟩
  intro γ p hr M hM hR n e v he hv r b hb hAM m L L' hm hL hL' hs
  have hγ := hr.1
  have hp := hr.2.2.1
  have hr' : (γ, p) ∈ admissibleRange κ c γₛ :=
    ⟨hγ, hr.2.1.trans (min_le_left _ _), hp, hr.2.2.2⟩
  have hγmax := hr'.2.1.trans hγₛmax
  let : NeZero d := neZero_of_model M
  let : TopologicalSpace.PseudoMetrizableSpace (Mat d) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let : MeasurableSpace.CountablyGenerated (Mat d) :=
    inferInstanceAs (MeasurableSpace.CountablyGenerated (Fin d → Fin d → ℝ))
  have hSlope := (HM γ hγ (hr.2.1.trans (min_le_right _ _)) hγmax M hM hR
    n r b hb m L L' hm hL hL' hs).1
  obtain ⟨hV, hW⟩ := H γ p hr' M hM hR n e v he hv r b hb hAM m L L' hm hL hL' hs
  obtain ⟨_, _, _, _, hpγ, _⟩ := recurrence_blockLength_range hκ.1 hc (hcc.trans hc₁) hγₛmax hr'
  have hS := (recurrence_almostMonotone_bounds M r (show j + 1 ≤ b by omega) hAM hL hL').2.1
  have hMass := incrate_grand_mass M ⟨hγ, hγmax⟩ hcstar hM hR he hv hp hs hS
  let I := pairIndex d n L' L m
  let ι := Σ i : I, pairCells d n L' i.1
  let Ω := ℤ → ShellField d
  let : Fintype ι := @Fintype.ofFinite ι (finite_pairCellSigma d n L' L m)
  let μ : Measure (Ω × ι) := recurrenceCellLaw M.P.toMeasure
  let U (z : Ω × ι) := vecNorm (obsGrand M hs v z.2.2 z.1)
  let T (z : Ω × ι) := vecNorm (obsRemV M hs v z.2.2 z.1) +
    matrixOperatorNorm (coarseSlope M hs z.2.1 z.1) * U z
  let W (z : Ω × ι) := vecNorm (obsRemW M hs v z.2.2 z.1)
  let E (z : Ω × ι) := vecDot (obsGrand M hs v z.2.2 z.1)
    (matVecMul (laggedFactor M hs z.2.1 z.1) e) - vecDot v (matVecMul (parentCell M hs z.2.2 z.1) e)
  let S := structureFunction M n e v p L'
  have hU₀ (z : Ω × ι) : 0 ≤ U z := vecNorm_nonneg _
  have hT₀ (z : Ω × ι) : 0 ≤ T z :=
    add_nonneg (vecNorm_nonneg _) (mul_nonneg (matrixOperatorNorm_nonneg _) (hU₀ z))
  have hW₀ (z : Ω × ι) : 0 ≤ W z := vecNorm_nonneg _
  have hP (i : I) := recurrence_aemeasurable_sigmaIoc (block_factors_indep_past M hs i).2.1
  have hB (i : I) := recurrence_aemeasurable_sigmaIoc (block_factors_indep_past M hs i).1
  have hη (iy : ι) : AEMeasurable (obsGrand M hs v iy.2) M.P.toMeasure :=
    recurrence_aemeasurable_transposeMul (recurrence_measurable_grandCell M hs iy.2).aemeasurable aemeasurable_const
  have hnorm : Measurable (vecNorm : Vec d → ℝ) :=
    Fresh.Vector.continuous_euclideanVecNorm.measurable
  have hUm (iy : ι) : AEMeasurable (fun ω ↦ U (ω, iy)) M.P.toMeasure := hnorm.comp_aemeasurable (hη iy)
  have hTm (iy : ι) : AEMeasurable (fun ω ↦ T (ω, iy)) M.P.toMeasure :=
    (hnorm.comp_aemeasurable (recurrence_aemeasurable_obsRemV M hs v iy.1 iy.2 (hB iy.1) (hP iy.1))).add
      ((ShellField.continuous_matrixOperatorNorm.measurable.comp_aemeasurable
        (hSlope iy.1).aemeasurable).mul (hUm iy))
  have hWm (iy : ι) : AEMeasurable (fun ω ↦ W (ω, iy)) M.P.toMeasure :=
    hnorm.comp_aemeasurable (recurrence_aemeasurable_obsRemW M hs v iy.1 iy.2 (hB iy.1) (hSlope iy.1).aemeasurable)
  have hEm (iy : ι) : AEMeasurable (fun ω ↦ E (ω, iy)) M.P.toMeasure := by
    have H : Continuous (fun z : Vec d × Mat d ↦ vecDot z.1 (matVecMul z.2 e)) := by
      unfold vecDot matVecMul
      fun_prop
    exact (H.measurable.comp_aemeasurable ((hη iy).prodMk (hP iy.1))).sub
      ((exosc_continuous_vecDot_mulVec v e).measurable.comp_aemeasurable
        (recurrence_measurable_parentCell M hs iy.2).aemeasurable)
  have hUp := recurrence_lintegral_pairCellAvg (μ := M.P.toMeasure)
    (f := fun z ↦ U z ^ p) (fun iy ↦ (hUm iy).pow_const _) (fun z ↦ Real.rpow_nonneg (hU₀ z) p)
  rw [hMass] at hUp
  have hT₂ : (∫⁻ z, ENNReal.ofReal (U z ^ (p - 2) * T z ^ 2) ∂μ) ≤
      ENNReal.ofReal ((C * Real.sqrt (2 * γ)) ^ 2) * S := by
    rw [← recurrence_lintegral_pairCellAvg (fun iy ↦ ((hUm iy).pow_const _).mul ((hTm iy).pow_const _))
      (fun z ↦ mul_nonneg (Real.rpow_nonneg (hU₀ z) _) (sq_nonneg (T z)))]
    calc
      _ ≤ ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun (i : I) (y : pairCells d n L' i.1) ↦
          Real.exp (2 * p * matrixOperatorNorm (laggedFactor M hs i ω - 1)) *
            U (ω, ⟨i, y⟩) ^ (p - 2) * T (ω, ⟨i, y⟩) ^ 2) ∂M.P.toMeasure := by
        refine lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (recurrence_pairCellAvg_mono fun i y ↦ ?_)
        have hExp : 1 ≤ Real.exp (2 * p * matrixOperatorNorm (laggedFactor M hs i ω - 1)) :=
          Real.one_le_exp_iff.2 (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (matrixOperatorNorm_nonneg _))
        rw [mul_assoc]
        exact le_mul_of_one_le_left
          (mul_nonneg (Real.rpow_nonneg (hU₀ _) _) (sq_nonneg _)) hExp
      _ ≤ _ := by simpa only [Real.rpow_two] using hV 2 le_rfl hp
  have hWp : (∫⁻ z, ENNReal.ofReal (|W z| ^ p) ∂μ) ≤ ENNReal.ofReal ((C * p * γ) ^ p) * S := by
    simp_rw [abs_of_nonneg (hW₀ _)]
    rwa [← recurrence_lintegral_pairCellAvg (fun iy ↦ (hWm iy).pow_const _)
      (fun z ↦ Real.rpow_nonneg (hW₀ z) p)]
  have hW₂ := incrate_holder_weighted hp (recurrence_aemeasurable_prod hUm)
    (recurrence_aemeasurable_prod hWm) hU₀
  rw [← hUp] at hW₂
  have hW₂' : (∫⁻ z, ENNReal.ofReal (U z ^ (p - 2) * W z ^ 2) ∂μ) ≤ ENNReal.ofReal ((C * p * γ) ^ 2) * S := by
    have hp₀ : 0 < p := by linarith
    have hS₀ := (hAM (b - 1 - j) (b - 1) (Nat.sub_le ..) le_rfl).1
    have hSb : 0 < S := by
      simpa only [S, hL', residueScale, Int.natCast_sub (show 1 ≤ b by omega),
        Int.natCast_sub (show j ≤ b - 1 by omega), Nat.cast_one] using hS₀
    calc
      _ ≤ S ^ (1 - 2 / p) * (ENNReal.ofReal ((C * p * γ) ^ p) * S) ^ (2 / p) :=
        hW₂.trans (mul_le_mul_right (ENNReal.rpow_le_rpow hWp (by positivity)) _)
      _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), mul_left_comm,
          ← ENNReal.rpow_add _ _ hSb.ne' hS.ne, sub_add_cancel, ENNReal.rpow_one,
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity),
          ← Real.rpow_mul (by positivity), show p * (2 / p) = 2 by field_simp, Real.rpow_two]
  have hE₂ : (∫⁻ z, ENNReal.ofReal (U z ^ (p - 2) * E z ^ 2) ∂μ) ≤
      2 * (ENNReal.ofReal ((C * Real.sqrt (2 * γ)) ^ 2) * S + ENNReal.ofReal ((C * p * γ) ^ 2) * S) := by
    have hV₂m : AEMeasurable (fun z ↦ ENNReal.ofReal (U z ^ (p - 2) * T z ^ 2)) μ :=
      (((recurrence_aemeasurable_prod hUm).pow_const _).mul
        ((recurrence_aemeasurable_prod hTm).pow_const _)).ennreal_ofReal
    have hW₂m : AEMeasurable (fun z ↦ ENNReal.ofReal (U z ^ (p - 2) * W z ^ 2)) μ :=
      (((recurrence_aemeasurable_prod hUm).pow_const _).mul
        ((recurrence_aemeasurable_prod hWm).pow_const _)).ennreal_ofReal
    calc
      _ ≤ ∫⁻ z, 2 * (ENNReal.ofReal (U z ^ (p - 2) * T z ^ 2) +
                       ENNReal.ofReal (U z ^ (p - 2) * W z ^ 2)) ∂μ := by
        refine lintegral_mono fun z ↦ ?_
        have hwt := Real.rpow_nonneg (hU₀ z) (p - 2)
        rw [← ENNReal.ofReal_add (mul_nonneg hwt (sq_nonneg _)) (mul_nonneg hwt (sq_nonneg _)),
          ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        apply ENNReal.ofReal_le_ofReal
        rw [← mul_add, mul_left_comm]
        apply mul_le_mul_of_nonneg_left _ hwt
        have h := incrate_projected_remainder_pointwise M hs he v z.2.1 z.2.2 z.1
        exact (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2 :
          E z ^ 2 ≤ (T z + W z) ^ 2).trans (by nlinarith [sq_nonneg (T z - W z)])
      _ ≤ _ := by
        rw [lintegral_const_mul'' (f := fun z ↦ ENNReal.ofReal (U z ^ (p - 2) * T z ^ 2) +
          ENNReal.ofReal (U z ^ (p - 2) * W z ^ 2)) _ (hV₂m.add hW₂m),
          lintegral_add_left' hV₂m]
        exact mul_le_mul_right (add_le_add hT₂ hW₂') _
  rw [recurrence_lintegral_pairCellAvg
    (fun iy ↦ ((hUm iy).pow_const _).mul ((hEm iy).pow_const _))
    (fun z ↦ mul_nonneg (Real.rpow_nonneg (hU₀ z) _) (sq_nonneg (E z)))]
  refine hE₂.trans ?_
  have hC₀ : 0 ≤ C := by linarith
  have hγp : p * γ ≤ Real.sqrt γ := calc
    _ = (p * Real.sqrt γ) * Real.sqrt γ := by rw [mul_assoc, Real.mul_self_sqrt hγ.le]
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hpγ (Real.sqrt_nonneg _)
  have hcp : (C * p * γ) ^ 2 ≤ C ^ 2 * γ := calc
    _ ≤ (C * Real.sqrt γ) ^ 2 := by
      rw [mul_assoc]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hγp hC₀) 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt hγ.le]
  rw [mul_pow, Real.sq_sqrt (by positivity), ← add_mul, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  rw [← ENNReal.ofReal_add (by positivity) (sq_nonneg _), ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end IntermittentField
