module

public import IntermittentField.Frozen.Defs.structureFn
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.meanFactor
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Frozen.fixed_p_growth
import AnomalousScaling.Frozen.inner_smallest_scale
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.Weighted.Defs.Window
import IntermittentField.Equipartition.ColumnMean
import IntermittentField.Frozen.integral_cubeMatrix_eq_meanFactor
import IntermittentField.Frozen.structureFn_eq_structureFunction
import IntermittentField.Genealogy.Descent.Average
import QuenchedIntermittency.Window.Lower.Main.Local

/-! # The cell matrices at order two

Section 11, Step 8.4 (`12-order.tex:507`), the numbers `e_k`: the mean over the cells `Q` of scale
`k` of the inner cube of `□_m` of `|𝔹_Q ζ - ζ|²` is `𝒮_2(m;k) - 2 (1 + β) + 1` with `|β| ≤ C √γ`,
and `𝒮_2(m;k) ≤ exp (C √γ + C γ (m - k))` if the molecular ratio at `k + 2` is at most `1 / h`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency.OrderLocalWindow

/-- The growth of the structure function of order two from scales above the molecular scale. -/
theorem structureFn_two_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d,
      IsShellModel M γ cstar → IsRotationInvariant M → ∀ (k m : ℤ) (hm : k + 2 ≤ m),
      molecularRatio M.nu γ cstar (k + 2) ≤ 1 / blockLength κ γ →
      ∀ e : Vec d, vecNorm e = 1 →
        structureFn M e 2 m k hm ≤ ENNReal.ofReal (Real.exp (C * Real.sqrt γ + C * (γ * (m - k)))) := by
  obtain ⟨c, hc, -, H⟩ := fixed_p_growth d hd cstar hcstar κ hκ
  obtain ⟨C₁, γ₁, hC₁, hγ₁, hγ₁', H⟩ := H 1 zero_le_one
  obtain ⟨γ₂, C₂, hγ₂, -, hC₂, H₂⟩ := (inner_smallest_scale d hd cstar hcstar).2
  obtain ⟨δ', hδ', hδ'1, Hδ'⟩ := Range.exists_block_length_threshold hκ.1 1 zero_lt_one 1
    (show 0 < (c / 2) ^ 2 by positivity)
  refine ⟨2 * C₁ + 2 * C₂ + 4, min γ₁ (min γ₂ (min δ' (1 / 4))), by linarith only [hC₁, hC₂],
    lt_min hγ₁ (lt_min hγ₂ (lt_min hδ' (by norm_num))), ?_⟩
  intro γ hγ hle M hM hR k m hm hmol e he
  simp only [le_min_iff] at hle
  have hhcast : ((blockLength κ γ).toNat : ℤ) = blockLength κ γ := Int.toNat_of_nonneg
    (Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _)))
  have hhreal : ((blockLength κ γ).toNat : ℝ) = (blockLength κ γ : ℝ) := by exact_mod_cast hhcast
  obtain ⟨hh, hγh⟩ := Hδ' γ hγ hle.2.2.1 _ hhcast
  rw [hhreal] at hh hγh
  simp only [Real.rpow_one] at hγh
  set h : ℝ := (blockLength κ γ : ℝ)
  have hh0 : 0 < h := zero_lt_one.trans_le hh
  have hsq2 : (2 : ℝ) ≤ c * (γ * h) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
      le_div_iff₀ (Real.sqrt_pos.2 (by positivity)), mul_comm, ← le_div_iff₀ two_pos]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    linarith only [hγh, mul_comm h γ]
  have hsq2' : (2 : ℝ) ≤ γ ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hγ.le, ← Real.sqrt_eq_rpow, ← one_div, le_div_iff₀ (Real.sqrt_pos.2 hγ)]
    have := (Real.sqrt_le_sqrt hle.2.2.2).trans_eq
      (show Real.sqrt (1 / 4) = 1 / 2 by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num))
    linarith only [this]
  have he0 : e ≠ 0 := by
    rintro rfl
    simp [vecNorm] at he
  obtain ⟨hpos, hfin, hgrow⟩ := H γ hγ hle.1 2 le_rfl hsq2 M hM hR k hmol e e he he0 m hm
  obtain ⟨hpos₀, hfin₀, hstart⟩ := ((H₂ γ hγ hle.2.1 M hM hR).2 k e e he he).2 2 le_rfl hsq2'
  have hbridge := structureFn_eq_structureFunction d hd cstar hcstar γ ⟨hγ, hle.1.trans hγ₁'⟩ M hM hR
    k e e he he 2 le_rfl m hm
  have hA : growthExponent d 2 = 1 := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    unfold growthExponent
    field_simp
    ring
  rw [hA, mul_one, mul_one, Real.log_div (ENNReal.toReal_pos hpos.ne' hfin.ne).ne'
    (ENNReal.toReal_pos hpos₀.ne' hfin₀.ne).ne'] at hgrow
  rw [hbridge, ← ENNReal.ofReal_toReal hfin.ne]
  refine ENNReal.ofReal_le_ofReal
    ((Real.log_le_iff_le_exp (ENNReal.toReal_pos hpos.ne' hfin.ne)).1 ?_)
  have hmk : (0 : ℝ) ≤ (m : ℝ) - (k + 2) := by
    rw [sub_nonneg]
    exact_mod_cast hm
  have hx : 0 ≤ γ * ((m : ℝ) - (k + 2)) := mul_nonneg hγ.le hmk
  have hlog3 : Real.log 3 ≤ 2 := by
    refine (Real.log_le_sub_one_of_pos three_pos).trans (by norm_num)
  have h1 := (abs_le.1 hgrow).2
  have h2 := (abs_le.1 hstart).2
  have h3 : C₁ / h * γ * ((m : ℝ) - (k + 2)) ≤ C₁ * (γ * ((m : ℝ) - (k + 2))) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (div_le_self (zero_le_one.trans hC₁) hh) hx
  have h4 : Real.log 3 * γ * ((m : ℝ) - (k + 2)) ≤ 2 * (γ * ((m : ℝ) - (k + 2))) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hlog3 hx
  have h5 : γ * ((m : ℝ) - (k + 2)) ≤ γ * ((m : ℝ) - k) :=
    mul_le_mul_of_nonneg_left (by linarith only []) hγ.le
  have h6 := mul_le_mul_of_nonneg_left h5 (zero_le_one.trans hC₁)
  have h7 : 0 ≤ C₂ * (γ * ((m : ℝ) - k)) :=
    mul_nonneg (zero_le_one.trans hC₂) (hx.trans h5)
  have h8 : 0 ≤ C₁ * (γ * ((m : ℝ) - k)) :=
    mul_nonneg (zero_le_one.trans hC₁) (hx.trans h5)
  have h9 := hx.trans h5
  have h10 := Real.sqrt_nonneg γ
  linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

variable {d : ℕ}

/-- The square of the distance to a unit vector. -/
private theorem vecNorm_sub_sq {ζ : Vec d} (hζ : vecNorm ζ = 1) (v : Vec d) :
    vecNorm (v - ζ) ^ 2 = vecNorm v ^ 2 - 2 * vecDot ζ v + 1 := by
  have h1 : vecNormSq ζ = 1 := by rw [← vecNorm_sq_eq_vecNormSq, hζ, one_pow]
  rw [vecNorm_sq_eq_vecNormSq, vecNorm_sq_eq_vecNormSq]
  simp only [vecNormSq, vecDot, Pi.sub_apply] at h1 ⊢
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← h1, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The average over the cells of the deviations of the cell matrices from the identity, in a unit
direction, in terms of the average of the squares and the matrix of the inner cube. -/
private theorem cellAvg_deviation [NeZero d] (M : ABKModel d) {k m : ℤ} (hm : k + 2 ≤ m)
    {ζ : Vec d} (hζ : vecNorm ζ = 1) (ω : ℤ → ShellField d) :
    (cellAvg (cellIndex d k (m - 2)) fun y ↦
      vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt k y) k) ω) ζ - ζ) ^ 2) =
      (cellAvg (cellIndex d k (m - 2)) fun y ↦
        vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt k y) k) ω) ζ) ^ 2) -
      2 * vecDot ζ (matVecMul (cubeMatrix M.nu_pos m 0 (cube 0 (m - 2)) ω) ζ) + 1 := by
  classical
  have hk : k ≤ m - 2 := by omega
  obtain ⟨u, -, -, hu⟩ := Window.qiwinlowB_affine_readout M ω 0 m ζ
  have hsub : cube (0 : Vec d) (m - 2) ⊆ cube 0 m := TwoLevel.chainA_cube_subset 0 (by omega)
  have hfin := finite_cellIndex d k (m - 2)
  have := hfin.to_subtype
  have := Fintype.ofFinite (cellIndex d k (m - 2))
  have hcell (y : cellIndex d k (m - 2)) : cube (latticePt k y.1) k ⊆ cube 0 (m - 2) := by
    have h := (cube_cellPartition hk (0 : Vec d)).2.1 y.1 y.2
    rwa [zero_add] at h
  have hint (i : Fin d) : IntegrableOn (fun x ↦ u.grad x i) (cube (0 : Vec d) (m - 2)) := by
    have : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) m)) :=
      isFiniteMeasure_restrict.2 (cube_isDomain (0 : Vec d) m).2.1.measure_lt_top.ne
    exact ((u.grad_memL2 i).integrable one_le_two).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hdot (Q : Set (Vec d)) (hQ : Q ⊆ cube 0 (m - 2)) :
      vecDot ζ (volumeAverageVec Q u.grad) = volumeAverage Q fun x ↦ vecDot (u.grad x) ζ := by
    rw [vecDot_comm]
    exact (volumeAverage_vecDot_right u.grad ζ (fun i ↦ (hint i).mono_set hQ)).symm
  have havg := volumeAverage_cube_eq_cellAvg hk (0 : Vec d) (f := fun x ↦ vecDot (u.grad x) ζ)
    (by
      simp only [vecDot]
      exact integrable_finsetSum _ fun i _ ↦ (hint i).mul_const _)
  have hcard : (Nat.card (cellIndex d k (m - 2)) : ℝ) ≠ 0 := by
    have : Nonempty (cellIndex d k (m - 2)) := by
      by_contra h
      rw [not_nonempty_iff] at h
      have h0 := volumeAverage_cube_eq_cellAvg hk (0 : Vec d) (f := fun _ ↦ (1 : ℝ))
        (integrableOn_const (cube_isDomain (0 : Vec d) (m - 2)).2.1.measure_lt_top.ne)
      simp only [cellAvg, finsum_of_isEmpty, zero_div] at h0
      have hv : volume (cube (0 : Vec d) (m - 2)) ≠ 0 :=
        ((cube_isDomain (0 : Vec d) (m - 2)).1.measure_pos volume
          (cube_isDomain (0 : Vec d) (m - 2)).2.2).ne'
      have hv' : volume (cube (0 : Vec d) (m - 2)) ≠ ⊤ :=
        (cube_isDomain (0 : Vec d) (m - 2)).2.1.measure_lt_top.ne
      rw [volumeAverage_const (ENNReal.toReal_ne_zero.2 ⟨hv, hv'⟩)] at h0
      exact one_ne_zero h0
    exact Nat.cast_ne_zero.2 Nat.card_pos.ne'
  simp only [zero_add] at havg
  rw [hu _ hsub (cube_isDomain _ _), hdot _ subset_rfl, havg]
  have hy (y : cellIndex d k (m - 2)) :
      vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt k y.1) k) ω) ζ - ζ) ^ 2 =
      vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt k y.1) k) ω) ζ) ^ 2 -
        2 * volumeAverage (cube (latticePt k y.1) k) (fun x ↦ vecDot (u.grad x) ζ) + 1 := by
    rw [vecNorm_sub_sq hζ, hu _ ((hcell y).trans hsub) (cube_isDomain _ _), hdot _ (hcell y)]
  simp only [cellAvg, finsum_eq_sum_of_fintype, hy]
  change _ = _ - 2 * ((∑ y : cellIndex d k (m - 2),
    volumeAverage (cube (latticePt k y.1) k) fun x ↦ vecDot (u.grad x) ζ) / _) + 1
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_one, add_div, sub_div,
    div_self hcard, mul_div_assoc]

open scoped Matrix.Norms.Elementwise in
/-- The mean deviation of the cell matrices of scale `k` from the identity, at order two. -/
theorem lintegral_deviation_le (hd : 2 ≤ d) {cstar γ : ℝ} (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (M : ABKModel d) (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M) {k m : ℤ}
    (hm : k + 2 ≤ m) {ζ : Vec d} (hζ : vecNorm ζ = 1) {X : ℝ} (hX : 0 ≤ X)
    (hS : structureFn M ζ 2 m k hm ≤ ENNReal.ofReal X) :
    haveI : NeZero d := ⟨by omega⟩
    (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d k (m - 2)) fun y ↦
      vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt k y) k) ω) ζ - ζ) ^ 2)
        ∂M.P.toMeasure) ≤ ENNReal.ofReal (X - 2 * meanFactor M m + 1) := by
  have : NeZero d := ⟨by omega⟩
  let S := cellIndex d k (m - 2)
  have hk : k ≤ m - 2 := by omega
  have hfin : S.Finite := finite_cellIndex d k (m - 2)
  let A (ω : ℤ → ShellField d) := cellAvg S fun y ↦
    vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt k y) k) ω) ζ) ^ 2
  let g (ω : ℤ → ShellField d) := vecDot ζ (matVecMul (cubeMatrix M.nu_pos m 0 (cube 0 (m - 2)) ω) ζ)
  have hA0 (ω) : 0 ≤ A ω := div_nonneg (finsum_nonneg fun _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
  have hsub : cube (0 : Vec d) (m - 2) ⊆ cube 0 m := TwoLevel.chainA_cube_subset 0 (by omega)
  have hcont : Continuous fun B : Mat d ↦ vecNorm (matVecMul B ζ) := by
    unfold vecNorm matVecMul
    fun_prop
  have hcell (y : S) : cube (latticePt k y.1) k ⊆ cube 0 m := by
    have h := (cube_cellPartition hk (0 : Vec d)).2.1 y.1 y.2
    rw [zero_add] at h
    exact h.trans hsub
  have hAm : AEMeasurable A M.P.toMeasure := gndesc_aemeasurable_cellAvg hfin fun y ↦
    (hcont.measurable.comp_aemeasurable (gndesc_aemeasurable_cubeMatrix M m 0
      (cube_isDomain _ _).1.measurableSet (hcell y))).pow_const 2
  have hAl : ∫⁻ ω, ENNReal.ofReal (A ω) ∂M.P.toMeasure ≤ ENNReal.ofReal X :=
    (equi_forward_second_moment hd hcstar M hM hR hm ζ hζ).trans_le hS
  have hAi : Integrable A M.P.toMeasure := ⟨hAm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall hA0)).2 (hAl.trans_lt ENNReal.ofReal_lt_top)⟩
  have hAint : ∫ ω, A ω ∂M.P.toMeasure ≤ X := by
    rw [← ofReal_integral_eq_lintegral_ofReal hAi (.of_forall hA0)] at hAl
    exact (ENNReal.ofReal_le_ofReal_iff hX).1 hAl
  obtain ⟨hBi, hB⟩ := integral_cubeMatrix_eq_meanFactor M m
  let L : Mat d →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun B ↦ vecDot ζ (matVecMul B ζ)
      map_add' := fun B B' ↦ by
        simp only [vecDot, matVecMul, Matrix.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
      map_smul' := fun c B ↦ by
        simp only [vecDot, matVecMul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring }
  have hgL : g = fun ω ↦ L (cubeMatrix M.nu_pos m 0 (cube 0 (m - 2)) ω) := rfl
  have hgi : Integrable g M.P.toMeasure := hgL ▸ L.integrable_comp hBi
  have hgint : ∫ ω, g ω ∂M.P.toMeasure = meanFactor M m := by
    change ∫ ω, L (cubeMatrix M.nu_pos m 0 (cube 0 (m - 2)) ω) ∂M.P.toMeasure = _
    refine (L.integral_comp_comm hBi).trans ?_
    rw [(hB (meanFactor M m)).2 rfl]
    change vecDot ζ (matVecMul (meanFactor M m • (1 : Mat d)) ζ) = _
    have h1 : vecNormSq ζ = 1 := by rw [← vecNorm_sq_eq_vecNormSq, hζ, one_pow]
    have h2 : matVecMul (meanFactor M m • (1 : Mat d)) ζ = meanFactor M m • ζ := by
      change Matrix.mulVec _ ζ = _
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [h2]
    have h3 : vecDot ζ (meanFactor M m • ζ) = meanFactor M m * vecNormSq ζ := by
      simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h3, h1, mul_one]
  have hD (ω : ℤ → ShellField d) : (cellAvg S fun y ↦
      vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt k y) k) ω) ζ - ζ) ^ 2) =
      A ω - 2 * g ω + 1 := cellAvg_deviation M hm hζ ω
  have hi : Integrable (fun ω ↦ A ω - 2 * g ω + 1) M.P.toMeasure :=
    (hAi.sub (hgi.const_mul 2)).add (integrable_const 1)
  simp only [S] at hD
  simp only [hD]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun ω ↦ by
    change 0 ≤ A ω - 2 * g ω + 1
    rw [← hD ω]
    exact div_nonneg (finsum_nonneg fun _ ↦ sq_nonneg _) (Nat.cast_nonneg _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : ∫ ω, (A ω - 2 * g ω + 1) ∂M.P.toMeasure = ∫ ω, (A ω - 2 * g ω) ∂M.P.toMeasure + 1 := by
    refine (integral_add (f := fun ω ↦ A ω - 2 * g ω) (hAi.sub (hgi.const_mul 2))
      (integrable_const 1)).trans ?_
    rw [integral_const, probReal_univ, one_smul]
  have e2 : ∫ ω, (A ω - 2 * g ω) ∂M.P.toMeasure = ∫ ω, A ω ∂M.P.toMeasure - 2 * meanFactor M m := by
    refine (integral_sub hAi (hgi.const_mul 2)).trans ?_
    rw [integral_const_mul, hgint]
  rw [e1, e2]
  linarith only [hAint]

end QuenchedIntermittency.OrderLocalWindow
