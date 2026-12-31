module

public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.leftBrownian
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import MatrixChaos.Brownian.Api.Symmetries
import MatrixChaos.Brownian.Law.Drivers
import MatrixChaos.Brownian.Law.Transpose
import MatrixChaos.Common.Euler.Defs.Product
import MatrixChaos.Frozen.leftBrownian_spec

/-! Proof of `MatrixChaos.identDistrib_leftBrownian_brownianSL`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

omit [IsProbabilityMeasure P] in
private theorem brownian_neg {σS2 σΩ2 : ℝ} (hG : IsSlBrownian P G σS2 σΩ2) :
    IsSlBrownian P (fun t ω => -G t ω) σS2 σΩ2 := by
  have hg : IsGaussianProcess (E := Fin d → Fin d → ℝ) G P := hG.gaussian
  refine ⟨fun t => (hG.measurable t).neg, fun ω => (hG.continuous ω).neg,
    hG.zero.mono (fun ω hω => by rw [hω, neg_zero]),
    fun t ω => by rw [trace_neg, hG.traceless, neg_zero],
    ?_, hG.indepIncrements.neg, fun t => ?_⟩
  · refine (hg.smul (fun _ => (-1 : ℝ))).congr fun t => .of_forall fun ω => ?_
    change (-1 : ℝ) • G t ω = -G t ω
    exact neg_one_smul ℝ _
  · refine ⟨fun i j => ⟨((hG.cov t).1 i j).1.neg, ?_⟩, ?_⟩
    · simp only [Matrix.neg_apply, integral_neg, ((hG.cov t).1 i j).2, neg_zero]
    · funext i j k l
      change (∫ ω, (-G t ω) i j * (-G t ω) k l ∂P) = _
      simp only [Matrix.neg_apply, neg_mul_neg]
      exact congrFun (congrFun (congrFun (congrFun (hG.cov t).2 i) j) k) l

omit [IsProbabilityMeasure P] in
private theorem exists_brownian_scaledEuler {σS2 σΩ2 : ℝ} (hG : IsSlBrownian P G σS2 σΩ2)
    (β : ℝ) :
    ∃ B, IsSlBrownian P B σS2 σΩ2 ∧ ∀ t N,
      eulerProduct B β t N = eulerProduct G 1 (Real.toNNReal (β ^ 2) * t) N := by
  by_cases hzero : β = 0
  · subst β
    refine ⟨G, hG, fun t N => ?_⟩
    rw [eulerProduct_eq_eulerProd, eulerProduct_eq_eulerProd]
    funext ω
    have hz : eulerProd (fun _ _ : _ => (0 : Matrix (Fin d) (Fin d) ℝ))
        (uniformPartition t N) ω = 1 := by
      refine List.prod_eq_one fun M hM => ?_
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hM
      rw [sub_self, add_zero]
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), Real.toNNReal_zero, zero_mul,
      zero_smul, eulerProd_uniformPartition_zero] using hz
  let c := Real.toNNReal (β ^ 2)
  have hc : 0 < c := Real.toNNReal_pos.2 (sq_pos_of_ne_zero hzero)
  let a := (c : ℝ) ^ (-(1 / 2 : ℝ))
  have ha : a = (|β|)⁻¹ := by
    dsimp only [a, c]
    rw [Real.coe_toNNReal _ (sq_nonneg β), Real.rpow_neg (sq_nonneg β),
      ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
  let S : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ :=
    if 0 ≤ β then G else fun t ω => -G t ω
  have hS : IsSlBrownian P S σS2 σΩ2 := by
    dsimp only [S]
    split
    · exact hG
    · exact brownian_neg hG
  refine ⟨fun t ω => a • S (c * t) ω, hS.timeChange hc, fun t N => ?_⟩
  have hs (s : ℝ≥0) (ω : Ω) : β • (a • S s ω) = G s ω := by
    have hb : |β| * a = 1 := by rw [ha, mul_inv_cancel₀ (abs_ne_zero.mpr hzero)]
    dsimp only [S]
    by_cases h : 0 ≤ β
    · rw [ite_eq_left h, smul_smul, ← abs_of_nonneg h, hb, one_smul]
    · rw [ite_eq_right h, smul_smul, smul_neg, ← neg_smul, ← neg_mul,
        ← abs_of_neg (lt_of_not_ge h), hb, one_smul]
  funext ω
  unfold eulerProduct
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [meshIncrement, smul_sub, hs, one_smul]
  have ht (x : ℝ≥0) : c * (x * t / N) = x * (c * t) / N := by
    rw [← mul_div_assoc]
    congr 1
    ac_rfl
  rw [ht, ht]

/-- Proposition 2.5(iii), last sentence: if `𝖢 = Ĉ`, then `(𝐇_t)_t` has the law of
`(𝐅ᵗ_{β² t})_t` (finite-dimensional distributions, `𝐅` driven by any Brownian motion `G'` on
`sl(d)` with covariance `Ĉ`); in particular `𝐇_t` has the law of `𝐅_{β² t}`. -/
theorem identDistrib_leftBrownian_brownianSL (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    (β : ℝ) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G' : ℝ≥0 → Ω' → Matrix (Fin d) (Fin d) ℝ} (hG' : IsSlBrownian P' G' (1 / 2) (1 / 2)) :
    (∀ {n : ℕ} (t : Fin n → ℝ≥0),
      IdentDistrib (fun ω i => leftBrownian hG β (t i) ω)
        (fun ω' i => (brownianSL hG' (Real.toNNReal (β ^ 2) * t i) ω')ᵀ) P P') ∧
    ∀ t : ℝ≥0,
      IdentDistrib (leftBrownian hG β t) (brownianSL hG' (Real.toNNReal (β ^ 2) * t)) P P' := by
  let hGt := hG'.transpose hd
  obtain ⟨B, hB, hprod⟩ := exists_brownian_scaledEuler hGt β
  have he (s : ℝ≥0) : leftBrownian hB β s =
      leftBrownian hGt 1 (Real.toNNReal (β ^ 2) * s) :=
    (leftBrownian_spec hGt 1 _).2 _ (by
      simpa only [← hprod] using (leftBrownian_spec hB β s).1)
  have hfamily {n : ℕ} (t : Fin n → ℝ≥0) :
      IdentDistrib (fun ω i => leftBrownian hG β (t i) ω)
        (fun ω' i => (brownianSL hG' (Real.toNNReal (β ^ 2) * t i) ω')ᵀ) P P' := by
    have hl := hG.identDistrib_leftBrownian_fdd hB β t
    refine hl.trans (IdentDistrib.of_ae_eq hl.aemeasurable_snd ?_)
    filter_upwards [ae_all_iff.2 (fun i => (hG'.transpose_brownianSL_ae_eq hGt (Real.toNNReal (β ^ 2) * t i)).symm)]
      with ω hω
    exact funext fun i => by rw [he, hω i]
  refine ⟨fun t => hfamily t, fun t => ?_⟩
  exact ((hfamily (fun _ : Fin 1 => t)).comp (measurable_pi_apply (0 : Fin 1))).trans
    (hG'.identDistrib_transpose_brownianSL_apply hd (Real.toNNReal (β ^ 2) * t))

end MatrixChaos.Provider
