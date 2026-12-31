module

public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.sepChaos
public import MatrixChaos.Frozen.Defs.frobNorm
import MatrixChaos.Frozen.sepChaos_eq_leftBrownian
public import MatrixChaos.Frozen.Defs.SatisfiesK1
import MatrixChaos.Frozen.leftBrownian_spec
import MatrixChaos.Brownian.Moments.Dyadic
import MatrixChaos.Brownian.Indep.Restart
import MatrixChaos.Brownian.Api.Separable
import MatrixChaos.Common.Euler.Defs.Brownian
import MatrixChaos.Common.Euler.MomentsQ.SmallTime
import MatrixChaos.Common.Euler.MomentsQ.Product
import MatrixChaos.Common.Euler.MomentsQ.Increment

/-! # Time increments of the separable chaos

The shifted Euler limit is independent of the past. Its displacement from the identity has
the small-time moment bound of the Euler products.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

private theorem sepTime_independent_product {H J : Ω → Matrix (Fin d) (Fin d) ℝ}
    {q B : ℝ} (hq : 0 ≤ q) (hHm : Measurable H) (hJm : Measurable J)
    (hind : IndepFun H J P)
    (hH : Integrable (fun ω => frobNorm (H ω) ^ q) P)
    (hJ : Integrable (fun ω => frobNorm (J ω - 1) ^ q) P)
    (hB : (∫ ω, frobNorm (J ω - 1) ^ q ∂P) ≤ B) :
    Integrable (fun ω => frobNorm ((J ω - 1) * H ω) ^ q) P ∧
      (∫ ω, frobNorm ((J ω - 1) * H ω) ^ q ∂P) ≤
        (∫ ω, frobNorm (H ω) ^ q ∂P) * B := by
  let : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let : BorelSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
  let : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  let φ (M N : Matrix (Fin d) (Fin d) ℝ) := frobNorm ((N - 1) * M) ^ q
  have hc := continuous_frobNorm_rpow (d := d) hq
  have hφ : Measurable (Function.uncurry φ) :=
    (hc.comp ((continuous_snd.sub continuous_const).mul continuous_fst)).measurable
  obtain ⟨hi, hb⟩ := integrable_integral_le_of_indepFun hHm hJm hind hφ
    (fun _ _ => Real.rpow_nonneg (frobNorm_nonneg _) _)
    (g := fun M => frobNorm M ^ q * B)
    (hc.measurable.mul measurable_const) (hH.mul_const _) (fun M => by
      have hdom (ω : Ω) : φ M (J ω) ≤ frobNorm M ^ q * frobNorm (J ω - 1) ^ q := by
        dsimp only [φ]
        rw [mul_comm, ← Real.mul_rpow (frobNorm_nonneg _) (frobNorm_nonneg _)]
        exact Real.rpow_le_rpow (frobNorm_nonneg _) (frobNorm_mul_le _ _) hq
      have hm : AEStronglyMeasurable (φ M ∘ J) P :=
        (hφ.comp ((measurable_const (a := M)).prodMk hJm)).aestronglyMeasurable
      have hi' := hJ.const_mul (frobNorm M ^ q)
      have hi := hi'.mono' hm (.of_forall fun ω => by
        change ‖φ M (J ω)‖ ≤ _
        rw [Real.norm_of_nonneg (show 0 ≤ φ M (J ω) from
          Real.rpow_nonneg (frobNorm_nonneg _) _)]
        exact hdom ω)
      refine ⟨hi, (integral_mono hi hi' hdom).trans ?_⟩
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hB (Real.rpow_nonneg (frobNorm_nonneg _) _))
  rw [integral_mul_const] at hb
  exact ⟨hi, hb⟩

/-- The separable chaos has time increment moments of order `q ≥ 2` with exponent `q / 2`,
uniform in the spatial point on a bounded time interval. -/
theorem integral_frobNorm_rpow_sepChaos_time_sub_le
    (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2) (hne : (σS2, σΩ2) ≠ (0, 0))
    (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ) {q : ℝ} (hq : 2 ≤ q) (T : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ≥0, s ≤ t → t ≤ T → ∀ x,
      Integrable (fun ω => frobNorm (sepChaos hX β t x ω - sepChaos hX β s x ω) ^ q) P ∧
      (∫ ω, frobNorm (sepChaos hX β t x ω - sepChaos hX β s x ω) ^ q ∂P) ≤
        C * ((t : ℝ) - s) ^ (q / 2) := by
  let : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let c := β ^ 2 * ⨆ (i : Fin d) (j : Fin d) (k : Fin d) (l : Fin d), |isoTensor d σS2 σΩ2 i j k l|
  obtain ⟨A, hA, hsmall⟩ :=
    IsEulerDriver.integral_frobNorm_rpow_limit_sub_one_le (Ω := Ω) (d := d) q hq c T
  have hq₀ : 0 ≤ q := (by norm_num : (0 : ℝ) ≤ 2).trans hq
  let K := (d : ℝ) ^ (q / 2) * Real.exp (q * (q - 1) / 2 * (β ^ 2 * tensorC σS2 σΩ2) * T)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K * A, mul_nonneg hK hA, fun s t hst ht x => ?_⟩
  let u := t - s
  have hsu : s + u = t := add_tsub_cancel_of_le hst
  obtain ⟨hG, he⟩ := sepChaos_eq_leftBrownian hd hS hΩ hne hk₀ hk₀1 hX β x
  let H := leftBrownian hG β s
  let J := leftBrownian (hG.shift s) β u
  obtain ⟨hprod, hind⟩ := leftBrownian_restart hG β u s
  have hje : TendstoInL2 P (fun n : ℕ => eulerProd
      (fun r ω => β • (X (s + r) ω x - X s ω x)) (uniformPartition u (2 ^ n))) Filter.atTop J := by
    simpa only [eulerProduct_eq_eulerProd] using (leftBrownian_spec (hG.shift s) β u).1
  obtain ⟨hJi, hJb⟩ := hsmall ((tsub_le_self : t - s ≤ t).trans ht)
    ((hG.shift s).isEulerDriver β u) hje
  have hH := hG.integral_frobNorm_rpow_dyadicLimit_le hd β s hq (leftBrownian_spec hG β s).1
  have hHb : (∫ ω, frobNorm (H ω) ^ q ∂P) ≤ K := by
    refine hH.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    have hc : 0 ≤ tensorC σS2 σΩ2 := by rw [tensorC]; exact add_nonneg hS hΩ
    exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (hst.trans ht))
      (mul_nonneg (div_nonneg (mul_nonneg hq₀ (by linarith)) (by norm_num))
        (mul_nonneg (sq_nonneg β) hc))
  have hindFun : IndepFun H J P :=
    (indep_of_indep_of_le hind.symm
      (measurable_leftBrownian_augmentedFiltration hG β s).comap_le
      (le_iSup (fun v => MeasurableSpace.comap (leftBrownian (hG.shift s) β v) inferInstance) u))
  obtain ⟨hi, hb⟩ := sepTime_independent_product hq₀ H.measurable J.measurable hindFun
    hH.1 hJi hJb
  have heq : (fun ω => frobNorm (sepChaos hX β t x ω - sepChaos hX β s x ω) ^ q) =ᵐ[P]
      fun ω => frobNorm ((J ω - 1) * H ω) ^ q := by
    filter_upwards [hprod] with ω hw
    rw [he t, he s, ← hsu, hw]
    simp only [H, J, sub_mul, one_mul]
  refine ⟨hi.congr heq.symm, ?_⟩
  rw [integral_congr_ae heq]
  have hu : (u : ℝ) = (t : ℝ) - s := NNReal.coe_sub hst
  rw [← hu, mul_assoc]
  exact hb.trans (mul_le_mul_of_nonneg_right hHb (by positivity))

end MatrixChaos
