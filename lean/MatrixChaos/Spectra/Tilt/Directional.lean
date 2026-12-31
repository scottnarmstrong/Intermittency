module

public import MatrixChaos.Spectra.Flow
public import MatrixChaos.Frozen.Defs.IsEnergyLimit
public import MatrixChaos.Frozen.Defs.energyDir
public import MatrixChaos.Frozen.Defs.SatisfiesK2
import MatrixChaos.Common.Direction.EnergyDir
import MatrixChaos.Spectra.Brownian.Pathwise
import MatrixChaos.Spectra.Variational.Direction
import MatrixChaos.Spectra.Variational.Geometry
import MatrixChaos.Spectra.Tilt.Weight
import MatrixChaos.Common.Radon.Basic
import MatrixChaos.Energy.Pair.Moment
import MatrixChaos.Energy.Sub.DensityBounds
import Mathlib.MeasureTheory.Measure.Prod
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Kernel.K2
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The directional energy is the tilt at `thetaE` in a constant frame (`12-spectra.tex:76, 86`). -/

public section

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal CompactlySupported

namespace MatrixChaos.Spectra

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}

private theorem thetaE_weight_eq_directional_density [NeZero d] (hd : 2 ≤ d)
    (hv0 : 0 < energyExponent d σS2 β)
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsSmoothContVersion hX β E') {Ξ₀ : Matrix (Fin d) (Fin d) ℝ}
    (hΞ₀ : Ξ₀ ∈ orthogonalGroup (Fin d) ℝ)
    (hθ : thetaE d ∈ sumZero d) (t : ℝ≥0) (ω : Ω) (x : EuclideanSpace ℝ (Fin d))
    (hlog : qrLog (detOneFlow σS2 σΩ2 β E' t ω x * Ξ₀)
      (detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hΞ₀) t ω x) ∈ sumZero d) :
    let ξ := Ξ₀.col 0
    tiltWeight σS2 σΩ2 β E' hd hv0 (thetaE d) hθ (fun _ => Ξ₀) measurable_const
      (fun _ => hΞ₀) t ω x (detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hΞ₀) t ω x) =
        ξ ⬝ᵥ (energyDensity σS2 σΩ2 β E' t ω x *ᵥ ξ) := by
  intro ξ
  let G := detOneFlow σS2 σΩ2 β E' t ω x * Ξ₀
  let hG : G.det ≠ 0 := detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hΞ₀) t ω x
  let v := energyExponent d σS2 β
  have hr : qrRate d hd v hv0 (tiltPoint d hd v (thetaE d) hθ) = v / 2 := by
    simpa only [v, tiltPoint, one_smul, one_pow, mul_one] using tiltPoint_thetaE_rate hd hv0 1
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd₁ : (d : ℝ) - 1 ≠ 0 := by linarith
  have hd₂ : (d : ℝ) + 2 ≠ 0 := by linarith
  have hc : 2 * qrDrift d hd v 0 + v / 2 =
      (tensorC σS2 σΩ2 + tensorH σS2 σΩ2) * β ^ 2 := by
    simp only [v, qrDrift, Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero, spectraK,
      energyExponent, tensorB, tensorC, tensorH]
    field_simp
    ring
  have hnorm : ‖WithLp.toLp 2 (G.col 0)‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    intro hz
    have hz' : G.col 0 = 0 := by
      simpa only [WithLp.ofLp_toLp, WithLp.ofLp_zero] using congrArg (WithLp.ofLp (p := 2)) hz
    exact hG (det_eq_zero_of_column_eq_zero 0 fun i => congrFun hz' i)
  have he : ‖WithLp.toLp 2 (G.col 0)‖ =
      Real.exp (β ^ 2 * tensorH σS2 σΩ2 * t / 2) * euclidNorm (E' t ω x *ᵥ ξ) := by
    have hcol : G.col 0 =
        Real.exp (β ^ 2 * tensorH σS2 σΩ2 * t / 2) • (E' t ω x *ᵥ ξ) := by
      dsimp [G, detOneFlow]
      rw [Matrix.smul_mul]
      rfl
    rw [hcol, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    congr 1
    simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, ← sq, sq_abs, euclidNorm, dotProduct]
  unfold tiltWeight
  change Real.exp (thetaE d ⬝ᵥ (qrLog G hG - (t : ℝ) • qrDrift d hd v) -
    qrRate d hd v hv0 (tiltPoint d hd v (thetaE d) hθ) * t) = _
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, thetaE_dotProduct_of_sumZero _ hlog,
    thetaE_dotProduct_of_sumZero _ (qrDrift_mem_qrCone hd hv0).2, hr,
    show (2 * qrLog G hG 0 - (t : ℝ) * (2 * qrDrift d hd v 0) - v / 2 * t) =
      -(2 * qrDrift d hd v 0 + v / 2) * t + 2 * qrLog G hG 0 by ring,
    hc, Real.exp_add, show Real.exp (2 * qrLog G hG 0) = Real.exp (qrLog G hG 0) ^ 2 by
      exact Real.exp_nat_mul _ 2]
  have hqr : qrLog G hG 0 = Real.log ‖WithLp.toLp 2 (G.col 0)‖ := by
    have hzero : Finset.Iio (0 : Fin d) = ∅ :=
      Finset.Iio_eq_empty.mpr (fun i _ => Fin.zero_le i)
    unfold qrLog
    rw [InnerProductSpace.gramSchmidt_def, hzero, Finset.sum_empty, sub_zero]
    rfl
  rw [hqr, Real.exp_log (lt_of_le_of_ne (norm_nonneg _) hnorm.symm), he,
    mul_pow, ← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add, Energy.energyDensity_quadratic_eq]
  congr 2
  ring

/-- At the energy tilt, the limit in a constant frame equals the energy measure
in the direction of its first column. -/
theorem tilt_measures_directional_energy (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk : SatisfiesK2 k₀ 1 φ) (hv0 : 0 < energyExponent d σS2 β)
    {θ : Fin d → ℝ} {Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {σ : Ω → Measure (EuclideanSpace ℝ (Fin d))} (hσ : IsTiltLimit hX β hd hv0 θ Ξ σ) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ Ξ₀ (hΞ₀ : Ξ₀ ∈ Matrix.orthogonalGroup (Fin d) ℝ), (∀ x, Ξ x = Ξ₀) → θ = thetaE d →
      ∀ (ν : Ω → Measure (EuclideanSpace ℝ (Fin d)))
        (dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (hν : IsEnergyLimit hX β ν dens),
        have hξ₀ : (fun i => Ξ₀ i 0) ⬝ᵥ (fun i => Ξ₀ i 0) = 1 := by
          have h := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hΞ₀
          have h00 := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M 0 0) h
          simpa [Matrix.mul_apply, dotProduct] using h00
        ∀ᵐ ω ∂P, σ ω = energyDir (ν ω) (dens ω) (hν.1 ω) (fun i => Ξ₀ i 0) hξ₀ := by
  let : NeZero d := ⟨by omega⟩
  intro Ξ₀ hΞ₀ hframe hθeq ν dens hν hξ₀
  subst θ
  have hΞeq : Ξ = fun _ => Ξ₀ := funext hframe
  subst Ξ
  obtain ⟨hθ, _, _, _, _, ⟨E', hE'⟩, _, hσfin, hlim⟩ := hσ
  let ξ := Ξ₀.col 0
  let w (j : ℕ) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) :=
    tiltWeight σS2 σΩ2 β E' hd hv0 (thetaE d) hθ (fun _ => Ξ₀) measurable_const
      (fun _ => hΞ₀) j ω x (detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hΞ₀) j ω x)
  have hae (j : ℕ) : ∀ᵐ ω ∂P, ∀ᵐ x ∂volume,
      w j ω x = ξ ⬝ᵥ (energyDensity σS2 σΩ2 β E' j ω x *ᵥ ξ) := by
    have hm : Measurable (fun p : Ω × EuclideanSpace ℝ (Fin d) =>
        energyDensity σS2 σΩ2 β E' j p.1 p.2) :=
      Measurable.of_eval fun i => Measurable.of_eval fun k =>
        Energy.measurable_energyDensity_apply hE'.1.2.2 j i k
    have hc : Continuous fun B : Matrix (Fin d) (Fin d) ℝ => ξ ⬝ᵥ (B *ᵥ ξ) :=
      continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
    have hset : MeasurableSet {p : Ω × EuclideanSpace ℝ (Fin d) |
        w j p.1 p.2 = ξ ⬝ᵥ (energyDensity σS2 σΩ2 β E' j p.1 p.2 *ᵥ ξ)} :=
      measurableSet_eq_fun (measurable_tiltWeight (hθ := hθ) (hv0 := hv0)
        (hΞm := measurable_const) (hΞ := fun _ => hΞ₀) hE' j) (hc.measurable.comp hm)
    apply (Measure.ae_ae_comm hset).2
    exact ae_of_all _ fun x => (ae_qrLog_detOneFlow_mem_sumZero hd hS hΩ
      (hk.satisfiesK1 hd) (Kernel.k2_apply_zero hk) hE' x hΞ₀).mono fun ω hω =>
        thetaE_weight_eq_directional_density hd hv0 hE' hΞ₀ hθ j ω x (hω j)
  filter_upwards [ae_all_iff.2 hae, (hlim E' hE').2, hν.2 E' hE'.1] with ω hw hσlim hνlim
  let q (x : EuclideanSpace ℝ (Fin d)) := ξ ⬝ᵥ (dens ω x *ᵥ ξ)
  have hq (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ q x := by
    simpa only [q, star_trivial] using ((hν.1 ω).posSemidef x).dotProduct_mulVec_nonneg ξ
  have hqm : Measurable q :=
    (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)).measurable.comp
      (hν.1 ω).measurable
  let := hσfin ω
  let := (hν.1 ω).locallyFinite
  let := Direction.isLocallyFiniteMeasure_energyDir (hν.1 ω) ξ hξ₀
  change σ ω = energyDir (ν ω) (dens ω) (hν.1 ω) ξ hξ₀
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  have hc : Continuous fun M : Matrix (Fin d) (Fin d) ℝ => ξ ⬝ᵥ (M *ᵥ ξ) :=
    continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
  have ht := ((hc.tendsto _).comp (hνlim f f.continuous f.hasCompactSupport)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ≥0))
  have hright : ξ ⬝ᵥ (matrixIntegral (ν ω) (fun x => f x • dens ω x) *ᵥ ξ) =
      ∫ x, f x ∂energyDir (ν ω) (dens ω) (hν.1 ω) ξ hξ₀ := by
    rw [(hν.1 ω).dotProduct_matrixIntegral_smul_mulVec f.integrable]
    change (∫ x, f x * q x ∂ν ω) = ∫ x, f x ∂(ν ω).withDensity (fun x => ENNReal.ofReal (q x))
    rw [integral_withDensity_eq_integral_toReal_smul hqm.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hq _), smul_eq_mul, mul_comm]
  change Tendsto (fun j : ℕ => ξ ⬝ᵥ (energyM σS2 σΩ2 β E' j f ω *ᵥ ξ)) atTop
    (𝓝 (ξ ⬝ᵥ (matrixIntegral (ν ω) (fun x => f x • dens ω x) *ᵥ ξ))) at ht
  rw [hright] at ht
  refine tendsto_nhds_unique (hσlim f f.continuous f.hasCompactSupport) (ht.congr fun j => ?_)
  rw [integral_congr_ae ((hw j).mono fun x hx => congrArg (f x * ·) hx)]
  let D (x : EuclideanSpace ℝ (Fin d)) := energyDensity σS2 σΩ2 β E' j ω x
  have he (i k : Fin d) : Continuous fun x => D x i k := by
    have hA : Continuous (E' j ω) :=
      continuous_matrix fun a b => (hE'.2.1 j ω a b).continuous
    exact ((hA.matrix_transpose.matrix_mul hA).const_smul
      (Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * (j : ℝ))))).matrix_elem i k
  let G (i k : Fin d) (x : EuclideanSpace ℝ (Fin d)) := ξ i * (f x * D x i k * ξ k)
  have hi (i k : Fin d) : Integrable (G i k) := by
    apply Integrable.const_mul
    apply Integrable.mul_const
    exact (f.continuous.mul (he i k)).integrable_of_hasCompactSupport f.hasCompactSupport.mul_right
  change (∑ i, ξ i * ∑ k, (∫ x, f x * D x i k) * ξ k) =
    ∫ x, f x * (ξ ⬝ᵥ (D x *ᵥ ξ))
  calc
    _ = ∑ i, ∑ k, ∫ x, G i k x := by
      simp only [G, Finset.mul_sum, integral_const_mul, integral_mul_const]
    _ = ∫ x, ∑ i, ∑ k, G i k x := by
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hi i k]
      exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun k _ => hi i k).symm
    _ = _ := integral_congr_ae (.of_forall fun x => by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
        dsimp only [G]
        ring)

end MatrixChaos.Spectra
