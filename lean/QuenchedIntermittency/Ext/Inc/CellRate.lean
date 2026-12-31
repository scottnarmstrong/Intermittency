module

public import QuenchedIntermittency.Ext.Inc.LayerRate
public import QuenchedIntermittency.Frozen.Defs.inviscidSpatialAvg
public import AnomalousScaling.Frozen.Defs.matInner
import AnomalousScaling.Prelim.Pullback.Measurable
import QuenchedIntermittency.Zero.Limits.Matrix
import QuenchedIntermittency.Zero.Limits.Bridge
import QuenchedIntermittency.Zero.Exponents.Basic
import IntermittentField.Exponents.Oscillation.Sum.Linear
import IntermittentField.Block.Remainders.Columns

/-!
# Using the realized cell exponent in the increment proof

The cell log limit of Theorem 3.3 gives the two power bounds at the central
cube needed for the averaged lower increment estimate (sections/06-zero.tex:40).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open IntermittentField IntermittentField.Dimension Filter Set
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal Topology

namespace QuenchedIntermittency.Inc

/-- At an order with a positive realized cell exponent below half the order, Theorem 3.3's
cell log limit implies the lower power bounds for both directional averages. -/
theorem qiinc_inviscid_averaged_lower_power {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {p a : ℝ} (hp : 2 ≤ p) (ha : 0 < a) (hap : a < p / 2)
    {ξ : Vec d} {ω : ℤ → ShellField d}
    (hlin : inviscidSolution 0 ξ ω = fun x ↦ ∑ i, ξ i * inviscidSolution 0 (Pi.single i 1) ω x)
    (hX : Tendsto (fun k : ℕ ↦ ENNReal.log
        (ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) *
        ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop (𝓝 (a : EReal))) :
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ r : Ioc 0 ((3 : ℝ) ^ (-4 : ℤ)) in comap Subtype.val (𝓝[>] (0 : ℝ)),
        let u := inviscidSolution 0 ξ ω
        let I (v : Vec d) := volumeAverage (cube 0 (-2)) (fun x ↦ |u (x + r.val • v) - u x| ^ p)
        r.val ^ (p - a + ε) ≤ ∫ v : USphere d, I (WithLp.ofLp v.1) ∂sphereProb d ∧
        r.val ^ (p - a + ε) ≤ (d : ℝ)⁻¹ * ∑ i : Fin d, I (Pi.single i 1) := by
  refine qiinc_averaged_lower_power d hd (continuous_inviscidSolution 0 ξ ω) hp ha hap
    (fun η hη ↦ ?_)
  let X (k : ℕ) := inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω
  have ht := Zero.qizero_tendsto_real_of_logRate hX
  have h := (ht.eventually (Ioo_mem_nhds (sub_lt_self a hη) (lt_add_of_pos_right a hη))).and
    (ht.eventually (lt_mem_nhds ha))
  obtain ⟨K, hK⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop ((K : ℤ) + 2)] with N hN
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, N = (k : ℤ) + 2 := ⟨(N - 2).toNat, by omega⟩
  obtain ⟨⟨hlo, hhi⟩, hpos⟩ := hK k (by omega)
  change 0 < Real.logb 3 (ENNReal.ofReal (X k)).toReal / ((k : ℝ) + 2) at hpos
  have hX0 : 0 < X k := ENNReal.ofReal_pos.1 (Zero.qiexp_pos_of_logb_div_pos hpos).1
  rw [ENNReal.toReal_ofReal hX0.le] at hlo hhi
  have hk : 0 < (k : ℝ) + 2 := by positivity
  simp only [Int.cast_add, Int.cast_natCast, Int.cast_ofNat, exosc_faceGrad_inviscid ξ hlin]
  change (3 : ℝ) ^ (((k : ℝ) + 2) * (a - η)) ≤ X k ∧
    X k ≤ (3 : ℝ) ^ (((k : ℝ) + 2) * (a + η))
  refine ⟨(Real.le_logb_iff_rpow_le (by norm_num) hX0).1 ?_,
    (Real.logb_le_iff_le_rpow (by norm_num) hX0).1 ?_⟩
  · rw [mul_comm]
    exact ((lt_div_iff₀ hk).1 hlo).le
  · rw [mul_comm]
    exact ((div_lt_iff₀ hk).1 hhi).le

/-- Realized spherical and coordinate log slopes from the central-cube cell exponent
and the upper growth bound on the larger cube. -/
theorem qiinc_inviscid_averaged_logSlope {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {p a : ℝ} (hp : 2 ≤ p) (ha : 0 < a) (hap : a < p / 2)
    {ξ : Vec d} {ω : ℤ → ShellField d}
    (hlin : inviscidSolution 0 ξ ω = fun x ↦ ∑ i, ξ i * inviscidSolution 0 (Pi.single i 1) ω x)
    (hX : Tendsto (fun k : ℕ ↦ ENNReal.log
        (ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) *
        ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop (𝓝 (a : EReal)))
    (hOuter : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℤ in atTop,
      cellAvg (cellIndex d (-N) (-1)) (fun y ↦
        vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω) ξ) ^ p) ≤
          (3 : ℝ) ^ ((N : ℝ) * (a + ε))) :
    let R := Ioc 0 ((3 : ℝ) ^ (-4 : ℤ))
    let l : Filter R := comap Subtype.val (𝓝[>] (0 : ℝ))
    let u := inviscidSolution 0 ξ ω
    let I (r : R) (v : Vec d) := volumeAverage (cube 0 (-2)) (fun x ↦ |u (x + r.val • v) - u x| ^ p)
    (∀ r : R, Integrable (fun v : USphere d ↦ I r (WithLp.ofLp v.1)) (sphereProb d)) ∧
    Tendsto (fun r : R ↦ ENNReal.log (ENNReal.ofReal
      (∫ v : USphere d, I r (WithLp.ofLp v.1) ∂sphereProb d)) * ((Real.log r.val)⁻¹ : ℝ))
      l (𝓝 ((p - a : ℝ) : EReal)) ∧
    Tendsto (fun r : R ↦ ENNReal.log (ENNReal.ofReal
      ((d : ℝ)⁻¹ * ∑ i : Fin d, I r (Pi.single i 1))) * ((Real.log r.val)⁻¹ : ℝ))
      l (𝓝 ((p - a : ℝ) : EReal)) := by
  let R := Ioc 0 ((3 : ℝ) ^ (-4 : ℤ))
  let u := inviscidSolution 0 ξ ω
  let I (r : R) (v : Vec d) := volumeAverage (cube 0 (-2)) (fun x ↦ |u (x + r.val • v) - u x| ^ p)
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hu := continuous_inviscidSolution 0 ξ ω
  have hi (r : R) : Integrable (fun v : USphere d ↦ I r (WithLp.ofLp v.1)) (sphereProb d) :=
    qiinc_integrable_directionalIncrement hd0 (zero_le_two.trans hp) hu r.val
  have hLow := qiinc_inviscid_averaged_lower_power hd hp ha hap hlin hX
  have hUp := qiinc_upper_power d hd hu.continuousOn hp ha.le hap
    (by simpa only [exosc_faceGrad_inviscid ξ hlin] using hOuter)
  have hAveraged (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ r : R in comap Subtype.val (𝓝[>] (0 : ℝ)),
        (∫ v : USphere d, I r (WithLp.ofLp v.1) ∂sphereProb d) ≤ r.val ^ (p - a - ε) ∧
        (d : ℝ)⁻¹ * (∑ i : Fin d, I r (Pi.single i 1)) ≤ r.val ^ (p - a - ε) := by
    have := isProbabilityMeasure_sphereProb hd0
    filter_upwards [hUp ε hε] with r hr
    constructor
    · have h := integral_mono (hi r) (integrable_const (r.val ^ (p - a - ε)))
        (fun v ↦ hr _ (mem_sphere_zero_iff_norm.1 v.property))
      rwa [integral_const, probReal_univ, one_smul] at h
    · have h := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
        hr _ (bkrem_vecNorm_single i)) (inv_nonneg.2 hdR.le)
      rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hdR.ne', one_mul] at h
  refine ⟨hi, qiinc_tendsto_of_power_bounds ?_, qiinc_tendsto_of_power_bounds ?_⟩
  · intro ε hε
    filter_upwards [hLow ε hε, hAveraged ε hε] with r hL hU
    exact ⟨ENNReal.ofReal_le_ofReal hL.1, ENNReal.ofReal_le_ofReal hU.1⟩
  · intro ε hε
    filter_upwards [hLow ε hε, hAveraged ε hε] with r hL hU
    exact ⟨ENNReal.ofReal_le_ofReal hL.2, ENNReal.ofReal_le_ofReal hU.2⟩

/-- The pathwise conclusion of Theorem 3.13(a) at a given moment order, from the
Frobenius moment growth on the larger cube. The same growth bound serves every slope
and increment direction. -/
theorem qiinc_inviscid_liminf_logSlope {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {p a : ℝ} (hp : 2 ≤ p) (ha : 0 ≤ a) (hap : a < p / 2)
    {ω : ℤ → ShellField d}
    (hlin : ∀ ξ : Vec d, inviscidSolution 0 ξ ω = fun x ↦
      ∑ i, ξ i * inviscidSolution 0 (Pi.single i 1) ω x)
    (hOuter : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℤ in atTop,
      cellAvg (cellIndex d (-N) (-1)) (fun y ↦
        let B := inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω
        matInner B B ^ (p / 2)) ≤ (3 : ℝ) ^ ((N : ℝ) * (a + ε))) :
    let R := Ioc 0 ((3 : ℝ) ^ (-4 : ℤ))
    let l : Filter R := comap Subtype.val (𝓝[>] (0 : ℝ))
    ∀ ξ v : Vec d, vecNorm ξ = 1 → vecNorm v = 1 →
      let u := inviscidSolution 0 ξ ω
      ((p - a : ℝ) : EReal) ≤ liminf (fun r : R ↦
        ENNReal.log (ENNReal.ofReal
          (volumeAverage (cube 0 (-2)) (fun x ↦ |u (x + r.val • v) - u x| ^ p))) *
          ((Real.log r.val)⁻¹ : ℝ)) l := by
  intro R l ξ v hξ hv u
  have hp0 : 0 < p := zero_lt_two.trans_le hp
  have h := qiinc_upper_power d hd (continuous_inviscidSolution 0 ξ ω).continuousOn hp ha hap
    (fun ε hε ↦ (hOuter ε hε).mono fun N hN ↦ by
      simp_rw [exosc_faceGrad_inviscid ξ (hlin ξ)]
      exact (Zero.qizero_cellAvg_rpow_le_matInner (finite_cellIndex d _ _)
        (fun y ↦ inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω) hξ hp0).trans hN)
  exact qiinc_liminf_of_upper_power fun ε hε ↦ (h ε hε).mono fun _ hr ↦ ENNReal.ofReal_le_ofReal (hr v hv)

end QuenchedIntermittency.Inc
