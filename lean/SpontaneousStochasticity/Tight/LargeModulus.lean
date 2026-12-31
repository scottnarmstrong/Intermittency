module

public import SpontaneousStochasticity.Interfaces.Tight
public import SpontaneousStochasticity.Classical.Tightness
import SpontaneousStochasticity.Tight.Event
import SpontaneousStochasticity.Tight.CompactContainment
import SpontaneousStochasticity.Tight.TimeGrid
import SpontaneousStochasticity.Tight.ViscousContainment
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Lattice.Fold

/-! # The finite-grid modulus estimate above the viscosity cutoff -/

public section

namespace SpontaneousStochasticity.Tight

open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLattice)
open Filter Homogenization MarkovProcess MeasureTheory Set
open Contain
open scoped ENNReal NNReal Topology

private theorem tight_large_grid_tail {B b : ℝ} (hb : 0 < b) (T : ℝ≥0) :
    Tendsto (fun u : ℝ => ((T : ℝ) / u + 1) * (B * Real.exp (-(b * Real.sqrt u⁻¹))))
      (𝓝[>] 0) (𝓝 0) := by
  have hinv := Real.tendsto_sqrt_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have hs := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 b hb).comp hinv).const_mul (B * (T : ℝ))
  have he := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hinv.const_mul_atTop hb)).const_mul B
  have h := hs.add he
  rw [mul_zero, mul_zero, zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu0 : 0 < u := hu
  dsimp only [Function.comp_def]
  rw [show -(b * Real.sqrt u⁻¹) = -b * Real.sqrt u⁻¹ by ring, Real.rpow_two,
    Real.sq_sqrt (inv_nonneg.mpr hu0.le), div_eq_mul_inv]
  ring

/-- After a positive lower viscosity cutoff has been fixed, a single time
step controls all viscosities above it by the deterministic containment bound. -/
theorem tight_large_viscosity_modulus {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (K : Set (Vec d)) (m : ℤ) (R : ℕ+) (hmR : m ≤ (R.val : ℤ)) (T : ℝ≥0)
    {eta ε ν₀ : ℝ} (heta : Real.sqrt d * (3 : ℝ) ^ m < eta) (hε : 0 < ε) (hν₀ : 0 < ν₀)
    (hstay : ∀ (negative : Bool) (x : Vec d), x ∈ K →
      ∀ (nu : {r : ℝ // 0 < r}), nu.1 ≤ 1 →
        let sample := if negative then Gauge.negateOmegaReg j else j
        (Viscous.livePathLawFor hd hg sample nu x).toMeasure
          {w | ContinuousPath.exitTime (openCube 0 ((3 : ℝ) ^ (R.val : ℤ))) w ≤ (T : ℝ≥0∞)} ≤
            ENNReal.ofReal ε) :
    ∃ δ₀ : ℝ≥0, 0 < δ₀ ∧ ∀ δ : ℝ≥0, 0 < δ → δ ≤ δ₀ →
      ∀ (negative : Bool) (x : Vec d), x ∈ K → ∀ (nu : {r : ℝ // 0 < r}), nu.1 ≤ 1 → ν₀ ≤ nu.1 →
        let sample := if negative then Gauge.negateOmegaReg j else j
        (Viscous.livePathLawFor hd hg sample nu x).toMeasure
          {w | eta < SpontaneousStochasticity.Classical.pathModulus w T δ} <
            ENNReal.ofReal (2 * ε) := by
  classical
  obtain ⟨C, hC, hdet⟩ := tight_viscous_containment_exit d hd
  have hC0 := zero_lt_one.trans_le hC
  let r : ℝ := (3 : ℝ) ^ m
  have hr : 0 < r := by dsimp [r]; positivity
  let Z := triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)) ∩
    openCube 0 ((3 : ℝ) ^ ((R.val : ℤ) + 1))
  let : Fintype Z := (tight_lattice_inter_cube_finite (by positivity) _).fintype
  let osc (z : Z) := (streamOscillation (openCube z.1 r) (anchoredStream hg j)).toReal
  have hZ0 : (0 : Vec d) ∈ Z := by
    refine ⟨fun _ => ⟨0, by simp⟩, ?_⟩
    rw [SpontaneousStochasticity.Classical.openCube_eq_supBall _ (by positivity)]
    exact Metric.mem_ball_self (by positivity)
  have hne : (Finset.univ : Finset Z).Nonempty := ⟨⟨0, hZ0⟩, Finset.mem_univ _⟩
  let A := 1 + Finset.univ.sup' hne osc
  have hA : 0 < A := add_pos_of_pos_of_nonneg zero_lt_one (ENNReal.toReal_nonneg.trans
    (Finset.le_sup' osc (Finset.mem_univ ⟨0, hZ0⟩)))
  let B := Real.exp 1 * C * (A / ν₀) ^ C
  have hB : 0 < B := by dsimp only [B]; positivity
  let b := r * Real.sqrt (ν₀ / 2) / (C * A)
  have hb : 0 < b := by dsimp only [b]; positivity
  obtain ⟨e, he, hcut⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((tight_large_grid_tail (B := B) hb T).eventually_lt_const hε)
  let δ₀ : ℝ≥0 := ⟨e / 2, (half_pos he).le⟩
  refine ⟨δ₀, half_pos he, ?_⟩
  intro δ hδ hδ₀ negative x hx nu hnu hν sample
  let lam := (2 * (δ : ℝ))⁻¹
  have hδr : (0 : ℝ) < (δ : ℝ) := hδ
  have hlam : 0 < lam := by dsimp [lam]; positivity
  let p := B * Real.exp (-(b * Real.sqrt (δ : ℝ)⁻¹))
  have hp0 : 0 ≤ p := mul_nonneg hB.le (Real.exp_pos _).le
  have hp (z : Vec d) (hz : z ∈ Z) (y : Vec d) (hy : y ∈ openCube z ((3 : ℝ) ^ (m - 1))) :
      (Viscous.livePathLawFor hd hg sample nu y).toMeasure
        {w | ContinuousPath.exitTime (openCube z r) w ≤ ((2 * δ : ℝ≥0) : ℝ≥0∞)} ≤
          ENNReal.ofReal p := by
    have hy' : y ∈ openCube z (r / 3) := by
      rwa [show r / 3 = (3 : ℝ) ^ (m - 1) by
        dsimp only [r]; rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one]]
    let a := nu.1 + osc ⟨z, hz⟩
    have ha : 0 < a := nu.2.trans_le (le_add_of_nonneg_right ENNReal.toReal_nonneg)
    have hosc : osc ⟨z, hz⟩ ≤ Finset.univ.sup' hne osc :=
      Finset.le_sup' osc (Finset.mem_univ (⟨z, hz⟩ : Z))
    have haA : a ≤ A := add_le_add hnu hosc
    have ht : lam * ((2 * δ : ℝ≥0) : ℝ) = 1 := by
      rw [NNReal.coe_mul, NNReal.coe_two]
      exact inv_mul_cancel₀ (by positivity)
    have hsqrt : Real.sqrt (ν₀ * lam) = Real.sqrt (ν₀ / 2) * Real.sqrt (δ : ℝ)⁻¹ := by
      rw [show ν₀ * lam = ν₀ / 2 * (δ : ℝ)⁻¹ by dsimp only [lam]; rw [mul_inv]; ring,
        Real.sqrt_mul (by positivity)]
    have harg : r * Real.sqrt (ν₀ * lam) / (C * A) = b * Real.sqrt (δ : ℝ)⁻¹ := by
      rw [hsqrt]
      dsimp only [b]
      ring
    refine (hdet hg j negative nu z hr hlam (2 * δ) y hy').trans (ENNReal.ofReal_le_ofReal ?_)
    change Real.exp (lam * _) * C * (a / nu.1) ^ C *
      Real.exp (-(r * Real.sqrt (nu.1 * lam) / (C * a))) ≤ p
    rw [ht, mul_assoc (Real.exp 1), mul_assoc (Real.exp 1)]
    calc
      _ ≤ Real.exp 1 * (C * (A / ν₀) ^ C *
          Real.exp (-(r * Real.sqrt (ν₀ * lam) / (C * A)))) :=
        mul_le_mul_of_nonneg_left (tight_containment_envelope_le hC0 hν₀ hν ha haA hr.le hlam.le)
          (Real.exp_pos _).le
      _ = p := by rw [harg]; dsimp only [p, B]; ring
  obtain ⟨_, hM⟩ := (Viscous.livePathLawFor_isViscousPathFamily hd hg sample nu).1
  have hgrid := tight_time_grid_bound hM x m (R.val : ℤ) hmR hδ heta
    (hstay negative x hx nu hnu) (p := ENNReal.ofReal p) hp
  refine hgrid.trans_lt ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hε.le (by positivity)]
  have heδ : (δ : ℝ) < e := (show (δ : ℝ) ≤ e / 2 from hδ₀).trans_lt (half_lt_self he)
  have hh := hcut (show (δ : ℝ) ∈ Ioo 0 e from ⟨hδr, heδ⟩)
  change ((T : ℝ) / (δ : ℝ) + 1) * p < ε at hh
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [hh])

end SpontaneousStochasticity.Tight
