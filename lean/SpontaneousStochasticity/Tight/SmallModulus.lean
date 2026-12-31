module

public import SpontaneousStochasticity.Interfaces.Tight
public import SpontaneousStochasticity.Classical.Tightness
import SpontaneousStochasticity.Tight.Event
import SpontaneousStochasticity.Tight.TimeGrid
import SpontaneousStochasticity.Tight.LargeCube
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Lattice.Fold

/-! # The common finite-grid viscosity cutoff for the path modulus -/

public section

namespace SpontaneousStochasticity.Tight

open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLattice)
open Filter Homogenization MarkovProcess MeasureTheory Set
open Interfaces.Tight
open scoped ENNReal NNReal Topology

private theorem tight_modulus_mono {d : ℕ} (w : ContinuousPath (Vec d))
    (T : ℝ≥0) {δ Δ : ℝ≥0} (hδ : δ ≤ Δ) :
    SpontaneousStochasticity.Classical.pathModulus w T δ ≤
      SpontaneousStochasticity.Classical.pathModulus w T Δ := by
  have hc : Continuous (fun t ↦ HilbertVec.ofVec (w t)) :=
    (HilbertVec.continuousLinearEquivVec d).symm.continuous.comp w.continuous
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).image hc).isBounded.exists_norm_le
  apply csSup_le
  · exact ⟨0, 0, 0, le_rfl, zero_le, by simp, (euclideanDist_self _).symm⟩
  · rintro b ⟨s, t, hst, ht, hts, rfl⟩
    refine le_csSup ?_ ⟨s, t, hst, ht, hts.trans hδ, rfl⟩
    refine ⟨B + B, ?_⟩
    rintro b ⟨s', t', hst', ht', _, rfl⟩
    rw [euclideanDist_eq_norm_sub_ofVec, ← dist_eq_norm]
    exact (dist_le_norm_add_norm _ _).trans (add_le_add
      (hB _ ⟨t', ⟨zero_le, ht'⟩, rfl⟩)
      (hB _ ⟨s', ⟨zero_le, hst'.trans ht'⟩, rfl⟩))

private noncomputable def tightGridStep (gamma c : ℝ) (m k : ℤ) : ℝ :=
  c * (3 : ℝ) ^ k / (4 * tightnessDiscount gamma (m - k))

private theorem tight_grid_step_pos {gamma c : ℝ} (hc : 0 < c) (m k : ℤ) :
    0 < tightGridStep gamma c m k := by unfold tightGridStep tightnessDiscount; positivity

private theorem tight_grid_step_scaled (gamma c : ℝ) (m k : ℤ) :
    2 * tightnessDiscount gamma (m - k) * tightGridStep gamma c m k = c * (3 : ℝ) ^ k / 2 := by
  have hl : tightnessDiscount gamma (m - k) ≠ 0 := by unfold tightnessDiscount; positivity
  unfold tightGridStep
  field_simp
  ring

private theorem tight_small_grid_tail {gamma c : ℝ} (hc : 0 < c) (m : ℤ) (T : ℝ≥0) :
    Tendsto (fun k : ℤ => ((T : ℝ) / tightGridStep gamma c m k + 1) *
      Real.exp (-(c / 2) * (3 : ℝ) ^ k)) atTop (𝓝 0) := by
  let D := 4 * (T : ℝ) * tightnessDiscount gamma m / c
  have harg (k : ℤ) :
      (T : ℝ) / tightGridStep gamma c m k = D * ((3 : ℝ) ^ k) ^ (1 - gamma) := by
    have h3 : (0 : ℝ) < 3 := by norm_num
    have hdiscountScale : tightnessDiscount gamma (m - k) =
        tightnessDiscount gamma m * (3 : ℝ) ^ ((k : ℝ) * (2 - gamma)) := by
      rw [tightnessDiscount, tightnessDiscount, ← Real.rpow_add h3, Int.cast_sub]
      congr 1
      ring
    have hpow : (3 : ℝ) ^ ((k : ℝ) * (2 - gamma)) =
        (3 : ℝ) ^ k * ((3 : ℝ) ^ k) ^ (1 - gamma) := by
      rw [← Real.rpow_intCast, ← Real.rpow_mul h3.le, ← Real.rpow_add h3]
      congr 1
      ring
    rw [tightGridStep, hdiscountScale, hpow]
    dsimp only [D]
    have hn : (3 : ℝ) ^ k ≠ 0 := by positivity
    have hl : tightnessDiscount gamma m ≠ 0 := by unfold tightnessDiscount; positivity
    field_simp
  have hpow := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 - gamma) (c / 2)
    (half_pos hc)).comp tight_triadic_side_tendsto_atTop).const_mul D
  have hexp := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tight_triadic_side_tendsto_atTop.const_mul_atTop (half_pos hc))
  have h := hpow.add hexp
  rw [mul_zero, zero_add] at h
  refine Tendsto.congr (fun k => ?_) h
  dsimp only [Function.comp_def]
  rw [harg, add_mul, one_mul, ← mul_assoc, ← neg_mul]

/-- At the time step selected from the common event, a single positive
viscosity cutoff controls every center and both signs. The estimate persists
for all smaller time steps. -/
theorem tight_small_viscosity_modulus {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d)) {c : ℝ} (hc : 0 < c)
    (A : ℤ → ℤ → Vec d → Set (ShellSequence d)) (cc : Set (ShellSequence d))
    (hA : ∀ (m n : ℤ), (d : ℤ) + 3 ≤ m - n →
      ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
        isSmallViscosityExitEvent hd hg P c m n z (A m n z))
    (j : OmegaReg d gamma) (hj : j.1 ∈ omegaTight cc A)
    (K : Set (Vec d)) (m : ℤ) (R : ℕ+) (hmR : m ≤ (R.val : ℤ)) (T : ℝ≥0)
    {eta ε : ℝ} (heta : Real.sqrt d * (3 : ℝ) ^ m < eta) (hε : 0 < ε)
    (hstay : ∀ (negative : Bool) (x : Vec d), x ∈ K →
      ∀ (nu : {r : ℝ // 0 < r}), nu.1 ≤ 1 →
        let sample := if negative then Gauge.negateOmegaReg j else j
        (Viscous.livePathLawFor hd hg sample nu x).toMeasure
          {w | ContinuousPath.exitTime (openCube 0 ((3 : ℝ) ^ (R.val : ℤ))) w ≤ (T : ℝ≥0∞)} ≤
            ENNReal.ofReal ε) :
    ∃ (δ₀ : ℝ≥0) (ν₀ : ℝ), 0 < δ₀ ∧ 0 < ν₀ ∧
      ∀ δ : ℝ≥0, δ ≤ δ₀ → ∀ (negative : Bool) (x : Vec d), x ∈ K →
        ∀ (nu : {r : ℝ // 0 < r}), nu.1 ≤ 1 → nu.1 ≤ ν₀ →
          let sample := if negative then Gauge.negateOmegaReg j else j
          (Viscous.livePathLawFor hd hg sample nu x).toMeasure
            {w | eta < SpontaneousStochasticity.Classical.pathModulus w T δ} <
              ENNReal.ofReal (2 * ε) := by
  classical
  let Z := triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)) ∩
    openCube 0 ((3 : ℝ) ^ ((R.val : ℤ) + 1))
  let : Fintype Z := (tight_lattice_inter_cube_finite (by positivity) _).fintype
  let R' : ℕ+ := ⟨R.val + 1, by omega⟩
  have hgrid : ∀ᶠ k : ℤ in atTop, (d : ℤ) + 3 ≤ k ∧ ∀ z ∈ Z, j.1 ∈ A m (m - k) z := by
    have h := hj.2 m R'
    have hR' : (R'.val : ℤ) = (R.val : ℤ) + 1 := by
      change ((R.val + 1 : ℕ) : ℤ) = _
      simp only [Nat.cast_add, Nat.cast_one]
    simpa only [Z, hR'] using h
  obtain ⟨k, ⟨hk, hjk⟩, htail⟩ := (hgrid.and
    ((tight_small_grid_tail (gamma := gamma) hc m T).eventually_lt_const hε)).exists
  have hδr := tight_grid_step_pos (gamma := gamma) hc m k
  let δ₀ : ℝ≥0 := ⟨tightGridStep gamma c m k, hδr.le⟩
  have hδ₀ : 0 < δ₀ := hδr
  let p := Real.exp (-(c / 2) * (3 : ℝ) ^ k)
  have hcubes (z : Z) := hA m (m - k) (by omega) z z.2.1
  have hexit (z : Z) : ∃ v : ℝ, 0 < v ∧
      ∀ (negative : Bool) (y : Vec d), y ∈ openCube z.1 ((3 : ℝ) ^ (m - 1)) →
        ∀ (nu : {r : ℝ // 0 < r}), nu.1 ≤ v →
          let sample := if negative then Gauge.negateOmegaReg j else j
          (Viscous.livePathLawFor hd hg sample nu y).toMeasure
            {w | ContinuousPath.exitTime (openCube z.1 ((3 : ℝ) ^ m)) w ≤
              ((2 * δ₀ : ℝ≥0) : ℝ≥0∞)} ≤ ENNReal.ofReal p := by
    obtain ⟨_, _, _hreg, h⟩ := hcubes z
    obtain ⟨v, hv, _, hprob⟩ := (h ⟨j.1, hjk z z.2⟩).1
    refine ⟨v, hv, ?_⟩
    intro negative y hy nu hnu sample
    have hp := hprob negative y (subset_closure hy) nu hnu (2 * δ₀)
      (mul_pos (by norm_num) hδ₀)
    refine hp.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    change tightnessDiscount gamma (m - k) * ↑(2 * δ₀) - c * (3 : ℝ) ^ (m - (m - k)) ≤
      -(c / 2) * (3 : ℝ) ^ k
    rw [NNReal.coe_mul, NNReal.coe_two, ← mul_assoc, mul_comm (tightnessDiscount gamma (m - k)) 2,
      show (δ₀ : ℝ) = tightGridStep gamma c m k from rfl, tight_grid_step_scaled, sub_sub_cancel]
    exact le_of_eq (by ring)
  choose v hv hexit using hexit
  have hZ0 : (0 : Vec d) ∈ Z := by
    refine ⟨fun _ => ⟨0, by simp⟩, ?_⟩
    rw [SpontaneousStochasticity.Classical.openCube_eq_supBall _ (by positivity)]
    exact Metric.mem_ball_self (by positivity)
  have hne : (Finset.univ : Finset Z).Nonempty := ⟨⟨0, hZ0⟩, Finset.mem_univ _⟩
  let ν₀ := Finset.univ.inf' hne v
  have hν₀ : 0 < ν₀ := by
    obtain ⟨z, _, hz⟩ := Finset.exists_mem_eq_inf' hne v
    change 0 < Finset.univ.inf' hne v
    rw [hz]
    exact hv z
  refine ⟨δ₀, ν₀, hδ₀, hν₀, ?_⟩
  intro δ hδ negative x hx nu hnu hvnu sample
  let L : Vec d → PathLaw d := Viscous.livePathLawFor hd hg sample nu
  obtain ⟨_, hM⟩ := (Viscous.livePathLawFor_isViscousPathFamily hd hg sample nu).1
  have hgrid_prob := tight_time_grid_bound hM x m (R.val : ℤ) hmR hδ₀ heta
    (hstay negative x hx nu hnu) (p := ENNReal.ofReal p)
    (fun z hz y hy => hexit ⟨z, hz⟩ negative y hy nu
      (hvnu.trans (Finset.inf'_le v (Finset.mem_univ ⟨z, hz⟩))))
  have hδmon : {w : ContinuousPath (Vec d) | eta < SpontaneousStochasticity.Classical.pathModulus w T δ} ⊆
      {w | eta < SpontaneousStochasticity.Classical.pathModulus w T δ₀} :=
    fun w hw => hw.trans_le (tight_modulus_mono w T hδ)
  refine ((measure_mono (μ := (L x).toMeasure) hδmon).trans hgrid_prob).trans_lt ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hε.le (by positivity)]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by
    change ε + ((T : ℝ) / tightGridStep gamma c m k + 1) * p < 2 * ε
    linarith only [htail])

end SpontaneousStochasticity.Tight
