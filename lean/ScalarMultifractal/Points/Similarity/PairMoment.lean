module

public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.Prelim.Pullback.Measurable
public import ScalarMultifractal.Increments.Variation
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Exponents.Oscillation.Limit.Meas
import IntermittentField.Exponents.Projections.Face
import IntermittentField.Inviscid.MeasureProps.Props.Basic
import MatrixChaos.Spectra.Variational.Power
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Pair moments of order at most one and the mean-square deviation

Source: `sections/08-points.tex:56` (Step 5 of the proof of Proposition 8.1). For `0 < p ≤ 1` and a continuous `u`,
the pair moment `L_p = ⨍_W ⨍_W |u(x) - u(x')|^p` is at most twice the power `p` of the normalized `L²` deviation of
`u` on `W`. Conversely, if `W` is divided into `n` cubes, the square of the deviation on `W` is at most a constant
times `(n² L_p)^{2/p}` plus the mean of the squares of the deviations on the subcubes. The sampling argument of the
paper is replaced by the triangle inequality for the means over two subcubes, integrated at the power `p ≤ 1`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Section4.Support (normalizedL2On normalizedL2On_sq normalizedL2On_nonneg)
open scoped ENNReal

namespace ScalarMultifractal.Points

section Probability

variable {X : Type*} [MeasurableSpace X]

private theorem add_add_rpow_le (a b c : ℝ≥0∞) {r : ℝ} (hr : 0 ≤ r) :
    (a + b + c) ^ r ≤ 3 ^ r * (a ^ r + b ^ r + c ^ r) := by
  have h (x : ℝ≥0∞) (hx : x ^ r ≤ a ^ r + b ^ r + c ^ r) (h' : a + b + c ≤ 3 * x) :
      (a + b + c) ^ r ≤ 3 ^ r * (a ^ r + b ^ r + c ^ r) := by
    refine (ENNReal.rpow_le_rpow h' hr).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr]
    gcongr
  have e (x : ℝ≥0∞) : 3 * x = x + x + x := by ring
  rcases le_total a b with hab | hab
  · rcases le_total b c with hbc | hbc
    · exact h c le_add_self (by rw [e]; gcongr; exact hab.trans hbc)
    · exact h b (le_add_right le_add_self) (by rw [e]; gcongr)
  · rcases le_total a c with hac | hac
    · exact h c le_add_self (by rw [e]; gcongr; exact hab.trans hac)
    · exact h a (le_add_right le_self_add) (by rw [e]; gcongr)

private theorem measurable_dev {u : X → ℝ} (hu : Measurable u) (a p : ℝ) :
    Measurable fun x ↦ ENNReal.ofReal |u x - a| ^ p :=
  (ENNReal.measurable_ofReal.comp ((measurable_norm.comp (hu.sub_const a)))).pow_const p

private theorem measurable_pair {u : X → ℝ} (hu : Measurable u) (p : ℝ) :
    Measurable fun z : X × X ↦ ENNReal.ofReal |u z.1 - u z.2| ^ p :=
  (ENNReal.measurable_ofReal.comp (measurable_norm.comp
    ((hu.comp measurable_fst).sub (hu.comp measurable_snd)))).pow_const p

/-- Lyapunov's inequality for the deviation from a constant. -/
private theorem lintegral_dev_le {μ : Measure X} [IsProbabilityMeasure μ] {u : X → ℝ} (hu : Measurable u) (a : ℝ) {p : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) :
    ∫⁻ x, ENNReal.ofReal |u x - a| ^ p ∂μ ≤ (∫⁻ x, ENNReal.ofReal |u x - a| ^ (2 : ℝ) ∂μ) ^ (p / 2) := by
  have h := IntermittentField.ivprop_lintegral_rpow_le (P := μ) (measurable_dev hu a 2).aemeasurable
    (half_pos hp) (by linarith : p / 2 ≤ 1)
  simpa only [← ENNReal.rpow_mul, mul_div_cancel₀ p two_ne_zero] using h

/-- Two constants near which `u` stays under `μ` and `ν` are close, up to the pair moment. -/
private theorem abs_sub_rpow_le {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {u : X → ℝ}
    (hu : Measurable u) (a b : ℝ) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    ENNReal.ofReal |a - b| ^ p ≤ ∫⁻ x, ∫⁻ x', ENNReal.ofReal |u x - u x'| ^ p ∂ν ∂μ +
      (∫⁻ x, ENNReal.ofReal |u x - a| ^ (2 : ℝ) ∂μ) ^ (p / 2) +
        (∫⁻ x, ENNReal.ofReal |u x - b| ^ (2 : ℝ) ∂ν) ^ (p / 2) := by
  have hpt (x x' : X) : ENNReal.ofReal |a - b| ^ p ≤ ENNReal.ofReal |u x - u x'| ^ p + ENNReal.ofReal |u x - a| ^ p +
      ENNReal.ofReal |u x' - b| ^ p := by
    have h : |a - b| ≤ |u x - u x'| + |u x - a| + |u x' - b| := by
      have h1 := abs_add_le ((u x - u x') - (u x - a)) (u x' - b)
      have h2 := abs_sub (u x - u x') (u x - a)
      rw [show u x - u x' - (u x - a) + (u x' - b) = a - b by ring] at h1
      linarith
    refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h) hp.le).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (abs_nonneg _), ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hp.le hp1).trans
      (add_le_add_left (ENNReal.rpow_add_le_add_rpow _ _ hp.le hp1) _)
  calc ENNReal.ofReal |a - b| ^ p = ∫⁻ _, ∫⁻ _, ENNReal.ofReal |a - b| ^ p ∂ν ∂μ := by simp
    _ ≤ ∫⁻ x, ∫⁻ x', (ENNReal.ofReal |u x - u x'| ^ p + ENNReal.ofReal |u x - a| ^ p +
          ENNReal.ofReal |u x' - b| ^ p) ∂ν ∂μ := lintegral_mono fun x ↦ lintegral_mono fun x' ↦ hpt x x'
    _ = ∫⁻ x, ∫⁻ x', ENNReal.ofReal |u x - u x'| ^ p ∂ν ∂μ + ∫⁻ x, ENNReal.ofReal |u x - a| ^ p ∂μ +
          ∫⁻ x, ENNReal.ofReal |u x - b| ^ p ∂ν := by
        have h1 (x : X) : ∫⁻ x', (ENNReal.ofReal |u x - u x'| ^ p + ENNReal.ofReal |u x - a| ^ p +
            ENNReal.ofReal |u x' - b| ^ p) ∂ν = (∫⁻ x', ENNReal.ofReal |u x - u x'| ^ p ∂ν +
              ENNReal.ofReal |u x - a| ^ p) + ∫⁻ x', ENNReal.ofReal |u x' - b| ^ p ∂ν := by
          rw [lintegral_add_right _ (measurable_dev hu b p), lintegral_add_right _ measurable_const]
          simp
        simp_rw [h1]
        rw [lintegral_add_right _ measurable_const, lintegral_add_right _ (measurable_dev hu a p)]
        simp
    _ ≤ _ := by
        gcongr
        · exact lintegral_dev_le hu a hp hp1
        · exact lintegral_dev_le hu b hp hp1

/-- The second pair moment of two measures, from the pair moment of order `p` and the deviations. -/
private theorem pair_two_le {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {u : X → ℝ}
    (hu : Measurable u) (a b : ℝ) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    ∫⁻ x, ∫⁻ x', ENNReal.ofReal |u x - u x'| ^ (2 : ℝ) ∂ν ∂μ ≤ 3 ^ (2 : ℝ) * (1 + 3 ^ (2 / p)) *
      ((∫⁻ x, ∫⁻ x', ENNReal.ofReal |u x - u x'| ^ p ∂ν ∂μ) ^ (2 / p) +
        ∫⁻ x, ENNReal.ofReal |u x - a| ^ (2 : ℝ) ∂μ + ∫⁻ x, ENNReal.ofReal |u x - b| ^ (2 : ℝ) ∂ν) := by
  set D := ∫⁻ x, ∫⁻ x', ENNReal.ofReal |u x - u x'| ^ p ∂ν ∂μ
  set s := ∫⁻ x, ENNReal.ofReal |u x - a| ^ (2 : ℝ) ∂μ with hs
  set t := ∫⁻ x, ENNReal.ofReal |u x - b| ^ (2 : ℝ) ∂ν with ht
  have hr : 0 ≤ 2 / p := by positivity
  have hab : ENNReal.ofReal |a - b| ^ (2 : ℝ) ≤ 3 ^ (2 / p) * (D ^ (2 / p) + s + t) := by
    have h := (ENNReal.rpow_le_rpow (abs_sub_rpow_le (μ := μ) (ν := ν) hu a b hp hp1) hr).trans
      (add_add_rpow_le _ _ _ hr)
    have e : p / 2 * (2 / p) = 1 := by field_simp
    rwa [← ENNReal.rpow_mul, mul_div_cancel₀ 2 hp.ne', ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, e, ENNReal.rpow_one,
      ENNReal.rpow_one] at h
  have hpt (x x' : X) : ENNReal.ofReal |u x - u x'| ^ (2 : ℝ) ≤ 3 ^ (2 : ℝ) * (ENNReal.ofReal |u x - a| ^ (2 : ℝ) +
      ENNReal.ofReal |a - b| ^ (2 : ℝ) + ENNReal.ofReal |u x' - b| ^ (2 : ℝ)) := by
    have h : |u x - u x'| ≤ |u x - a| + |a - b| + |u x' - b| := by
      have h1 := abs_sub ((u x - a) + (a - b)) (u x' - b)
      have h2 := abs_add_le (u x - a) (a - b)
      rw [show u x - a + (a - b) - (u x' - b) = u x - u x' by ring] at h1
      linarith
    refine le_trans (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h) zero_le_two) ?_
    rw [ENNReal.ofReal_add (by positivity) (abs_nonneg _), ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact add_add_rpow_le _ _ _ zero_le_two
  calc ∫⁻ x, ∫⁻ x', ENNReal.ofReal |u x - u x'| ^ (2 : ℝ) ∂ν ∂μ
      ≤ ∫⁻ x, ∫⁻ x', 3 ^ (2 : ℝ) * (ENNReal.ofReal |u x - a| ^ (2 : ℝ) + ENNReal.ofReal |a - b| ^ (2 : ℝ) +
          ENNReal.ofReal |u x' - b| ^ (2 : ℝ)) ∂ν ∂μ := lintegral_mono fun x ↦ lintegral_mono fun x' ↦ hpt x x'
    _ = 3 ^ (2 : ℝ) * (s + ENNReal.ofReal |a - b| ^ (2 : ℝ) + t) := by
        have h1 (x : X) : ∫⁻ x', 3 ^ (2 : ℝ) * (ENNReal.ofReal |u x - a| ^ (2 : ℝ) + ENNReal.ofReal |a - b| ^ (2 : ℝ) +
            ENNReal.ofReal |u x' - b| ^ (2 : ℝ)) ∂ν = 3 ^ (2 : ℝ) * (ENNReal.ofReal |u x - a| ^ (2 : ℝ) +
              (ENNReal.ofReal |a - b| ^ (2 : ℝ) + t)) := by
          rw [lintegral_const_mul' _ _ (by simp), lintegral_add_right _ (measurable_dev hu b 2), ← ht]
          simp [add_assoc]
        simp_rw [h1]
        rw [lintegral_const_mul' _ _ (by simp), lintegral_add_right _ measurable_const, ← hs]
        simp [add_assoc]
    _ ≤ 3 ^ (2 : ℝ) * ((D ^ (2 / p) + s + t) + 3 ^ (2 / p) * (D ^ (2 / p) + s + t)) := by
        refine mul_le_mul_right ?_ _
        calc s + ENNReal.ofReal |a - b| ^ (2 : ℝ) + t = (s + t) + ENNReal.ofReal |a - b| ^ (2 : ℝ) := by ring
          _ ≤ (D ^ (2 / p) + s + t) + 3 ^ (2 / p) * (D ^ (2 / p) + s + t) := by
              refine add_le_add ?_ hab
              rw [add_assoc]
              exact le_add_self
    _ = _ := by ring

end Probability

variable {d : ℕ}

/-- The normalized Lebesgue measure of a cube. -/
private noncomputable def cubeProb (c : Vec d) (n : ℤ) : Measure (Vec d) :=
  (volume (cube c n))⁻¹ • volume.restrict (cube c n)

private instance (c : Vec d) (n : ℤ) : IsProbabilityMeasure (cubeProb c n) :=
  Increments.isProbabilityMeasure_cube c n

/-- The square of the deviation on a cube as a mean. -/
private theorem sq_deviation_eq {u : Vec d → ℝ} (hu : Continuous u) (c : Vec d) (n : ℤ) :
    ENNReal.ofReal (normalizedL2On (cube c n) fun x ↦ u x - volumeAverage (cube c n) u) ^ (2 : ℝ) =
      ∫⁻ x, ENNReal.ofReal |u x - volumeAverage (cube c n) u| ^ (2 : ℝ) ∂cubeProb c n := by
  have h : MemLp (fun x ↦ u x - volumeAverage (cube c n) u) 2 (volume.restrict (cube c n)) :=
    IntermittentField.exosc_memLp_of_continuous (measurableSet_cube _ _) (cube_isDomain c n).2.1 (by fun_prop)
  exact (Increments.lintegral_sq_eq h).symm

/-- The integral of the pair increments over two cubes of one volume, normalized. -/
private theorem lintegral_pair_eq (F : Vec d → Vec d → ℝ≥0∞) (c c' : Vec d) (n n' : ℤ) :
    ∫⁻ x, ∫⁻ x', F x x' ∂cubeProb c' n' ∂cubeProb c n =
      (volume (cube c n))⁻¹ * ((volume (cube c' n'))⁻¹ * ∫⁻ x in cube c n, ∫⁻ x' in cube c' n', F x x') := by
  simp only [cubeProb, lintegral_smul_measure, smul_eq_mul]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (volume_cube_pos c' n').ne')]

/-- **The upper bound for the pair moment.** -/
theorem pairMean_le {u : Vec d → ℝ} (hu : Continuous u) (c : Vec d) (n : ℤ) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    Increments.pairMean u p (cube c n) ≤
      2 * ENNReal.ofReal (normalizedL2On (cube c n) fun x ↦ u x - volumeAverage (cube c n) u) ^ p := by
  set a := volumeAverage (cube c n) u with ha
  have hpt (x x' : Vec d) : ENNReal.ofReal |u x - u x'| ^ p ≤
      ENNReal.ofReal |u x - a| ^ p + ENNReal.ofReal |u x' - a| ^ p := by
    have h : |u x - u x'| ≤ |u x - a| + |u x' - a| := by
      have h1 := abs_sub (u x - a) (u x' - a)
      rwa [show u x - a - (u x' - a) = u x - u x' by ring] at h1
    refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h) hp.le).trans ?_
    rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact ENNReal.rpow_add_le_add_rpow _ _ hp.le hp1
  have hdev : ∫⁻ x, ENNReal.ofReal |u x - a| ^ p ∂cubeProb c n ≤
      ENNReal.ofReal (normalizedL2On (cube c n) fun x ↦ u x - a) ^ p := by
    refine (lintegral_dev_le hu.measurable a hp hp1).trans_eq ?_
    rw [ha, ← sq_deviation_eq hu, ← ENNReal.rpow_mul, mul_div_cancel₀ p two_ne_zero]
  calc Increments.pairMean u p (cube c n)
      = ∫⁻ x, ∫⁻ x', ENNReal.ofReal |u x - u x'| ^ p ∂cubeProb c n ∂cubeProb c n :=
        (lintegral_pair_eq (fun x x' ↦ ENNReal.ofReal |u x - u x'| ^ p) c c n n).symm
    _ ≤ ∫⁻ x, ∫⁻ x', (ENNReal.ofReal |u x - a| ^ p + ENNReal.ofReal |u x' - a| ^ p) ∂cubeProb c n ∂cubeProb c n :=
        lintegral_mono fun x ↦ lintegral_mono fun x' ↦ hpt x x'
    _ = 2 * ∫⁻ x, ENNReal.ofReal |u x - a| ^ p ∂cubeProb c n := by
        have h1 (x : Vec d) : ∫⁻ x', (ENNReal.ofReal |u x - a| ^ p + ENNReal.ofReal |u x' - a| ^ p) ∂cubeProb c n =
            ENNReal.ofReal |u x - a| ^ p + ∫⁻ x', ENNReal.ofReal |u x' - a| ^ p ∂cubeProb c n := by
          rw [lintegral_add_left measurable_const]; simp
        simp_rw [h1]
        rw [lintegral_add_right _ measurable_const, two_mul]
        simp
    _ ≤ _ := by gcongr

/-- **The lower bound for the pair moment.** The cube `W = c + □_n` is divided into its `N = 3^{d(n-k)}` subcubes of scale
`k`: `σ_W² ≤ K ((N² L_p)^{2/p} + N⁻¹ ∑ σ_R²)`, with `K` depending only on `p`. -/
theorem sq_deviation_le {u : Vec d → ℝ} (hu : Continuous u) (c : Vec d) {k n : ℤ} (hk : k ≤ n) {p : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) :
    ENNReal.ofReal (normalizedL2On (cube c n) fun x ↦ u x - volumeAverage (cube c n) u) ^ (2 : ℝ) ≤
      2 * (3 ^ (2 : ℝ) * (1 + 3 ^ (2 / p))) *
        ((((finite_cellIndex d k n).toFinset.card : ℝ≥0∞) ^ 2 * Increments.pairMean u p (cube c n)) ^ (2 / p) +
          ((finite_cellIndex d k n).toFinset.card : ℝ≥0∞)⁻¹ * ∑ y ∈ (finite_cellIndex d k n).toFinset,
            ENNReal.ofReal (normalizedL2On (cube (c + latticePt k y) k) fun x ↦
              u x - volumeAverage (cube (c + latticePt k y) k) u) ^ (2 : ℝ)) := by
  set S := (finite_cellIndex d k n).toFinset with hS
  set R : (Fin d → ℤ) → Set (Vec d) := fun y ↦ cube (c + latticePt k y) k with hR
  obtain ⟨hdisj, -, hcov⟩ := cube_cellPartition hk c
  have hmem {y : Fin d → ℤ} (hy : y ∈ (S : Set (Fin d → ℤ))) : y ∈ cellIndex d k n := by simpa [hS] using hy
  have hcov' : cube c n =ᵐ[volume] ⋃ y ∈ S, R y := by
    have e : (⋃ y ∈ S, R y) = ⋃ y ∈ cellIndex d k n, cube (c + (3 : ℝ) ^ k • fun i ↦ (y i : ℝ)) k := by
      simp only [hS, Set.Finite.mem_toFinset]
      rfl
    rw [e]
    exact hcov
  have hdisj' : (S : Set (Fin d → ℤ)).PairwiseDisjoint R := fun y hy z hz hne ↦ hdisj (hmem hy) (hmem hz) hne
  have hint (f : Vec d → ℝ≥0∞) : ∫⁻ x in cube c n, f x = ∑ y ∈ S, ∫⁻ x in R y, f x := by
    rw [setLIntegral_congr hcov', lintegral_biUnion_finset hdisj' fun y _ ↦ measurableSet_cube _ _]
  set v := volume (cube c k) with hv
  have hvR (y : Fin d → ℤ) : volume (R y) = v := by simp only [hR, hv, cube, measure_vadd]
  have hv0 : v ≠ 0 := (volume_cube_pos c k).ne'
  have hvt : v ≠ ⊤ := (volume_cube_lt_top c k).ne
  set N : ℝ≥0∞ := (S.card : ℝ≥0∞) with hN
  have hvW : volume (cube c n) = N * v := by
    have h := hint fun _ ↦ 1
    simpa [hvR, hN] using h
  have hN0 : N ≠ 0 := fun h ↦ (volume_cube_pos c n).ne' (by rw [hvW, h, zero_mul])
  have hNt : N ≠ ⊤ := ENNReal.natCast_ne_top _
  have hN1 : N⁻¹ ≤ 1 := ENNReal.inv_le_one.2 (by
    rw [hN] at hN0 ⊢
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by exact_mod_cast hN0))
  -- the pair moments of `W` are means of those of the pairs of subcubes
  set D : ℝ → (Fin d → ℤ) → (Fin d → ℤ) → ℝ≥0∞ := fun r y z ↦
    ∫⁻ x, ∫⁻ x', ENNReal.ofReal |u x - u x'| ^ r ∂cubeProb (c + latticePt k z) k ∂cubeProb (c + latticePt k y) k with hD
  have hpair (r : ℝ) : N ^ 2 * Increments.pairMean u r (cube c n) = ∑ y ∈ S, ∑ z ∈ S, D r y z := by
    have h1 : ∫⁻ x in cube c n, ∫⁻ x' in cube c n, ENNReal.ofReal |u x - u x'| ^ r =
        ∑ y ∈ S, ∑ z ∈ S, ∫⁻ x in R y, ∫⁻ x' in R z, ENNReal.ofReal |u x - u x'| ^ r := by
      rw [hint]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp_rw [hint fun x' ↦ ENNReal.ofReal |u _ - u x'| ^ r]
      exact lintegral_finsetSum _ fun z _ ↦ (measurable_pair hu.measurable r).lintegral_prod_right'
    have h2 (y z : Fin d → ℤ) : D r y z = v⁻¹ * v⁻¹ * ∫⁻ x in R y, ∫⁻ x' in R z, ENNReal.ofReal |u x - u x'| ^ r := by
      rw [← hvR y]
      conv_rhs => rw [hvR y, ← hvR y]
      rw [hD]
      beta_reduce
      rw [lintegral_pair_eq fun x x' ↦ ENNReal.ofReal |u x - u x'| ^ r, mul_assoc]
      congr 2
      rw [hvR y]
      exact congrArg _ (hvR z)
    rw [Increments.pairMean, h1, hvW, ENNReal.mul_inv (Or.inl hN0) (Or.inl hNt)]
    simp_rw [h2, ← Finset.mul_sum]
    calc _ = (N * N⁻¹) * (N * N⁻¹) * (v⁻¹ * v⁻¹ * ∑ y ∈ S, ∑ z ∈ S, ∫⁻ x in R y, ∫⁻ x' in R z,
          ENNReal.ofReal |u x - u x'| ^ r) := by ring
      _ = _ := by rw [ENNReal.mul_inv_cancel hN0 hNt, one_mul, one_mul]
  have hr : 1 ≤ 2 / p := by rw [le_div_iff₀ hp]; linarith
  set s : (Fin d → ℤ) → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (normalizedL2On (cube (c + latticePt k y) k) fun x ↦
    u x - volumeAverage (cube (c + latticePt k y) k) u) ^ (2 : ℝ) with hs
  set K : ℝ≥0∞ := 3 ^ (2 : ℝ) * (1 + 3 ^ (2 / p)) with hK
  have hcell (y z : Fin d → ℤ) : D 2 y z ≤ K * (D p y z ^ (2 / p) + s y + s z) := by
    have h := pair_two_le (μ := cubeProb (c + latticePt k y) k) (ν := cubeProb (c + latticePt k z) k) hu.measurable
      (volumeAverage (cube (c + latticePt k y) k) u) (volumeAverage (cube (c + latticePt k z) k) u) hp hp1
    rwa [← sq_deviation_eq hu, ← sq_deviation_eq hu] at h
  have hdev : ENNReal.ofReal (normalizedL2On (cube c n) fun x ↦ u x - volumeAverage (cube c n) u) ^ (2 : ℝ) ≤
      Increments.pairMean u 2 (cube c n) := by
    have h := Increments.sum_normalizedL2On_rpow_le hu two_pos {()} (fun _ ↦ c) n fun _ ↦ 1
    simpa using h
  have hpow : ∑ y ∈ S, ∑ z ∈ S, D p y z ^ (2 / p) ≤ (∑ y ∈ S, ∑ z ∈ S, D p y z) ^ (2 / p) := by
    have h (f : (Fin d → ℤ) → ℝ≥0∞) : ∑ y ∈ S, f y ^ (2 / p) ≤ (∑ y ∈ S, f y) ^ (2 / p) := by
      simpa only [one_mul, ENNReal.rpow_one] using MatrixChaos.Spectra.sum_partition_rpow_le S f 1 (2 / p) hr
    exact (Finset.sum_le_sum fun y _ ↦ h _).trans (h _)
  have hsum : ∑ y ∈ S, ∑ z ∈ S, (D p y z ^ (2 / p) + s y + s z) =
      ∑ y ∈ S, ∑ z ∈ S, D p y z ^ (2 / p) + 2 * (N * ∑ y ∈ S, s y) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← hN]
    ring
  have hL : Increments.pairMean u 2 (cube c n) = N⁻¹ * N⁻¹ * ∑ y ∈ S, ∑ z ∈ S, D 2 y z := by
    rw [← hpair 2, ← mul_assoc, pow_two]
    rw [show N⁻¹ * N⁻¹ * (N * N) = (N⁻¹ * N) * (N⁻¹ * N) by ring, ENNReal.inv_mul_cancel hN0 hNt, one_mul, one_mul]
  refine hdev.trans ?_
  rw [hL, hpair p]
  calc N⁻¹ * N⁻¹ * ∑ y ∈ S, ∑ z ∈ S, D 2 y z
      ≤ N⁻¹ * N⁻¹ * ∑ y ∈ S, ∑ z ∈ S, K * (D p y z ^ (2 / p) + s y + s z) := by
        gcongr with y _ z _
        exact hcell y z
    _ = K * (N⁻¹ * N⁻¹ * ∑ y ∈ S, ∑ z ∈ S, D p y z ^ (2 / p) + 2 * ((N⁻¹ * N) * (N⁻¹ * ∑ y ∈ S, s y))) := by
        simp_rw [← Finset.mul_sum]
        rw [hsum]
        ring
    _ ≤ K * (1 * 1 * (∑ y ∈ S, ∑ z ∈ S, D p y z) ^ (2 / p) + 2 * (N⁻¹ * ∑ y ∈ S, s y)) := by
        rw [ENNReal.inv_mul_cancel hN0 hNt, one_mul]
        gcongr
    _ ≤ K * (2 * (∑ y ∈ S, ∑ z ∈ S, D p y z) ^ (2 / p) + 2 * (N⁻¹ * ∑ y ∈ S, s y)) := by
        rw [one_mul, one_mul]
        gcongr
        exact le_mul_of_one_le_left zero_le one_le_two
    _ = _ := by ring

end ScalarMultifractal.Points
