module

public import MatrixChaos.Frozen.Defs.IsSepChaosLimit
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.frobNorm
import MatrixChaos.Separable.Radon1b.Limit
import MatrixChaos.Separable.Radon1.Mass
import MatrixChaos.Separable.Radon1.Correction
import MatrixChaos.Frozen.exists_smooth_version_sepChaos
import MatrixChaos.Frozen.SatisfiesK2_apply_zero
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Positive probability of infinite local variation

The aligned test pairings grow on the event supplied by the length martingale.
-/

public section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace Metric Set Matrix
open scoped NNReal ENNReal Topology

namespace MatrixChaos.Separable

/-- The test fields used to measure the variation on a fixed compact support. -/
@[expose] def radonUnitTests {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) :=
  {Ψ : Fin d → Fin d → TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤ //
    (∀ i j, tsupport (Ψ i j) ⊆ K) ∧ ∀ x, frobNorm (testMatrix Ψ x) ≤ 1}

/-- The extended total variation detected by smooth tests supported in `K`. -/
@[expose] noncomputable def radonVariation {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (M : Distribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) (Matrix (Fin d) (Fin d) ℝ) ⊤) : ℝ≥0∞ :=
  ⨆ Ψ : radonUnitTests K, ‖matPairing Ψ.val M‖ₑ

private theorem radon_cutoff_ball {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r) :
    ∃ χ : TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤, tsupport χ ⊆ closedBall x (r / 2) ∧
      (∀ y, 0 ≤ χ y) ∧ (∀ y, |χ y| ≤ 1) ∧
      ∀ y ∈ closedBall x (r / 4), χ y = 1 := by
  let b : ContDiffBump x := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let χ : TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤ :=
    ⟨b, b.contDiff, b.hasCompactSupport, subset_univ _⟩
  refine ⟨χ, ?_, fun _ => b.nonneg, fun y => ?_, fun y hy => b.one_of_mem_closedBall hy⟩
  · change tsupport (⇑b) ⊆ _
    rw [b.tsupport_eq]
  · change |b y| ≤ 1
    rw [abs_of_nonneg b.nonneg]
    exact b.le_one

/-- Every closed ball of positive radius detects infinite variation with positive probability. -/
theorem measure_radonVariation_closedBall_eq_top_pos {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 β : ℝ}
    {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk : SatisfiesK2 k₀ 1 φ)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (hβ : β ≠ 0)
    (hα : β ^ 2 * tensorC σS2 σΩ2 < d) 
    {M : Ω → Distribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) (Matrix (Fin d) (Fin d) ℝ) ⊤}
    (hM : IsSepChaosLimit hX β M) (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    0 < P {ω | radonVariation (closedBall x r) (M ω) = ⊤} := by
  obtain ⟨E, hE, hs, hdet, _⟩ := exists_smooth_version_sepChaos hd hS hΩ hne hk hX β
  obtain ⟨χ, hχK, hχ₀, hχ₁, hχD⟩ := radon_cutoff_ball (x := x) hr
  obtain ⟨j, hj⟩ := RandDist.subset_supportBall χ.hasCompactSupport
  have hd' : 0 < d := by omega
  let e : Fin d → ℝ := Pi.single ⟨0, hd'⟩ 1
  have he : e ⬝ᵥ e = 1 := by
    classical
    simp [e, dotProduct, Pi.single_apply]
  let D := closedBall x (r / 4)
  have hD : IsCompact D := isCompact_closedBall _ _
  have hDv : 0 < volume D := measure_closedBall_pos volume x (by positivity)
  have hk₁ : k₀ 0 = 1 := hk.apply_zero hd
  let a := β ^ 2 * tensorAExp d σS2 σΩ2 1
  have ha : 0 < a := radon_lengthExponent_pos hd hS hΩ hne hβ
  have hmass := measure_radonLength_mass_eventually_ge_exp_pos
    hd hS hΩ hne hk hk₁ hE hβ hα he hD hDv
  have hcorr := (ae_tendsto_radonAligned_correction hd hS hΩ hne hk hk₁ hE hM hα
    hs hdet χ hχ₁ j hj).2
  refine hmass.trans_le (measure_mono_ae ?_)
  filter_upwards [hcorr] with ω hR hω
  let Ψ (n : ℕ) := radonAlignedTest χ (E n ω) hd' (hs n ω) (hdet n ω)
  let V := radonVariation (closedBall x r) (M ω)
  have htest (n : ℕ) : Ψ n ∈ {Φ | (∀ i j, tsupport (Φ i j) ⊆ closedBall x r) ∧
      ∀ y, frobNorm (testMatrix Φ y) ≤ 1} :=
    ⟨fun i j => (tsupport_radonAlignedTest_subset _ _ _ _ _ _ _).trans
      (hχK.trans (closedBall_subset_closedBall (by linarith))),
      fun y => (frobNorm_radonAlignedTest _ _ _ _ _ _).trans_le (hχ₁ y)⟩
  have hle (n : ℕ) : ‖matPairing (Ψ n) (M ω)‖ₑ ≤ V :=
    le_iSup (fun Φ : radonUnitTests (closedBall x r) => ‖matPairing Φ.val (M ω)‖ₑ) ⟨Ψ n, htest n⟩
  by_contra hV
  change V ≠ ⊤ at hV
  have hupper (n : ℕ) : matPairing (Ψ n) (M ω) ≤ V.toReal := by
    refine le_trans (le_abs_self _) ?_
    have h := ENNReal.toReal_mono hV (hle n)
    simpa only [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using h
  have hexp : Tendsto (fun n : ℕ => Real.exp (a * n / 2)) atTop atTop := by
    apply Real.tendsto_exp_atTop.comp
    simpa only [div_eq_mul_inv, mul_right_comm a] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (half_pos ha)
  have hR' : ∀ᶠ n : ℕ in atTop,
      -1 < matPairing (Ψ n) (M ω) - ∫ y, χ y * frobNorm (E n ω y) :=
    hR.eventually (eventually_gt_nhds (by norm_num))
  obtain ⟨n, hn, hRn, hen⟩ := (hω.and (hR'.and
    (hexp.eventually (eventually_gt_atTop (V.toReal + 1))))).exists
  have hcont : Continuous (E n ω) :=
    continuous_pi fun i => continuous_pi fun j' => (hs n ω i j').continuous
  have hlen := (setIntegral_radonLength_le_aligned χ (E n ω) hcont hD hχ₀ hχD he).2.2
  change Real.exp (a * n / 2) ≤ ∫ y in D, euclidNorm (E n ω y *ᵥ e) at hn
  linarith only [hn, hRn, hen, hlen, hupper n]

end MatrixChaos.Separable
