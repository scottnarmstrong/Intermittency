module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.sphereProb
public import LagrangianIntermittency.Frozen.Defs.inviscidResolvent
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Block.Remainders.Columns
import IntermittentField.Exponents.Dimension.Sphere
import ScalarMultifractal.Forced.UpperRate.Version

/-!
# The increments of the forced scalar as random variables

`sections/02-results.tex:269-272` and `sections/14-forced.tex:106-116`. The integrals
`∫ χ(x) |θ(x + rv) - θ(x)|^p dx`, their supremum over the directions `v` and their average `X_p(r)`
over the sphere are measurable for the completed law and have finite means. The averages over the
sphere and over the axes are at most the supremum over the directions.
-/

public section

open MeasureTheory Homogenization TopologicalSpace Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField LagrangianIntermittency
open scoped ENNReal

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- The increments of a continuous function are continuous in the direction and the point. -/
private theorem continuous_increment {u : Vec d → ℝ} (hu : Continuous u) (r : ℝ) {p : ℝ}
    (hp : 0 ≤ p) :
    Continuous fun q : Vec d × Vec d ↦ |u (q.2 + r • q.1) - u q.2| ^ p :=
  (show Continuous fun q : Vec d × Vec d ↦ |u (q.2 + r • q.1) - u q.2| by fun_prop).rpow_const
    fun _ ↦ Or.inr hp

private theorem continuous_sphere_ofLp :
    Continuous fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ WithLp.ofLp v.1 :=
  (PiLp.continuous_ofLp 2 _).comp continuous_subtype_val

/-- The increments with a nonnegative window, as a lower integral and as an integral. -/
theorem lintegral_window_increment_eq {u χ : Vec d → ℝ} (hu : Continuous u) (hχ : Continuous χ)
    (hχc : HasCompactSupport χ) (h0 : ∀ x, 0 ≤ χ x) (r : ℝ) (v : Vec d) {p : ℝ} (hp : 0 ≤ p) :
    ∫⁻ x, ENNReal.ofReal (χ x) * ENNReal.ofReal (|u (x + r • v) - u x| ^ p) =
      ENNReal.ofReal (∫ x, χ x * |u (x + r • v) - u x| ^ p) := by
  have hc : Continuous fun x ↦ |u (x + r • v) - u x| ^ p :=
    (continuous_increment hu r hp).comp (by fun_prop : Continuous fun x : Vec d ↦ (v, x))
  have hi : Integrable fun x ↦ χ x * |u (x + r • v) - u x| ^ p :=
    (hχ.mul hc).integrable_of_hasCompactSupport hχc.mul_right
  rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x ↦ mul_nonneg (h0 x) (by positivity))]
  exact lintegral_congr fun x ↦ (ENNReal.ofReal_mul (h0 x)).symm

/-- The averages of the increments over the sphere and over the axes are at most the supremum over
the directions. -/
theorem lintegral_increment_average_le_iSup (hd : 0 < d) {u χ : Vec d → ℝ} (hu : Continuous u)
    (hχ : Continuous χ)
    (r : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    let S := ⨆ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∫⁻ x, ENNReal.ofReal (χ x) * ENNReal.ofReal (|u (x + r • WithLp.ofLp v.1) - u x| ^ p)
    ∫⁻ x, ENNReal.ofReal (χ x) * ∫⁻ v, ENNReal.ofReal
      (|u (x + r • WithLp.ofLp (v : EuclideanSpace ℝ (Fin d))) - u x| ^ p) ∂sphereProb d ≤ S ∧
    ∫⁻ x, ENNReal.ofReal (χ x) * ((d : ℝ≥0∞)⁻¹ * ∑ i : Fin d,
      ENNReal.ofReal (|u (x + r • (Pi.single i 1 : Vec d)) - u x| ^ p)) ≤ S := by
  intro S
  have := Dimension.isProbabilityMeasure_sphereProb hd
  have hc := continuous_increment hu r hp
  constructor
  · have hm : Measurable fun q : Vec d × Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ENNReal.ofReal (|u (q.1 + r • WithLp.ofLp q.2.1) - u q.1| ^ p) :=
      (hc.comp ((continuous_sphere_ofLp.comp continuous_snd).prodMk
        continuous_fst)).measurable.ennreal_ofReal
    calc _ = ∫⁻ x, ∫⁻ v, ENNReal.ofReal (χ x) * ENNReal.ofReal
          (|u (x + r • WithLp.ofLp (v : EuclideanSpace ℝ (Fin d))) - u x| ^ p) ∂sphereProb d :=
          lintegral_congr fun x ↦ (lintegral_const_mul _ (hm.comp measurable_prodMk_left)).symm
      _ = ∫⁻ v, (∫⁻ x, ENNReal.ofReal (χ x) * ENNReal.ofReal
          (|u (x + r • WithLp.ofLp (v : EuclideanSpace ℝ (Fin d))) - u x| ^ p)) ∂sphereProb d :=
          lintegral_lintegral_swap ((hχ.measurable.ennreal_ofReal.comp measurable_fst).mul
            hm).aemeasurable
      _ ≤ ∫⁻ _, S ∂sphereProb d := lintegral_mono fun v ↦
        le_iSup (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          ∫⁻ x, ENNReal.ofReal (χ x) * ENNReal.ofReal (|u (x + r • WithLp.ofLp v.1) - u x| ^ p)) v
      _ = S := by rw [lintegral_const, measure_univ, mul_one]
  · have hm (i : Fin d) : Measurable fun x ↦ ENNReal.ofReal (χ x) *
        ENNReal.ofReal (|u (x + r • (Pi.single i 1 : Vec d)) - u x| ^ p) :=
      hχ.measurable.ennreal_ofReal.mul (hc.comp (by fun_prop :
        Continuous fun x : Vec d ↦ ((Pi.single i 1 : Vec d), x))).measurable.ennreal_ofReal
    have hS (i : Fin d) : ∫⁻ x, ENNReal.ofReal (χ x) *
        ENNReal.ofReal (|u (x + r • (Pi.single i 1 : Vec d)) - u x| ^ p) ≤ S :=
      le_iSup (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ∫⁻ x, ENNReal.ofReal (χ x) * ENNReal.ofReal (|u (x + r • WithLp.ofLp v.1) - u x| ^ p))
        ⟨EuclideanSpace.single i 1, by simp⟩
    calc _ = (d : ℝ≥0∞)⁻¹ * ∑ i : Fin d, ∫⁻ x, ENNReal.ofReal (χ x) *
          ENNReal.ofReal (|u (x + r • (Pi.single i 1 : Vec d)) - u x| ^ p) := by
          rw [← lintegral_finsetSum _ fun i _ ↦ hm i,
            ← lintegral_const_mul _ (Finset.measurable_fun_sum _ fun i _ ↦ hm i)]
          exact lintegral_congr fun x ↦ by rw [mul_left_comm, Finset.mul_sum]
      _ ≤ (d : ℝ≥0∞)⁻¹ * (d * S) := by
          refine mul_le_mul' le_rfl ((Finset.sum_le_sum fun i _ ↦ hS i).trans_eq ?_)
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = S := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hd.ne')
            (ENNReal.natCast_ne_top d), one_mul]

/-- The increments of a jointly measurable family of continuous functions are measurable, for one
direction, for the supremum over the directions and for the average over the sphere. -/
private theorem measurable_increments (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    {u : Ω → Vec d → ℝ}
    (hu : Measurable (Function.uncurry u)) (huc : ∀ ω, Continuous (u ω)) {χ : Vec d → ℝ}
    (hχ : Continuous χ)
    (hχc : HasCompactSupport χ) (h0 : ∀ x, 0 ≤ χ x) (r : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    (∀ v : Vec d, Measurable fun ω ↦
      ∫⁻ x, ENNReal.ofReal (χ x) * ENNReal.ofReal (|u ω (x + r • v) - u ω x| ^ p)) ∧
    (Measurable fun ω ↦ ⨆ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∫⁻ x, ENNReal.ofReal (χ x) * ENNReal.ofReal (|u ω (x + r • WithLp.ofLp v.1) - u ω x| ^ p)) ∧
    Measurable fun ω ↦ ∫⁻ x, ENNReal.ofReal (χ x) * ∫⁻ v, ENNReal.ofReal
      (|u ω (x + r • WithLp.ofLp (v : EuclideanSpace ℝ (Fin d))) - u ω x| ^ p) ∂sphereProb d := by
  have hm : Measurable fun q : (Ω × Vec d) × Vec d ↦
    ENNReal.ofReal (|u q.1.1 (q.1.2 + r • q.2) - u q.1.1 q.1.2| ^ p) := by
    have h1 : Measurable fun q : (Ω × Vec d) × Vec d ↦ u q.1.1 (q.1.2 + r • q.2) :=
      hu.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).add (measurable_snd.const_smul r)))
    exact ((continuous_abs.measurable.comp (h1.sub (hu.comp measurable_fst))).pow_const
      p).ennreal_ofReal
  have hw : Measurable fun q : Ω × Vec d ↦ ENNReal.ofReal (χ q.2) :=
    hχ.measurable.ennreal_ofReal.comp measurable_snd
  have h1 (v : Vec d) : Measurable fun ω ↦
      ∫⁻ x, ENNReal.ofReal (χ x) * ENNReal.ofReal (|u ω (x + r • v) - u ω x| ^ p) :=
    (hw.mul (hm.comp (measurable_id.prodMk measurable_const))).lintegral_prod_right'
  refine ⟨h1, ?_, ?_⟩
  · obtain ⟨D, hDc, hD⟩ := exists_countable_dense (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    have := hDc.to_subtype
    convert Measurable.iSup fun v : D ↦ h1 (WithLp.ofLp v.1.1) using 2 with ω
    refine Eq.symm (hD.ciSup' (f := fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ∫⁻ x, ENNReal.ofReal (χ x) * ENNReal.ofReal (|u ω (x + r • WithLp.ofLp v.1) - u ω x| ^ p)) ?_)
    simp only [lintegral_window_increment_eq (huc ω) hχ hχc h0 r _ hp]
    have hs (v : Vec d) : ∫ x, χ x * |u ω (x + r • v) - u ω x| ^ p =
        ∫ x in tsupport χ, χ x * |u ω (x + r • v) - u ω x| ^ p :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]).symm
    simp only [hs]
    have hc : Continuous fun v : Vec d ↦ ∫ x in tsupport χ, χ x * |u ω (x + r • v) - u ω x| ^ p :=
      continuous_parametric_integral_of_continuous
        ((hχ.comp continuous_snd).mul (continuous_increment (huc ω) r hp)) hχc.isCompact
    exact ENNReal.continuous_ofReal.comp (hc.comp continuous_sphere_ofLp)
  · have := Dimension.isProbabilityMeasure_sphereProb hd
    have h2 : Measurable fun q : Ω × Vec d ↦ ∫⁻ v, ENNReal.ofReal
        (|u q.1 (q.2 + r • WithLp.ofLp (v : EuclideanSpace ℝ (Fin d))) - u q.1 q.2| ^ p)
          ∂sphereProb d :=
      (hm.comp
        (measurable_fst.prodMk (continuous_sphere_ofLp.measurable.comp
        measurable_snd))).lintegral_prod_right'
    exact (hw.mul h2).lintegral_prod_right'

/-- **The increments of the forced scalar are random variables with finite means**, for every order
`p ≥ 0` and every `r`: for one direction, for the supremum over the directions and for the average
`X_p(r)` over the sphere. -/
theorem forcedScalar_increments_aemeasurable (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ γ0 ≤ 1 / 32 ∧ ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar →
      ∀ lam : ℝ, 0 < lam → ∀ f : Vec d → ℝ, Continuous f → Tendsto f (cocompact (Vec d)) (𝓝 0) →
      ∀ hf : MemLp f 2 volume, ∀ θ : (ℤ → ShellField d) → Vec d → ℝ,
      (∀ᵐ ω ∂M.P.toMeasure, Continuous (θ ω) ∧ θ ω =ᵐ[volume] (inviscidResolvent hd hγ
        (ShellField.negateSequence ω) ⊤ lam (MemLp.toLp f (hf.restrict _)) : Vec d → ℝ)) →
      ∀ χ : Vec d → ℝ, Continuous χ → HasCompactSupport χ → (∀ x, 0 ≤ χ x) → ∀ p : ℝ, 0 ≤
        p → ∀ r : ℝ,
        let S : (ℤ → ShellField d) → ℝ≥0∞ :=
          fun ω ↦ ⨆ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          ∫⁻ x, ENNReal.ofReal (χ x) * ENNReal.ofReal (|θ ω (x + r • WithLp.ofLp v.1) - θ ω x| ^ p)
        let X : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ ∫⁻ x, ENNReal.ofReal (χ x) *
          ∫⁻ v, ENNReal.ofReal
          (|θ ω (x + r • WithLp.ofLp (v : EuclideanSpace ℝ (Fin d))) - θ ω x| ^ p) ∂sphereProb d
        (∀ v : Vec d, AEMeasurable (fun ω ↦
          ∫⁻ x, ENNReal.ofReal (χ x) * ENNReal.ofReal (|θ ω (x + r • v) - θ ω x| ^ p))
            M.P.toMeasure) ∧
        AEMeasurable S M.P.toMeasure ∧ AEMeasurable X M.P.toMeasure ∧
        ∫⁻ ω, S ω ∂M.P.toMeasure < ⊤ ∧ ∫⁻ ω, X ω ∂M.P.toMeasure < ⊤ := by
  obtain ⟨γ0, h0, h1, H⟩ := exists_measurable_forcedScalar d hd cstar hcstar
  refine ⟨γ0, h0, h1, fun γ hγ hle M hM lam hlam f hfc hf0 hf θ hθ χ hχ hχc hχ0 p hp r ↦ ?_⟩
  obtain ⟨θ', hm, hc, hb, he⟩ := H γ hγ hle M hM lam hlam f hfc hf0 hf θ hθ
  obtain ⟨m1, m2, m3⟩ := measurable_increments (by omega)
    ((measurable_uncurry_of_continuous_of_measurable (u := fun x ω ↦ θ' ω x) hc hm).comp
      measurable_swap) hc hχ hχc hχ0 r hp
  intro S X
  set c : ℝ := lam⁻¹ * ⨆ y, |f y|
  have hI : ∫⁻ x, ENNReal.ofReal (χ x) < ⊤ :=
    (hχ.integrable_of_hasCompactSupport hχc).lintegral_lt_top
  have hS : ∫⁻ ω, S ω ∂M.P.toMeasure < ⊤ := by
    refine (lintegral_mono_ae (g := fun _ ↦ (∫⁻ x, ENNReal.ofReal (χ x)) *
      ENNReal.ofReal ((2 * c) ^ p))
      (he.mono fun ω hω ↦ iSup_le fun v ↦ ?_)).trans_lt ?_
    · rw [← lintegral_mul_const _ hχ.measurable.ennreal_ofReal, hω]
      refine lintegral_mono fun x ↦ mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow (abs_nonneg _) ((abs_sub _ _).trans ?_) hp))
      linarith [hb ω (x + r • WithLp.ofLp v.1), hb ω x]
    · rw [lintegral_const, measure_univ, mul_one]
      exact ENNReal.mul_lt_top hI ENNReal.ofReal_lt_top
  refine ⟨fun v ↦ ⟨_, m1 v, he.mono fun ω hω ↦ by simp only [hω]⟩,
    ⟨_, m2, he.mono fun ω hω ↦ by simp only [S, hω]⟩,
    ⟨_, m3, he.mono fun ω hω ↦ by simp only [X, hω]⟩, hS,
      (lintegral_mono_ae (hθ.mono fun ω hω ↦ ?_)).trans_lt hS⟩
  exact (lintegral_increment_average_le_iSup (by omega) hω.1 hχ r hp).1

end ScalarMultifractal.Forced
