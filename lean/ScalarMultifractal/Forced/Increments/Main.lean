module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeFaceGrad
public import IntermittentField.Frozen.Defs.sphereProb
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.Defs.Box
import IntermittentField.Block.Remainders.Columns
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Exponents.Dimension.Sphere
import IntermittentField.Exponents.Projections.Face
import ScalarMultifractal.Forced.Increments.Cubes
import ScalarMultifractal.Forced.Increments.FaceGrad
import ScalarMultifractal.Forced.Increments.Window
import ScalarMultifractal.Thin.Trees.Local

/-!
# Increments against mean gradients, with a window

`sections/14-forced.tex:106-116` and `:163-165`, the pathwise part of the proofs of Theorem 3.21(a),
(b): for a continuous function `u` and a continuous window `χ ≥ 0` with compact support, rates of
the averages of `|(∇u)_Q|^p` over the cells `Q` of scale `-N` give rates of the increments
`∫ χ(x) |u(x + rv) - u(x)|^p dx`.
-/

public section

open MeasureTheory Filter Topology Homogenization Homogenization.Book.Ch02
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- A bounded set lies in a triadic cube centred at zero. -/
private theorem exists_subset_cube {S : Set (Vec d)} (hS : Bornology.IsBounded S)
    : ∃ k : ℤ, S ⊆ cube 0 k := by
  obtain ⟨R, hR⟩ := hS.subset_ball 0
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * R) (by norm_num : (1 : ℝ) < 3)
  refine ⟨k, hR.trans ?_⟩
  rw [IntermittentField.Dimension.cube_eq_ball, zpow_natCast]
  exact Metric.ball_subset_ball (by linarith)

/-- The increments over a cube on which `χ ≥ c`, averaged over directions, against those with the
window `χ`. -/
private theorem ofReal_mul_integral_le {Ω : Type*} [MeasurableSpace Ω] (σ : Measure Ω) [SFinite σ]
    {χ : Vec d → ℝ}
    {c : ℝ} {Q : Set (Vec d)} (hQ : MeasurableSet Q) (hc : ∀ x ∈ Q, c ≤ χ x) {f : Ω → Vec d → ℝ}
    (hf : Measurable (Function.uncurry f)) (h0 : ∀ v x, 0 ≤ f v x)
    (hi : ∀ v, IntegrableOn (f v) Q volume) :
    ENNReal.ofReal c * ENNReal.ofReal (∫ v, (∫ x in Q, f v x) ∂σ) ≤
      ∫⁻ x, ENNReal.ofReal (χ x) * ∫⁻ v, ENNReal.ofReal (f v x) ∂σ := by
  have h1 : ENNReal.ofReal (∫ v, (∫ x in Q, f v x) ∂σ) ≤
    ∫⁻ v, (∫⁻ x in Q, ENNReal.ofReal (f v x)) ∂σ := by
    rw [← Real.enorm_of_nonneg (integral_nonneg fun v ↦ integral_nonneg fun x ↦ h0 v x)]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun v ↦ ?_)
    rw [Real.enorm_of_nonneg (integral_nonneg fun x ↦ h0 v x),
      ofReal_integral_eq_lintegral_ofReal (hi v) (.of_forall (h0 v))]
  calc _ ≤ ENNReal.ofReal c * ∫⁻ x in Q, ∫⁻ v, ENNReal.ofReal (f v x) ∂σ := by
        rw [lintegral_lintegral_swap (f := fun x v ↦ ENNReal.ofReal (f v x))
          (hf.comp measurable_swap).ennreal_ofReal.aemeasurable]
        exact mul_le_mul' le_rfl h1
    _ = ∫⁻ x in Q, ENNReal.ofReal c * ∫⁻ v, ENNReal.ofReal (f v x) ∂σ :=
        (lintegral_const_mul _ (hf.ennreal_ofReal.lintegral_prod_left')).symm
    _ ≤ ∫⁻ x in Q, ENNReal.ofReal (χ x) * ∫⁻ v, ENNReal.ofReal (f v x) ∂σ :=
        setLIntegral_mono' hQ fun x hx ↦ mul_le_mul' (ENNReal.ofReal_le_ofReal (hc x hx)) le_rfl
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- **Upper bound of the increments with a window** (`sections/14-forced.tex:106-116`). -/
theorem eventually_integral_window_increment_le (hd : 2 ≤ d) {u : Vec d → ℝ} (hu : Continuous u)
    {χ : Vec d → ℝ}
    (hχ : Continuous χ) (hχc : HasCompactSupport χ) {p a : ℝ} (hp : 2 ≤ p) (ha : 0 ≤ a)
    (hap : a < p / 2)
    (hcell : ∀ m : ℤ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℤ in atTop, cellAvg (cellIndex d (-N) m)
      (fun y ↦ vecNorm (cubeFaceGrad (latticePt (-N) y) (-N) u) ^ p) ≤
        (3 : ℝ) ^ ((N : ℝ) * (a + ε))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ v : Vec d, vecNorm v = 1 →
      ∫ x, χ x * |u (x + r • v) - u x| ^ p ≤ r ^ (p - a - ε) := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_subset_cube hχc.isCompact.isBounded
  obtain ⟨B, hB⟩ := hχ.bounded_above_of_compact_support hχc
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  filter_upwards [eventually_setIntegral_increment_le hd hu hp ha hap 0 k
    (by simpa only [zero_add] using hcell (k + 1)) (ε / 2) (half_pos hε),
    Thin.Trees.eventually_const_mul_rpow_le B (show p - a - ε < p - a - ε / 2 by linarith)] with
      r hr hC v hv
  have hF : Continuous fun x ↦ |u (x + r • v) - u x| ^ p :=
    (show Continuous fun x ↦ |u (x + r • v) - u x| by fun_prop).rpow_const fun _ ↦
      Or.inr (by linarith)
  exact (integral_window_mul_le hχ hk hB hF fun x ↦ by positivity).trans
    ((mul_le_mul_of_nonneg_left (hr v hv) hB0).trans hC)

/-- **Lower bound of the averaged increments with a window** (`sections/14-forced.tex:163-165`). The
cube is any cube with closure in `{χ > 0}`, and the lower rate is that of the cells of its own grid. -/
theorem eventually_rpow_le_window_increment (hd : 2 ≤ d) {u : Vec d → ℝ} (hu : Continuous u)
    {χ : Vec d → ℝ}
    (hχ : Continuous χ) {p a : ℝ} (hp : 2 ≤ p) (ha : 0 < a) (hap : a < p / 2)
    (hcell : ∀ m : ℤ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℤ in atTop, cellAvg (cellIndex d (-N) m)
      (fun y ↦ vecNorm (cubeFaceGrad (latticePt (-N) y) (-N) u) ^ p) ≤
        (3 : ℝ) ^ ((N : ℝ) * (a + ε)))
    (x₀ : Vec d) (m' : ℤ) (hpos : closure (cube x₀ m') ⊆ {x | 0 < χ x})
    (hlow : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℤ in atTop, (3 : ℝ) ^ ((N : ℝ) * (a - ε)) ≤
      cellAvg (cellIndex d (-N) m')
      (fun y ↦ vecNorm (cubeFaceGrad (x₀ + latticePt (-N) y) (-N) u) ^ p)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in 𝓝[>] 0,
      ENNReal.ofReal (r ^ (p - a + ε)) ≤ (∫⁻ x, ENNReal.ofReal (χ x) * ∫⁻ v, ENNReal.ofReal
        (|u (x + r • WithLp.ofLp (v : EuclideanSpace ℝ (Fin d))) - u x| ^ p) ∂sphereProb d) ∧
      ENNReal.ofReal (r ^ (p - a + ε)) ≤ ∫⁻ x, ENNReal.ofReal (χ x) * ((d : ℝ≥0∞)⁻¹ * ∑ i : Fin d,
        ENNReal.ofReal (|u (x + r • (Pi.single i 1 : Vec d)) - u x| ^ p)) := by
  intro ε hε
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hb := (TwoLevel.isBox_cube x₀ m').isBounded
  -- the upper rate on the grid of the cube
  have hup := eventually_cellAvg_faceGrad_le hp (show a + 1 < p by linarith) hu x₀ m' fun η hη ↦ by
    obtain ⟨k, hk⟩ := exists_subset_cube hb
    filter_upwards [eventually_setIntegral_increment_le hd hu hp ha.le hap 0 k
      (by simpa only [zero_add] using hcell (k + 1)) η hη] with r hr i
    refine (setIntegral_mono_set (integrableOn_cube ?_) (.of_forall fun x ↦ by positivity)
      hk.eventuallyLE).trans
      (hr _ (bkrem_vecNorm_single i))
    exact (show Continuous fun x ↦ |u (x + r • Pi.single i 1) - u x| by fun_prop).rpow_const
      fun _ ↦ Or.inr (by linarith)
  -- the least value of the window
  obtain ⟨z, hz, hzm⟩ := hb.isCompact_closure.exists_isMinOn ⟨x₀, subset_closure (by
    rw [IntermittentField.Dimension.cube_eq_ball]; exact Metric.mem_ball_self (by positivity))⟩
      hχ.continuousOn
  have hc : 0 < χ z := hpos hz
  have hcQ : ∀ x ∈ cube x₀ m', χ z ≤ χ x := fun x hx ↦ hzm (subset_closure hx)
  have hQ := measurableSet_cube x₀ m'
  have hF (r : ℝ) : Continuous fun z : Vec d × Vec d ↦ |u (z.2 + r • z.1) - u z.2| ^ p :=
    (show Continuous fun z : Vec d × Vec d ↦ |u (z.2 + r • z.1) - u z.2| by fun_prop).rpow_const
      fun _ ↦ Or.inr (by linarith)
  have hFi (r : ℝ) (v : Vec d) : IntegrableOn (fun x ↦ |u (x + r • v) - u x| ^ p)
    (cube x₀ m') volume :=
    integrableOn_cube ((hF r).comp (by fun_prop : Continuous fun x : Vec d ↦ (v, x)))
  filter_upwards [eventually_rpow_le_average_increment hd hu hp ha hap x₀ m' hlow hup (ε / 2)
    (half_pos hε),
    Thin.Trees.eventually_const_mul_rpow_le (χ z)⁻¹ (show p - a + ε / 2 < p - a + ε by linarith)]
      with r hr hC
  rw [inv_mul_le_iff₀ hc] at hC
  have hle {J : ℝ} (hJ : r ^ (p - a + ε / 2) ≤ J) :
      ENNReal.ofReal (r ^ (p - a + ε)) ≤ ENNReal.ofReal (χ z) * ENNReal.ofReal J := by
    rw [← ENNReal.ofReal_mul hc.le]
    exact ENNReal.ofReal_le_ofReal (hC.trans (mul_le_mul_of_nonneg_left hJ hc.le))
  constructor
  · have := Dimension.isProbabilityMeasure_sphereProb hd0
    refine (hle hr.1).trans (ofReal_mul_integral_le (sphereProb d) hQ hcQ
      (f := fun v x ↦ |u (x + r • WithLp.ofLp (v : EuclideanSpace ℝ (Fin d))) - u x| ^ p) ?_
      (fun v x ↦ by positivity) fun v ↦ hFi r _)
    have hv : Continuous fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ WithLp.ofLp v.1 :=
      (PiLp.continuous_ofLp 2 _).comp continuous_subtype_val
    exact ((hF r).comp ((hv.comp continuous_fst).prodMk continuous_snd)).measurable
  · have h := ofReal_mul_integral_le (Measure.count (α := Fin d)) hQ hcQ
      (f := fun i x ↦ (d : ℝ)⁻¹ * |u (x + r • (Pi.single i 1 : Vec d)) - u x| ^ p)
      (measurable_from_prod_countable_right fun i ↦ (continuous_const.mul
        ((hF r).comp (by
          fun_prop : Continuous fun x : Vec d ↦ ((Pi.single i 1 : Vec d), x)))).measurable)
      (fun i x ↦ by positivity) fun i ↦ (hFi r _).const_mul _
    simp only [integral_count, lintegral_count, tsum_fintype, integral_const_mul, ← Finset.mul_sum,
      ENNReal.ofReal_mul (inv_nonneg.2 hdR.le), ENNReal.ofReal_inv_of_pos hdR,
        ENNReal.ofReal_natCast] at h
    have hJ := hle hr.2
    rw [ENNReal.ofReal_mul (inv_nonneg.2 hdR.le), ENNReal.ofReal_inv_of_pos hdR,
      ENNReal.ofReal_natCast] at hJ
    exact hJ.trans h

end ScalarMultifractal.Forced
