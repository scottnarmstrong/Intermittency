module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeFaceGrad
public import IntermittentField.Frozen.Defs.sphereProb
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import IntermittentField.Ext.IncUpper.Scale
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Inviscid.Cells.Structure
import QuenchedIntermittency.Ext.Inc.LayerRate
import ScalarMultifractal.Forced.Increments.FaceGrad
import ScalarMultifractal.Thin.Trees.Local

/-!
# Increments and mean gradients on a cube of any scale and centre

`sections/14-forced.tex:108` and `:163`: Lemmas 11.6 and 11.7 of *The intermittent field*, "rescaled
from `□_0`". The affine change of variables `x ↦ x₀ + 3^M x` carries the statements for
`□_{-2} ⊆ □_0` to `x₀ + □_{M-2} ⊆ x₀ + □_M`; constants are absorbed in the rates.
-/

public section

open MeasureTheory Filter Topology Homogenization Homogenization.Book.Ch02
open AnomalousScaling IntermittentField QuenchedIntermittency
open scoped ENNReal

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- The averages over the cells after the change of variables `x ↦ x₀ + 3^M x`. -/
theorem cellAvg_faceGrad_affine (u : Vec d → ℝ) (x₀ : Vec d) (M n k : ℤ) (p : ℝ) :
    cellAvg (cellIndex d n k)
      (fun y ↦ vecNorm (cubeFaceGrad (latticePt n y) n fun x ↦ u (x₀ + (3 : ℝ) ^ M • x)) ^ p) =
      ((3 : ℝ) ^ M) ^ p * cellAvg (cellIndex d (n + M) (k + M))
        (fun y ↦ vecNorm (cubeFaceGrad (x₀ + latticePt (n + M) y) (n + M) u) ^ p) := by
  have hM : (0 : ℝ) < (3 : ℝ) ^ M := zpow_pos (by norm_num) _
  have hl (y : Fin d → ℤ) : (3 : ℝ) ^ M • latticePt n y = latticePt (n + M) y := by
    rw [latticePt, latticePt, smul_smul, ← zpow_add₀ (by norm_num), add_comm]
  rw [ivcells_cellIndex_shift, add_sub_cancel_right,
    ← gndesc_cellAvg_const_mul (finite_cellIndex d n k)]
  simp only [incUpper_faceGrad_affine, hl, TwoLevel.chain_vecNorm_smul, abs_of_pos hM,
    Real.mul_rpow hM.le (vecNorm_nonneg _)]

/-- The increments after the change of variables `x ↦ x₀ + 3^M x`. -/
theorem volumeAverage_increment_affine (u : Vec d → ℝ) (x₀ : Vec d) (M : ℤ) (r p : ℝ) (v : Vec d) :
    volumeAverage (cube 0 (-2)) (fun x ↦ |u (x₀ + (3 : ℝ) ^ M • (x + (((3 : ℝ) ^ M)⁻¹ * r) • v)) -
        u (x₀ + (3 : ℝ) ^ M • x)| ^ p) =
      (volume (cube x₀ (M - 2))).toReal⁻¹ * ∫ x in cube x₀ (M - 2), |u (x + r • v) - u x| ^ p := by
  have hM : (3 : ℝ) ^ M ≠ 0 := zpow_ne_zero _ (by norm_num)
  rw [incUpper_volumeAverage_increment_affine x₀ 0 _ (-2) M u (fun z ↦ |z| ^ p), smul_zero,
    add_zero, smul_smul,
    mul_inv_cancel_left₀ hM, show -2 + M = M - 2 by ring, volumeAverage]

/-- Constants and shifts of the depth are absorbed. -/
private theorem eventually_shift_le (C : ℝ) (M : ℤ) {b b' : ℝ} (h : b < b') :
    ∀ᶠ N : ℤ in atTop, C * (3 : ℝ) ^ (((N - M : ℤ) : ℝ) * b) ≤ (3 : ℝ) ^ ((N : ℝ) * b') := by
  filter_upwards [tendsto_three_zpow_neg.eventually (Thin.Trees.eventually_const_mul_rpow_le
    (C * (3 : ℝ) ^ (-(M : ℝ) * b)) (neg_lt_neg h))] with N hN
  have e (z : ℝ) : ((3 : ℝ) ^ (-N)) ^ (-z) = (3 : ℝ) ^ ((N : ℝ) * z) := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  rw [e, e, mul_assoc, ← Real.rpow_add (by norm_num)] at hN
  convert hN using 3
  push_cast
  ring

/-- A property of small radii in the variables of the unit cube, for the original radii. -/
private theorem eventually_rescale {R t : ℝ} (hR : 0 < R) (ht : 0 < t) {P : Set.Ioc 0 R → Prop}
    (h : ∀ᶠ r in comap Subtype.val (𝓝[>] (0 : ℝ)), P r) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ hr : t * r ∈ Set.Ioc 0 R, P ⟨t * r, hr⟩ := by
  have hT : Tendsto (fun r : ℝ ↦ t * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun r (hr : 0 < r) ↦
      mul_pos ht hr⟩
    have h := (continuous_const_mul t).tendsto (0 : ℝ)
    rw [mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  filter_upwards [hT.eventually (eventually_comap.1 h), hT.eventually (Ioc_mem_nhdsGT hR)]
    with r h1 h2
  exact ⟨h2, h1 ⟨_, h2⟩ rfl⟩

/-- **Upper bound of the increments on a cube**: upper rates of the averages of `|(∇u)_Q|^p` over
the cells of `x₀ + □_{k+1}` bound the increments over `x₀ + □_k`, uniformly in the direction. -/
theorem eventually_setIntegral_increment_le (hd : 2 ≤ d) {u : Vec d → ℝ} (hu : Continuous u)
    {p a : ℝ} (hp : 2 ≤ p)
    (ha : 0 ≤ a) (hap : a < p / 2) (x₀ : Vec d) (k : ℤ)
    (hcell : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℤ in atTop, cellAvg (cellIndex d (-N) (k + 1))
      (fun y ↦ vecNorm (cubeFaceGrad (x₀ + latticePt (-N) y) (-N) u) ^ p) ≤
        (3 : ℝ) ^ ((N : ℝ) * (a + ε))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ v : Vec d, vecNorm v = 1 →
      ∫ x in cube x₀ k, |u (x + r • v) - u x| ^ p ≤ r ^ (p - a - ε) := by
  intro ε hε
  set M : ℤ := k + 2 with hM
  have hk : M - 2 = k := by omega
  have h3 : (0 : ℝ) < (3 : ℝ) ^ M := zpow_pos (by norm_num) _
  have hU := Inc.qiinc_upper_power d hd (u := fun x ↦ u (x₀ + (3 : ℝ) ^ M • x))
    (show Continuous fun x ↦ u (x₀ + (3 : ℝ) ^ M • x) by fun_prop).continuousOn hp ha hap
      (fun η hη ↦ by
      filter_upwards [(tendsto_atTop_add_const_right atTop (-M) tendsto_id).eventually
        (hcell (η / 2) (half_pos hη)),
        eventually_shift_le (((3 : ℝ) ^ M) ^ p) M (show a + η / 2 < a + η by linarith)] with
          N hN hN'
      rw [cellAvg_faceGrad_affine, show -N + M = -(N + -M) by ring, show -1 + M = k + 1 by omega]
      exact (mul_le_mul_of_nonneg_left hN (by positivity)).trans hN') (ε / 2) (half_pos hε)
  set V := (volume (cube x₀ k)).toReal with hV
  have hV0 : 0 < V := ENNReal.toReal_pos (volume_cube_pos _ _).ne' (volume_cube_lt_top _ _).ne
  filter_upwards [eventually_rescale (by positivity) (inv_pos.2 h3) hU, eventually_mem_nhdsWithin,
    Thin.Trees.eventually_const_mul_rpow_le (V * ((3 : ℝ) ^ M)⁻¹ ^ (p - a - ε / 2))
      (show p - a - ε < p - a - ε / 2 by linarith)] with r hr (hr0 : 0 < r) hC v hv
  obtain ⟨_, hr⟩ := hr
  have h := hr v hv
  rw [volumeAverage_increment_affine, hk, ← hV, inv_mul_le_iff₀ hV0,
    Real.mul_rpow (inv_pos.2 h3).le hr0.le] at h
  exact h.trans ((mul_assoc _ _ _).symm.le.trans hC)

/-- **Lower bound of the averaged increments on a cube**: matching rates of the averages of
`|(∇u)_Q|^p` over the cells of `x₀ + □_m`, for the grid of this cube, give the lower bound of the
increments over it, averaged over the sphere or over the axes. -/
theorem eventually_rpow_le_average_increment (hd : 2 ≤ d) {u : Vec d → ℝ} (hu : Continuous u)
    {p a : ℝ} (hp : 2 ≤ p)
    (ha : 0 < a) (hap : a < p / 2) (x₀ : Vec d) (m : ℤ)
    (hlow : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℤ in atTop, (3 : ℝ) ^ ((N : ℝ) * (a - ε)) ≤
      cellAvg (cellIndex d (-N) m)
      (fun y ↦ vecNorm (cubeFaceGrad (x₀ + latticePt (-N) y) (-N) u) ^ p))
    (hup : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℤ in atTop, cellAvg (cellIndex d (-N) m)
      (fun y ↦ vecNorm (cubeFaceGrad (x₀ + latticePt (-N) y) (-N) u) ^ p) ≤
        (3 : ℝ) ^ ((N : ℝ) * (a + ε))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in 𝓝[>] 0,
      r ^ (p - a + ε) ≤ ∫ v, (∫ x in cube x₀ m,
        |u (x + r • WithLp.ofLp (v : EuclideanSpace ℝ (Fin d))) - u x| ^ p) ∂sphereProb d ∧
      r ^ (p - a + ε) ≤ (d : ℝ)⁻¹ * ∑ i : Fin d, ∫ x in cube x₀ m, |u
        (x + r • (Pi.single i 1 : Vec d)) - u x| ^ p := by
  intro ε hε
  set M : ℤ := m + 2 with hM
  have hk : M - 2 = m := by omega
  have h3 : (0 : ℝ) < (3 : ℝ) ^ M := zpow_pos (by norm_num) _
  have hL := Inc.qiinc_averaged_lower_power d hd (u := fun x ↦ u (x₀ + (3 : ℝ) ^ M • x))
    (by fun_prop) hp ha hap
    (fun η hη ↦ by
      have hA : (0 : ℝ) < ((3 : ℝ) ^ M) ^ p := by positivity
      have hs := tendsto_atTop_add_const_right atTop (-M) (tendsto_id (α := ℤ))
      filter_upwards [hs.eventually (hup (η / 2) (half_pos hη)),
        hs.eventually (hlow (η / 2) (half_pos hη)),
        eventually_shift_le (((3 : ℝ) ^ M) ^ p) M (show a + η / 2 < a + η by linarith),
        hs.eventually (eventually_shift_le (((3 : ℝ) ^ M) ^ p)⁻¹ (-M) (show a - η < a - η / 2 by
          linarith))]
        with N h1 h2 h1' h2'
      rw [cellAvg_faceGrad_affine, show -N + M = -(N + -M) by ring, show -2 + M = m by omega]
      refine ⟨?_, (mul_le_mul_of_nonneg_left h1 hA.le).trans h1'⟩
      rw [id, show N + -M - -M = N by ring, inv_mul_le_iff₀ hA] at h2'
      exact h2'.trans (mul_le_mul_of_nonneg_left h2 hA.le)) (ε / 2) (half_pos hε)
  set V := (volume (cube x₀ m)).toReal with hV
  have hV0 : 0 < V := ENNReal.toReal_pos (volume_cube_pos _ _).ne' (volume_cube_lt_top _ _).ne
  set B : ℝ := V * ((3 : ℝ) ^ M)⁻¹ ^ (p - a + ε / 2) with hB
  have hB0 : 0 < B := by positivity
  filter_upwards [eventually_rescale (by positivity) (inv_pos.2 h3) hL, eventually_mem_nhdsWithin,
    Thin.Trees.eventually_const_mul_rpow_le B⁻¹ (show p - a + ε / 2 < p - a + ε by linarith)] with
      r hr (hr0 : 0 < r) hC
  obtain ⟨_, hr⟩ := hr
  simp only [volumeAverage_increment_affine, hk, ← hV, integral_const_mul, ← Finset.mul_sum] at hr
  rw [Real.mul_rpow (inv_pos.2 h3).le hr0.le] at hr
  rw [inv_mul_le_iff₀ hB0, hB, mul_assoc] at hC
  refine ⟨hC.trans ((le_inv_mul_iff₀ hV0).1 hr.1), hC.trans ((le_inv_mul_iff₀ hV0).1 ?_)⟩
  rw [mul_left_comm]
  exact hr.2

end ScalarMultifractal.Forced
