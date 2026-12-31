module

public import SpontaneousStochasticity.Cellprob.TestPair
public import SpontaneousStochasticity.Cellprob.ScaleSum
import SpontaneousStochasticity.Cellpair.OpenTelescope
import SpontaneousStochasticity.Cellpair.ProjectionPairing

/-! # Summing the tested current means from any initial depth -/

public section

namespace SpontaneousStochasticity.Cellprob

open Homogenization MeasureTheory Filter
open Cellpair
open scoped Topology

private theorem abs_telescope_limit_le {A V C : ℝ} {a b : ℕ → ℝ}
    (hlim : Tendsto (fun n => A + ∑ j ∈ Finset.range n, a j) atTop (𝓝 V))
    (hA : |A| ≤ C) (hab : ∀ j, |a j| ≤ b j) (hb : Summable b) :
    |V| ≤ C + ∑' j, b j := by
  apply le_of_tendsto hlim.abs
  refine Eventually.of_forall fun n => ?_
  calc
    _ ≤ |A| + ∑ j ∈ Finset.range n, |a j| :=
      (abs_add_le ..).trans (add_le_add_right (Finset.abs_sum_le_sum_abs ..) _)
    _ ≤ C + ∑ j ∈ Finset.range n, b j := add_le_add hA (Finset.sum_le_sum fun j _ => hab j)
    _ ≤ _ := add_le_add_right
      (hb.sum_le_tsum _ (fun j _ => (abs_nonneg _).trans (hab j))) _

/-- At any chosen triadic side length, sum the sharper two-power projection
bound against the H¹ residual of the test at each successive depth. -/
theorem abs_integral_cellprob_current_pair_le_of_projection {d : ℕ} [NeZero d]
    (Q : Homogenization.TriadicCube d) {F G : Vec d → Vec d}
    (hF : MemVectorL2 (openCubeSet Q) F) (hG : MemVectorL2 (openCubeSet Q) G)
    (V W : Fin d → H1Function (openCubeSet Q)) {energy divergence : ℝ}
    (henergy : 0 ≤ energy) (hdiv : 0 ≤ divergence)
    (hproj : ∀ n : ℕ, currentPairL2Norm (openCubeSet Q)
        (cubeProjectionVec Q n F) (cubeProjectionVec Q n G) ≤
      (d : ℝ)⁻¹ * currentScaleFactor energy divergence (cubeScaleFactor Q / (3 : ℝ) ^ n))
    (m : ℕ) :
    let v (x : Vec d) (i : Fin d) := (V i).toFun x
    let w (x : Vec d) (i : Fin d) := (W i).toFun x
    let r := cubeScaleFactor Q / (3 : ℝ) ^ m
    |(∫ x in openCubeSet Q, vecDot (F x) (v x)) +
        ∫ x in openCubeSet Q, vecDot (G x) (w x)| ≤
      currentScaleFactor energy divergence r *
        (currentPairL2Norm (openCubeSet Q) v w + r * Real.sqrt (currentTestGradientSq V W)) := by
  intro v w r
  let U := openCubeSet Q
  have hv : MemVectorL2 U v := MemLp.of_eval (fun i => (V i).memL2)
  have hw : MemVectorL2 U w := MemLp.of_eval (fun i => (W i).memL2)
  let proj (n : ℕ) (H : Vec d → Vec d) := cubeProjectionVec Q n H
  let a₁ (n : ℕ) := ∫ x in U, vecDot (proj (m + (n + 1)) F x)
    (proj (m + (n + 1)) v x - proj (m + n) v x)
  let a₂ (n : ℕ) := ∫ x in U, vecDot (proj (m + (n + 1)) G x)
    (proj (m + (n + 1)) w x - proj (m + n) w x)
  let A₁ := ∫ x in U, vecDot (proj m F x) (proj m v x)
  let A₂ := ∫ x in U, vecDot (proj m G x) (proj m w x)
  let a (n : ℕ) := a₁ n + a₂ n
  let A := A₁ + A₂
  have htelescope {H J : Vec d → Vec d} (hH : MemVectorL2 U H) (hJ : MemVectorL2 U J) :
      Tendsto (fun N =>
        (∫ x in U, vecDot (proj m H x) (proj m J x)) +
          ∑ n ∈ Finset.range N, ∫ x in U,
            vecDot (proj (m + (n + 1)) H x) (proj (m + (n + 1)) J x - proj (m + n) J x))
        atTop (𝓝 (∫ x in U, vecDot (H x) (J x))) := by
    have h := tendsto_cellpair_telescope_on_union Q m (descendantsAtDepth Q m)
      (fun _ hx => hx) hH hJ
    have hpart := (ae_eq_openCubeSet_iUnion_cellpair_descendants Q m).symm
    dsimp only at h
    simp_rw [setIntegral_congr_set hpart] at h
    exact h
  have hlim : Tendsto (fun n => A + ∑ j ∈ Finset.range n, a j) atTop
      (𝓝 ((∫ x in U, vecDot (F x) (v x)) + ∫ x in U, vecDot (G x) (w x))) := by
    have h₁ : Tendsto (fun n => A₁ + ∑ j ∈ Finset.range n, a₁ j) atTop
        (𝓝 (∫ x in U, vecDot (F x) (v x))) := htelescope hF hv
    have h₂ : Tendsto (fun n => A₂ + ∑ j ∈ Finset.range n, a₂ j) atTop
        (𝓝 (∫ x in U, vecDot (G x) (w x))) := htelescope hG hw
    refine (h₁.add h₂).congr (fun n => ?_)
    change (A₁ + ∑ j ∈ Finset.range n, a₁ j) + (A₂ + ∑ j ∈ Finset.range n, a₂ j) =
       (A₁ + A₂) + ∑ j ∈ Finset.range n, (a₁ j + a₂ j)
    rw [Finset.sum_add_distrib]
    ring
  have htop {H J : Vec d → Vec d} (hJ : MemVectorL2 U J) :
      (∫ x in U, vecDot (proj m H x) (proj m J x)) = ∫ x in U, vecDot (proj m H x) (J x) := by
    have h := integral_cellpair_projection_residual_eq_zero Q m H J hJ
    simp only [sub_eq_add_neg, vecDot_add_right, vecDot_neg_right] at h
    simp only [← sub_eq_add_neg] at h
    rw [integral_sub (integrableOn_vecDot_of_memVectorL2 (memVectorL2_cellpair_projection Q m H) hJ)
      (integrableOn_vecDot_of_memVectorL2 (memVectorL2_cellpair_projection Q m H)
        (memVectorL2_cellpair_projection Q m J))] at h
    exact (sub_eq_zero.mp h).symm
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hd0 := zero_lt_one.trans_le hd
  have hr : 0 < r := by dsimp [r, cubeScaleFactor]; positivity
  let Γ := currentScaleFactor energy divergence
  have hΓ {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Γ t := by dsimp [Γ, currentScaleFactor]; positivity
  have hp0 (H J : Vec d → Vec d) : 0 ≤ currentPairL2Norm U H J := Real.sqrt_nonneg _
  have hA : |A| ≤ Γ r * currentPairL2Norm U v w := by
    dsimp only [A, A₁, A₂]
    rw [htop hv, htop hw]
    refine (abs_integral_cellprob_pair_le (memVectorL2_cellpair_projection Q m F)
      (memVectorL2_cellpair_projection Q m G) hv hw).trans ?_
    apply mul_le_mul_of_nonneg_right _ (hp0 v w)
    exact (hproj m).trans (mul_le_of_le_one_left (hΓ hr.le) (inv_le_one_of_one_le₀ hd))
  let grad := Real.sqrt (currentTestGradientSq V W)
  let s (n : ℕ) := (3 : ℝ) ^ ((Q.scale - (m : ℤ)) - ((n : ℤ) + 1))
  let z := 3 * Real.sqrt (d : ℝ) / (Real.pi * d) * grad
  let b (n : ℕ) := s n * Γ (s n) * z
  have hside (l : ℕ) : cubeScaleFactor Q / (3 : ℝ) ^ l = (3 : ℝ) ^ (Q.scale - (l : ℤ)) := by
    rw [cubeScaleFactor, zpow_sub₀ (by norm_num), zpow_natCast]
  have hs (n : ℕ) : cubeScaleFactor Q / (3 : ℝ) ^ (m + (n + 1)) = s n := by
    rw [hside]
    congr 1
    push_cast
    ring
  have hs₀ (n : ℕ) : cubeScaleFactor Q / (3 : ℝ) ^ (m + n) = 3 * s n := by
    rw [← hs n, show m + (n + 1) = m + n + 1 by omega, pow_succ, ← div_div,
      mul_comm (3 : ℝ), div_mul_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
  have hab (n : ℕ) : |a n| ≤ b n := by
    let l := m + n
    have hresV := integral_cellpair_projection_increment_eq_residual Q l F v hv
    have hresW := integral_cellpair_projection_increment_eq_residual Q l G w hw
    have he : l + 1 = m + (n + 1) := by omega
    rw [he] at hresV hresW
    dsimp only [a, a₁, a₂]
    rw [hresV, hresW]
    have hCS := abs_integral_cellprob_pair_le (memVectorL2_cellpair_projection Q (m + (n + 1)) F)
      (memVectorL2_cellpair_projection Q (m + (n + 1)) G)
      (hv.sub (memVectorL2_cellpair_projection Q l v))
      (hw.sub (memVectorL2_cellpair_projection Q l w))
    refine hCS.trans ?_
    have hres := currentPairL2Norm_projection_error_le Q l V W
    have hupper := mul_le_mul (hproj (m + (n + 1))) hres (Real.sqrt_nonneg _) (by
      apply mul_nonneg (inv_nonneg.mpr hd0.le) (hΓ ?_)
      unfold cubeScaleFactor
      positivity)
    dsimp only at hupper
    rw [hs, hs₀ n] at hupper
    refine hupper.trans_eq ?_
    dsimp only [b, z, grad, Γ]
    ring
  have hb : Summable b :=
    ((cellprob_currentScale_sum (Q.scale - (m : ℤ)) hdiv).1).mul_right z
  have htail : (∑' n, b n) ≤ r * Γ r * grad := by
    rw [show (∑' n, b n) = (∑' n, s n * Γ (s n)) * z from tsum_mul_right]
    change _ ≤ (cubeScaleFactor Q / (3 : ℝ) ^ m) * Γ (cubeScaleFactor Q / (3 : ℝ) ^ m) * grad
    rw [hside]
    exact cellprob_currentScale_gradient_sum (Q.scale - (m : ℤ)) d henergy hdiv
      (Real.sqrt_nonneg _)
  exact (abs_telescope_limit_le hlim hA hab hb).trans
    ((add_le_add_right htail _).trans_eq (by ring))

end SpontaneousStochasticity.Cellprob
