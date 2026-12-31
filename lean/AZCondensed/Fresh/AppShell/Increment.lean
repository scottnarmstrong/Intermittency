module

public import AZCondensed.Fresh.AppShell.DerivativeScaling
import AZCondensed.Fresh.AppShell.NormMoment
import AZCondensed.Slopes.BandRowA.DeletionMoments
import AZCondensed.Prelim.Cubes.Geometry
import Homogenization.Sobolev.Foundations.AxisCube
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-! Integrating the directional derivative along an interior segment. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02 Set Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal Pointwise Topology Matrix.Norms.Elementwise

namespace AZCondensed

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
private theorem shell_inset_segment {Q : Set (Vec d)} (hQ : Convex ℝ Q) {x y : Vec d}
    (hx : euclideanBall x (1 / 8) ⊆ Q) (hy : euclideanBall y (1 / 8) ⊆ Q)
    {t : ℝ} (ht : t ∈ Icc 0 1) : euclideanBall (y + t • (x - y)) (1 / 8) ⊆ Q := by
  intro a ha
  let p := y + t • (x - y)
  let u := a - p
  have hnorm (b : Vec d) : dist (toEuc (b + u)) (toEuc b) = dist (toEuc a) (toEuc p) := by
    rw [map_add, dist_eq_norm, add_sub_cancel_left, dist_eq_norm, ← map_sub]
  have hx' : x + u ∈ Q := hx ((mem_euclideanBall_toEuc_iff _ _ (by norm_num)).1 (by
    rw [Metric.mem_ball, hnorm]
    exact Metric.mem_ball.1 ((mem_euclideanBall_toEuc_iff _ _ (by norm_num)).2 ha)))
  have hy' : y + u ∈ Q := hy ((mem_euclideanBall_toEuc_iff _ _ (by norm_num)).1 (by
    rw [Metric.mem_ball, hnorm]
    exact Metric.mem_ball.1 ((mem_euclideanBall_toEuc_iff _ _ (by norm_num)).2 ha)))
  have h := hQ hy' hx' (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  convert h using 1
  ext i
  simp only [u, p, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

omit [NeZero d] in
private theorem shell_derivative_apply_bound (D : ShellField.MatrixDerivative d) (v : Vec d) (i k : Fin d) :
    |D v i k| ≤ vecNorm v * ShellField.matrixDerivativeNorm D := by
  by_cases hv : v = 0
  · simp [hv, vecNorm]
  let a := vecNorm v
  have ha : 0 < a := by
    change 0 < ‖toEuc v‖
    exact norm_pos_iff.2 (fun h ↦ hv ((map_eq_zero_iff _ (toEuc (d := d)).injective).1 h))
  let w := a⁻¹ • v
  have hw : vecNorm w ≤ 1 := by
    change ‖toEuc (a⁻¹ • v)‖ ≤ 1
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ha.le),
      show ‖toEuc v‖ = a from rfl, inv_mul_cancel₀ ha.ne']
  have he : a • D w = D v := by rw [← map_smul, show a • w = v from smul_inv_smul₀ ha.ne' _]
  rw [← he, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ha]
  exact mul_le_mul_of_nonneg_left ((abs_entry_le_matrixOperatorNorm _ _ _).trans
    (ShellField.matrixOperatorNorm_apply_le_matrixDerivativeNorm _ _ hw)) ha.le

private noncomputable def shellSegmentDerivative (z : Vec d) (m : ℤ) (j : ShellField d)
    (x y : Vec d) (i k : Fin d) (t : ℝ) : ℝ :=
  oneShellTensorDerivative z m j (y + t • (x - y)) (x - y) i k

private theorem continuousOn_shellSegmentDerivative (z : Vec d) (m : ℤ) (j : ShellField d)
    (x y : Vec d) (hp : ∀ t ∈ unitInterval, euclideanBall (y + t • (x - y)) (1 / 8) ⊆ cube z m)
    (i k : Fin d) : ContinuousOn (shellSegmentDerivative z m j x y i k) unitInterval :=
  (continuousOn_shell_tensor_derivative_entry z m j (x - y) i k).comp
    (continuous_const.add (continuous_id.smul continuous_const)).continuousOn hp

private theorem shell_segment_integral_eq_increment (z : Vec d) (m : ℤ) (j : ShellField d)
    (x y : cube z m) (hp : ∀ t ∈ unitInterval, euclideanBall (y.1 + t • (x.1 - y.1)) (1 / 8) ⊆ cube z m)
    (i k : Fin d) :
    ∫ t : unitInterval, shellSegmentDerivative z m j x.1 y.1 i k t ∂volume =
      (oneShellTensorAt z m j x - oneShellTensorAt z m j y) i k := by
  let p (t : ℝ) := y.1 + t • (x.1 - y.1)
  let f := shellSegmentDerivative z m j x.1 y.1 i k
  let G (t : ℝ) := shrinkingAverageLimit (fun a ↦ oneShellTensor z m j a i k) (p t)
  have hfC := continuousOn_shellSegmentDerivative z m j x.1 y.1 hp i k
  have hD (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : HasDerivAt G (f t) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have H := (one_shell_tensor_at_representation z m j (p t) i k (hp t ht)).2.1.differentiableAt.hasFDerivAt
    have hp' : HasDerivAt p (x.1 - y.1) t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const (x.1 - y.1)).const_add y.1
    rw [show f t = fderiv ℝ (shrinkingAverageLimit (fun a ↦ oneShellTensor z m j a i k)) (p t) (x.1 - y.1) from
      one_shell_tensor_derivative_apply z m j (p t) (x.1 - y.1) (hp t ht) i k]
    exact H.comp_hasDerivAt t hp'
  have hI : IntervalIntegrable f volume 0 1 := hfC.intervalIntegrable_of_Icc zero_le_one
  rw [unitInterval.volume_def, integral_subtype_comap measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hD hI]
  change shrinkingAverageLimit (fun a ↦ oneShellTensor z m j a i k) (p 1) -
     shrinkingAverageLimit (fun a ↦ oneShellTensor z m j a i k) (p 0) = _
  rw [show p 1 = x.1 by simp [p], show p 0 = y.1 by simp [p]]
  rfl

private theorem measurable_shellSegmentDerivative_at (z : Vec d) (m : ℤ) (x y : Vec d)
    (t : ℝ) (hp : euclideanBall (y + t • (x - y)) (1 / 8) ⊆ cube z m) (i k : Fin d) :
    Measurable (fun w : ℤ → ShellField d ↦ shellSegmentDerivative z m (w 0) x y i k t) := by
  let : MeasurableSpace (ShellField.MatrixDerivative d) := borel _
  let : BorelSpace (ShellField.MatrixDerivative d) := ⟨rfl⟩
  let L : ShellField.MatrixDerivative d →L[ℝ] ℝ :=
    (Matrix.entryLinearMap ℝ ℝ i k).toContinuousLinearMap.comp (ContinuousLinearMap.apply ℝ (Mat d) (x - y))
  exact L.continuous.measurable.comp ((measurable_one_shell_tensor_derivative z m _ hp).comp
    (ShellField.measurable_shellCoordinate 0))

private theorem measurable_shellSegmentDerivative (z : Vec d) (m : ℤ) (x y : Vec d)
    (hp : ∀ t ∈ unitInterval, euclideanBall (y + t • (x - y)) (1 / 8) ⊆ cube z m) (i k : Fin d) :
    Measurable (fun s : (ℤ → ShellField d) × unitInterval ↦ shellSegmentDerivative z m (s.1 0) x y i k s.2) := by
  let F (t : unitInterval) (w : ℤ → ShellField d) := shellSegmentDerivative z m (w 0) x y i k t
  have hfm (t : unitInterval) : Measurable (F t) := measurable_shellSegmentDerivative_at z m x y t (hp t t.2) i k
  have hfc (w : ℤ → ShellField d) : Continuous (fun t ↦ F t w) :=
    continuousOn_iff_continuous_domRestrict.1 (continuousOn_shellSegmentDerivative z m (w 0) x y hp i k)
  let T (s : unitInterval × (ℤ → ShellField d)) := F s.1 s.2
  let S : (ℤ → ShellField d) × unitInterval → unitInterval × (ℤ → ShellField d) := Prod.swap
  have hs : Measurable S := measurable_swap
  have hT : Measurable T := measurable_uncurry_of_continuous_of_measurable hfc hfm
  have h : Measurable (T ∘ S) := hT.comp hs
  have he : (fun s : (ℤ → ShellField d) × unitInterval ↦ shellSegmentDerivative z m (s.1 0) x y i k s.2) = T ∘ S := rfl
  exact he ▸ h

private theorem shell_unit_increment_entry_moment_transfer (z : Vec d) (m : ℤ) (M : ABKModel d)
    (x y : cube z m) (hp : ∀ t ∈ unitInterval, euclideanBall (y.1 + t • (x.1 - y.1)) (1 / 8) ⊆ cube z m)
    (q : ℝ) (hq : 1 ≤ q) {B : ℝ}
    (hB : ∀ t : unitInterval, eLpNorm (fun w : ℤ → ShellField d ↦ ShellField.matrixDerivativeNorm
      (oneShellTensorDerivative z m (w 0) (y.1 + (t : ℝ) • (x.1 - y.1))))
      (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal B) (i k : Fin d) :
    eLpNorm (fun w : ℤ → ShellField d ↦ (oneShellTensorAt z m (w 0) x - oneShellTensorAt z m (w 0) y) i k)
      (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal (B * vecNorm (x.1 - y.1)) := by
  let v := x.1 - y.1
  let p (t : ℝ) := y.1 + t • v
  let μ := M.P.toMeasure
  let F (t : unitInterval) (w : ℤ → ShellField d) := shellSegmentDerivative z m (w 0) x.1 y.1 i k t
  have hjoint : Measurable (fun s : (ℤ → ShellField d) × unitInterval ↦ F s.2 s.1) :=
    measurable_shellSegmentDerivative z m x.1 y.1 hp i k
  have hnorm (t : unitInterval) : eLpNorm (F t) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (B * vecNorm v) := by
    let G (w : ℤ → ShellField d) := ShellField.matrixDerivativeNorm (oneShellTensorDerivative z m (w 0) (p t))
    refine (eLpNorm_mono_real (g := vecNorm v • G) (measurable_shellSegmentDerivative_at z m x.1 y.1 t (hp t t.2) i k).aestronglyMeasurable (fun w ↦ ?_)).trans ?_
    · rw [Real.norm_eq_abs]
      exact shell_derivative_apply_bound (oneShellTensorDerivative z m (w 0) (p t)) v i k
    · change eLpNorm (vecNorm v • G) (ENNReal.ofReal q) μ ≤ _
      rw [eLpNorm_const_smul, Real.enorm_of_nonneg (vecNorm_nonneg v)]
      exact (mul_le_mul_right (hB t) _).trans_eq (by rw [← ENNReal.ofReal_mul (vecNorm_nonneg v), mul_comm (vecNorm v)])
  have H := AZCondensed.Slopes.eLpNorm_spatial_average_le μ (volume : Measure unitInterval) _ hjoint hq hnorm
  exact (eLpNorm_congr_ae (p := ENNReal.ofReal q) (μ := μ)
    (.of_forall fun w ↦ (shell_segment_integral_eq_increment z m (w 0) x y hp i k).symm)).trans_le H

private theorem shell_unit_increment_moment :
    ∃ C : ℝ, 0 < C ∧
    ∀ (γ cstar : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z : Vec d) (m : ℕ) (x y : cube z (m : ℤ)),
      euclideanBall x.1 (1 / 8) ⊆ cube z (m : ℤ) → euclideanBall y.1 (1 / 8) ⊆ cube z (m : ℤ) →
    ∀ q : ℝ, 1 ≤ q →
      eLpNorm (fun w : ℤ → ShellField d ↦ matrixOperatorNorm
        (oneShellTensorAt z (m : ℤ) (w 0) x - oneShellTensorAt z (m : ℤ) (w 0) y))
        (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt q * vecNorm (x.1 - y.1)) := by
  obtain ⟨C, hC, h⟩ := one_shell_tensor_unit_pointwise_moments (d := d)
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨(d : ℝ) ^ 2 * C, mul_pos (pow_pos hd _) hC, ?_⟩
  intro γ cstar M hM _ z m x y hx hy q hq
  let Q := cube z (m : ℤ)
  let v := x.1 - y.1
  let p (t : ℝ) := y.1 + t • v
  let μ := M.P.toMeasure
  have hQc : Convex ℝ Q := by
    change Convex ℝ (cube z (m : ℤ))
    rw [Prelim.cube_eq_axisCube]
    exact convex_axisCube _ _
  have hp (t : ℝ) (ht : t ∈ unitInterval) : euclideanBall (p t) (1 / 8) ⊆ Q := shell_inset_segment hQc hx hy ht
  have hpQ (t : ℝ) (ht : t ∈ unitInterval) : p t ∈ Q := hp t ht (center_mem_euclideanBall _ (by norm_num))
  let X (w : ℤ → ShellField d) := oneShellTensorAt z (m : ℤ) (w 0) x - oneShellTensorAt z (m : ℤ) (w 0) y
  let : MeasurableSpace (ShellField.MatrixDerivative d) := borel _
  let : BorelSpace (ShellField.MatrixDerivative d) := ⟨rfl⟩
  have hX : Measurable X := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro k
    let L (a : Q) : Measurable (fun w : ℤ → ShellField d ↦ oneShellTensorAt z (m : ℤ) (w 0) a i k) :=
      (measurable_pi_apply k).comp ((measurable_pi_apply i).comp
        ((measurable_one_shell_tensor_at z (m : ℤ) a).comp (ShellField.measurable_shellCoordinate 0)))
    exact (L x).sub (L y)
  have hq' : 1 ≤ ENNReal.ofReal q := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq
  obtain ⟨_, hb⟩ := shell_matrix_operator_moment_of_entries (μ := μ) (T := X) hq' hX
    (B := C * Real.sqrt q * vecNorm v) (fun i k ↦ by
      have H := shell_unit_increment_entry_moment_transfer z (m : ℤ) M x y hp q hq
        (fun t ↦ (h γ cstar M hM z m ⟨p t, hpQ t t.2⟩ (hp t t.2) q hq).2.2.2) i k
      exact ⟨H.trans_lt ENNReal.ofReal_lt_top, H⟩)

  exact hb.trans_eq (by congr 1; dsimp only [v]; ring)

/-- Equation (4.8). The pointwise shell increment has the Gaussian moment bound times the normalized
distance between the observation points. -/
theorem eLpNorm_one_shell_tensor_sub_le :
    ∃ C : ℝ, 0 < C ∧
    ∀ (γ cstar : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z : Vec d) (m k : ℤ), k ≤ m →
    ∀ x y : cube z m,
    (∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x.1 - a)) →
    (∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (y.1 - a)) →
    ∀ q : ℝ, 1 ≤ q →
    AEStronglyMeasurable (fun ω ↦ oneShellTensorAt z m (ω k) x - oneShellTensorAt z m (ω k) y) M.P.toMeasure ∧
    eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm (oneShellTensorAt z m (ω k) x - oneShellTensorAt z m (ω k) y))
      (ENNReal.ofReal q) M.P.toMeasure ≤
      ENNReal.ofReal (C * Real.sqrt q * (3 : ℝ) ^ (γ * k) * (3 : ℝ) ^ (-k) *
        Book.Ch02.vecNorm (x.1 - y.1)) := by
  obtain ⟨C, hC, h⟩ := shell_unit_increment_moment (d := d)
  refine ⟨C, hC, ?_⟩
  intro γ cstar M hM hR z m k hkm x y hx hy q hq
  let r := (3 : ℝ) ^ (-k)
  let z' := r • z
  let x' : cube z' (m - k) := ⟨r • x.1, zpow_smul_mem_cube z m k x⟩
  let y' : cube z' (m - k) := ⟨r • y.1, zpow_smul_mem_cube z m k y⟩
  let a := (3 : ℝ) ^ (γ * (k : ℝ))
  let c := (3 : ℝ) ^ (-γ * (k : ℝ))
  have ha : 0 < a := by dsimp [a]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hc : c = a⁻¹ := by dsimp only [c, a]; rw [neg_mul, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
  have hsub : Measurable (fun p : Mat d × Mat d ↦ p.1 - p.2) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro l
    have H : Measurable (fun A : Mat d ↦ A i l) := (measurable_pi_apply l).comp (measurable_pi_apply i)
    exact (H.comp measurable_fst).sub (H.comp measurable_snd)
  let R (w : ℤ → ShellField d) := ShellField.rescale c ((3 : ℝ) ^ k) (w k)
  let F (j : ShellField d) := matrixOperatorNorm
    (oneShellTensorAt z' (m - k) j x' - oneShellTensorAt z' (m - k) j y')
  have hF : Measurable F := ShellField.continuous_matrixOperatorNorm.measurable.comp
    (hsub.comp ((measurable_one_shell_tensor_at _ _ x').prodMk (measurable_one_shell_tensor_at _ _ y')))
  have hRm : Measurable R := (ShellField.continuous_rescale _ _).measurable.comp
    (ShellField.measurable_shellCoordinate k)
  have hLaw : IdentDistrib (F ∘ R) (fun w : ℤ → ShellField d ↦ F (w 0))
      M.P.toMeasure M.P.toMeasure :=
    ⟨(hF.comp hRm).aemeasurable, (hF.comp (ShellField.measurable_shellCoordinate 0)).aemeasurable,
      map_normalized_shell_readout_eq M γ cstar hM k hF⟩
  have he (w : ℤ → ShellField d) : matrixOperatorNorm
      (oneShellTensorAt z m (w k) x - oneShellTensorAt z m (w k) y) = a * (F ∘ R) w := by
    have hx₀ : oneShellTensorAt z' (m - k) (R w) x' = c • oneShellTensorAt z m (w k) x :=
      one_shell_tensor_at_rescale z m k c (w k) x
    have hy₀ : oneShellTensorAt z' (m - k) (R w) y' = c • oneShellTensorAt z m (w k) y :=
      one_shell_tensor_at_rescale z m k c (w k) y
    change _ = a * matrixOperatorNorm (oneShellTensorAt z' (m - k) (R w) x' - oneShellTensorAt z' (m - k) (R w) y')
    rw [hx₀, hy₀, ← smul_sub, shell_matrix_operator_smul, hc, abs_of_nonneg (inv_nonneg.2 ha.le),
      ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  let : TopologicalSpace.PseudoMetrizableSpace (Mat d) := inferInstanceAs
    (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let : SecondCountableTopology (Mat d) := inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  let : BorelSpace (Mat d) := inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
  refine ⟨((hsub.comp ((measurable_one_shell_tensor_at z m x).prodMk (measurable_one_shell_tensor_at z m y))).comp
    (ShellField.measurable_shellCoordinate k)).aestronglyMeasurable, ?_⟩
  have hunit (m₀ : ℤ) (hm₀ : 0 ≤ m₀) (x₀ y₀ : cube z' m₀)
      (hx₀ : euclideanBall x₀.1 (1 / 8) ⊆ cube z' m₀) (hy₀ : euclideanBall y₀.1 (1 / 8) ⊆ cube z' m₀) :
      eLpNorm (fun w : ℤ → ShellField d ↦ matrixOperatorNorm
        (oneShellTensorAt z' m₀ (w 0) x₀ - oneShellTensorAt z' m₀ (w 0) y₀)) (ENNReal.ofReal q) M.P.toMeasure ≤
          ENNReal.ofReal (C * Real.sqrt q * vecNorm (x₀.1 - y₀.1)) := by
    lift m₀ to ℕ using hm₀
    exact h γ cstar M hM hR z' m₀ x₀ y₀ hx₀ hy₀ q hq
  have hB := hunit (m - k) (sub_nonneg.2 hkm) x' y' (shell_scaled_point_interior z m k hkm x hx)
    (shell_scaled_point_interior z m k hkm y hy)
  rw [show (fun w : ℤ → ShellField d ↦ matrixOperatorNorm (oneShellTensorAt z m (w k) x -
    oneShellTensorAt z m (w k) y)) = a • (F ∘ R) from funext he, eLpNorm_const_smul,
    Real.enorm_of_nonneg ha.le, hLaw.eLpNorm_eq]
  refine (mul_le_mul_right hB (ENNReal.ofReal a)).trans_eq ?_
  rw [← ENNReal.ofReal_mul ha.le]
  have hnorm : vecNorm (x'.1 - y'.1) = r * vecNorm (x.1 - y.1) := by
    change ‖toEuc (r • x.1 - r • y.1)‖ = r * ‖toEuc (x.1 - y.1)‖
    rw [← smul_sub, map_smul, norm_smul, Real.norm_of_nonneg hr.le]
  rw [hnorm]
  congr 1
  dsimp only [r, a]
  ring

end AZCondensed
