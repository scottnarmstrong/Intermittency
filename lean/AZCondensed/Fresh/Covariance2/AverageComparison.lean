module

public import AZCondensed.Fresh.AppShell.Average
import AZCondensed.Fresh.AppShell.Centring
import AZCondensed.Fresh.AppShell.Increment
import AZCondensed.Fresh.AppShell.NormMoment
import AZCondensed.Fresh.AppShell.ValueMoments
import AZCondensed.Fresh.AppShell.NestedScaling
import AZCondensed.Fresh.Covariance2.LimitComparison
import AZCondensed.Fresh.Covariance2.LimitCentring
import AZCondensed.Fresh.Covariance.MomentComparison
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.Prod
import AZCondensed.Prelim.Cubes.Geometry
import Algsuperdiff.Section5.Support.ZeroTraceSupNorm

/-! Proximity of an interior shell average to the infinite-volume unit shell. -/

public section

open MeasureTheory Homogenization Book.Ch02 Filter Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AZCondensed.Fresh.Covariance
open scoped ENNReal Topology Pointwise Matrix.Norms.Elementwise

namespace AZCondensed

variable {d : ℕ} [NeZero d]

private theorem covariance_shell_subtype_average (m : ℤ)
    {U : Set (Vec d)} (hU : MeasurableSet U) (hUQ : U ⊆ cube (0 : Vec d) m) (hU₀ : volume U ≠ 0)
    (j : ShellField d) (i l : Fin d) :
    let ν : Measure U := (volume U)⁻¹ • Measure.comap Subtype.val volume
    Integrable (fun y : U ↦ oneShellTensorAt 0 m j ⟨y.1, hUQ y.2⟩ i l) ν ∧
      volumeAverageMat U (oneShellTensor 0 m j) i l =
        ∫ y : U, oneShellTensorAt 0 m j ⟨y.1, hUQ y.2⟩ i l ∂ν := by
  intro ν
  let T (y : U) := oneShellTensorAt 0 m j ⟨y.1, hUQ y.2⟩ i l
  let A (y : Vec d) := oneShellTensor 0 m j y i l
  have he : T =ᵐ[Measure.comap (Subtype.val : U → Vec d) volume] (fun y : U ↦ A y.1) := by
    have H := (ae_restrict_iff_subtype hU).1 (ae_restrict_of_ae_restrict_of_subset hUQ
      (one_shell_tensor_at_continuous_ae_eq 0 m j).2)
    filter_upwards [H] with y hy
    exact congrFun (congrFun (hy (hUQ y.2)) i) l
  let : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) m)) :=
    isFiniteMeasure_restrict.2 (Model.cube_isDomain 0 m).2.1.measure_lt_top.ne
  have hentry : IntegrableOn A (cube 0 m) := by
    have hh := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp_memLp'
      (Lp.memLp (hilbertVectorL2ToVectorL2 (DivergenceFormProcess.Form.ZeroTraceSobolev.gradient
        (oneShellSolution 0 m j (Pi.single l 1)))))
    exact hh.integrable (by norm_num)
  have hi := (integrableOn_iff_comap_subtypeVal hU).1 (hentry.mono_set hUQ)
  refine ⟨(hi.congr he.symm).smul_measure (ENNReal.inv_ne_top.mpr hU₀), ?_⟩
  change (volume U).toReal⁻¹ * (∫ y in U, A y) = ∫ y : U, T y ∂ν
  rw [show ν = (volume U)⁻¹ • Measure.comap (Subtype.val : U → Vec d) volume from rfl,
    integral_smul_measure, ENNReal.toReal_inv, integral_congr_ae he]
  exact congrArg ((volume U).toReal⁻¹ * ·) (integral_subtype_comap hU A).symm

private theorem covariance_shell_entry_joint (m : ℤ) (i l : Fin d) :
    Measurable (fun p : cube (0 : Vec d) m × ShellField d ↦ oneShellTensorAt 0 m p.2 p.1 i l) := by
  let F (y : cube (0 : Vec d) m) (j : ShellField d) := oneShellTensorAt 0 m j y i l
  have hc (j : ShellField d) : Continuous (fun y ↦ F y j) :=
    (continuous_apply l).comp ((continuous_apply i).comp
      (one_shell_tensor_at_continuous_ae_eq 0 m j).1)
  have hm (y : cube (0 : Vec d) m) : Measurable (F y) :=
    (measurable_pi_apply l).comp ((measurable_pi_apply i).comp (measurable_one_shell_tensor_at 0 m y))
  exact measurable_uncurry_of_continuous_of_measurable (u := F) hc hm

private theorem covariance_shell_average_entry_measurable (m : ℤ)
    {V : Set (Vec d)} (hVQ : V ⊆ cube (0 : Vec d) m) (i l : Fin d) :
    Measurable (fun p : (ℤ → ShellField d) × V ↦
      oneShellTensorAt 0 m (p.1 0) ⟨p.2.1, hVQ p.2.2⟩ i l) := by
  let Ω := ℤ → ShellField d
  let Q := cube (0 : Vec d) m
  let g (y : V) : Q := ⟨y.1, hVQ y.2⟩
  have hc : Measurable (Subtype.val : V → Vec d) := measurable_subtype_coe
  have hg : Measurable g := hc.subtype_mk
  have hs : Measurable (Prod.snd : Ω × V → V) := measurable_snd
  have hf : Measurable (Prod.fst : Ω × V → Ω) := measurable_fst
  have hfst : Measurable (fun p : Ω × V ↦ g p.2) := hg.comp hs
  have hsnd : Measurable (fun p : Ω × V ↦ p.1 0) :=
    (ShellField.measurable_shellCoordinate 0).comp hf
  let T (p : Ω × V) : Q × ShellField d := (g p.2, p.1 0)
  have hT : Measurable T := hfst.prodMk hsnd
  let E (p : Q × ShellField d) := oneShellTensorAt 0 m p.2 p.1 i l
  have hE : Measurable E := covariance_shell_entry_joint m i l
  change Measurable (E ∘ T)
  exact hE.comp hT

omit [NeZero d] in
private theorem covariance_frontier_margin (x : Vec d) (m : ℤ)
    (hx : x ∈ cube (0 : Vec d) m)
    (h : ∀ a ∈ frontier (cube (0 : Vec d) m), (3 : ℝ) ^ m / 4 ≤ vecNorm (x - a)) :
    ‖x‖ ≤ (3 : ℝ) ^ m / 4 := by
  let r : ℝ := (1 / 2 : ℝ) * (3 : ℝ) ^ m
  have hr : 0 < r := by dsimp [r]; positivity
  have hxi (i : Fin d) : |x i| < r := by
    simpa only [sub_zero, Pi.zero_apply] using (Prelim.mem_cube_iff_coord.1 hx i)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  let t := if 0 ≤ x i then r else -r
  let a := Function.update x i t
  have hai : |a i| = r := by
    change |Function.update x i t i| = r
    rw [Function.update_self]
    dsimp only [t]
    split <;> simp only [abs_neg, abs_of_pos hr]
  have ha : ‖a‖ = r := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg hr.le).2 fun j ↦ ?_)
      (hai ▸ (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm a i))
    by_cases hj : j = i
    · rw [hj, Real.norm_eq_abs, hai]
    · simpa only [a, Function.update_of_ne hj, Real.norm_eq_abs] using (hxi j).le
  have hset : cube (0 : Vec d) m = Algsuperdiff.Section5.Support.cubeSetAt 0 m := by
    rw [Algsuperdiff.Section5.Support.cubeSetAt_zero_eq_openCubeSet]
    change (0 : Vec d) +ᵥ openCubeSet (originCube d m) = _
    exact zero_vadd _ _
  have haf : a ∈ frontier (cube (0 : Vec d) m) := by
    rw [hset, Algsuperdiff.Section5.Support.mem_frontier_cubeSetAt_iff, sub_zero, ha]
  have hdiff : x - a = Pi.single i (x i - t) := by
    ext j
    by_cases hj : j = i
    · subst j
      simp only [Pi.sub_apply, a, Function.update_self, Pi.single_eq_same]
    · simp only [Pi.sub_apply, a, Function.update_of_ne hj, sub_self, Pi.single_eq_of_ne hj]
  have hh := h a haf
  rw [hdiff, vecNorm] at hh
  change (3 : ℝ) ^ m / 4 ≤ ‖PiLp.single (β := fun _ : Fin d ↦ ℝ) 2 i (x i - t)‖ at hh
  rw [PiLp.norm_single, Real.norm_eq_abs] at hh
  change |x i| ≤ (3 : ℝ) ^ m / 4
  rcases le_or_gt 0 (x i) with hxi₀ | hxi₀
  · have hh' : (3 : ℝ) ^ m / 4 ≤ |x i - r| := by simpa only [t, ite_eq_left hxi₀] using hh
    have hhx := hxi i
    rw [abs_of_nonneg hxi₀] at hhx ⊢
    rw [abs_of_nonpos (by linarith only [hhx])] at hh'
    dsimp [r] at *
    linarith only [hh']
  · have hh' : (3 : ℝ) ^ m / 4 ≤ |x i - -r| := by simpa only [t, ite_eq_right hxi₀.not_ge] using hh
    have hhx := hxi i
    rw [abs_of_neg hxi₀] at hhx ⊢
    rw [abs_of_nonneg (by linarith only [hhx])] at hh'
    dsimp [r] at *
    linarith only [hh']

/-- Equation (4.29). The interior average of the finite unit-shell solution is close in `L²` to the
infinite-volume field at a point of the averaging set. -/
theorem one_shell_average_limit_comparison :
    ∃ C : ℝ, 0 < C ∧
    ∀ (γ cstar : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (W : (ℤ → ShellField d) → Vec d → Mat d),
    (∀ᵐ ω ∂M.P.toMeasure, Continuous (W ω) ∧
      ∀ K : Set (Vec d), IsCompact K → ∀ ε > (0 : ℝ),
        ∀ᶠ n : ℕ in atTop, ∀ x : cube (0 : Vec d) (n : ℤ), x.1 ∈ K →
          dist (oneShellTensorAt 0 n (ω 0) x) (W ω x.1) < ε) →
    ∀ (m : ℤ), 0 ≤ m → ∀ U : Set (Vec d), NullMeasurableSet U volume →
      U ⊆ cube (0 : Vec d) m → 0 < volume U →
      (∀ y ∈ U, ∀ a ∈ frontier (cube (0 : Vec d) m), (3 : ℝ) ^ m / 4 ≤ vecNorm (y - a)) →
      ∀ x ∈ U,
        let D (ω : ℤ → ShellField d) := volumeAverageMat U (oneShellTensor 0 m (ω 0)) - W ω x
        MemLp (fun ω ↦ matrixOperatorNorm (D ω)) 2 M.P.toMeasure ∧
          eLpNorm (fun ω ↦ matrixOperatorNorm (D ω)) 2 M.P.toMeasure ≤ ENNReal.ofReal
            (C * (Metric.diam ((WithLp.toLp 2 : Vec d → EuclideanSpace ℝ (Fin d)) '' U) +
              (3 : ℝ) ^ (-(d : ℝ) * (m : ℝ) / 2))) := by
  obtain ⟨A, hA, hInc⟩ := eLpNorm_one_shell_tensor_sub_le (d := d)
  obtain ⟨B, hB, hCompare⟩ :=
    one_shell_limit_comparison_of_inputs (eLpNorm_one_shell_tensor_nested_sub_le (d := d))
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  let C := A * Real.sqrt 2 + B
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨(d : ℝ) ^ 2 * C, by positivity, ?_⟩
  intro γ cstar M hM hR W hW m hm U hU hUQ hU₀ hmargin x hx D
  let μ := M.P.toMeasure
  let Q := cube (0 : Vec d) m
  have hqx : x ∈ Q := hUQ hx
  obtain ⟨V, hVU, hV, hVUae⟩ := hU.exists_measurable_subset_ae_eq
  have hVQ := hVU.trans hUQ
  have hvol : volume V = volume U := measure_congr hVUae
  have hV₀ : volume V ≠ 0 := (hvol ▸ hU₀).ne'
  have hVfin : volume V ≠ ⊤ :=
    ((measure_mono hVQ).trans_lt (Model.cube_isDomain 0 m).2.1.measure_lt_top).ne
  let ν : Measure V := (volume V)⁻¹ • Measure.comap Subtype.val volume
  let : IsProbabilityMeasure ν := ⟨by
    rw [Measure.smul_apply, smul_eq_mul, comap_subtype_coe_apply hV, image_univ,
      Subtype.range_coe, ENNReal.inv_mul_cancel hV₀ hVfin]⟩
  obtain ⟨_, _, F, hF, hFae⟩ :=
    one_shell_limit_centered_measurable_of_inputs eLpNorm_one_shell_tensor_nested_sub_le
      eLpNorm_one_shell_tensor_le one_shell_tensor_at_centered_measurable γ cstar M hM hR W hW x
  let G (ω : ℤ → ShellField d) (y : V) := oneShellTensorAt 0 m (ω 0) ⟨y.1, hVQ y.2⟩
  let D' (ω : ℤ → ShellField d) := volumeAverageMat U (oneShellTensor 0 m (ω 0)) - F (ω 0)
  have hDₘ : Measurable D' := by
    obtain ⟨_, _, h⟩ := one_shell_tensor_volume_average_moment (d := d)
    exact (((h γ cstar M hM hR 0 m 0 hm U hU hUQ hU₀ hmargin 2 (by norm_num)).1).comp
      (ShellField.measurable_shellCoordinate 0)).sub (hF.comp (ShellField.measurable_shellCoordinate 0))
  let δ := Metric.diam ((WithLp.toLp 2 : Vec d → EuclideanSpace ℝ (Fin d)) '' U)
  let b := (3 : ℝ) ^ (-(d : ℝ) * (m : ℝ) / 2)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hdiam (y : V) : vecNorm (y.1 - x) ≤ δ := by
    have hbounded := ((Model.cube_isDomain 0 m).2.1.subset hUQ).isCompact_closure
      |>.image (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ))
    have hh := Metric.dist_le_diam_of_mem (s := (WithLp.toLp 2 : Vec d → EuclideanSpace ℝ (Fin d)) '' U)
      (hbounded.isBounded.subset (image_mono subset_closure))
      (mem_image_of_mem _ (hVU y.2)) (mem_image_of_mem _ hx)
    rwa [dist_eq_norm, ← WithLp.toLp_sub] at hh
  have hentry (i l : Fin d) : MemLp (fun ω ↦ D' ω i l) 2 μ ∧
      eLpNorm (fun ω ↦ D' ω i l) 2 μ ≤ ENNReal.ofReal (C * (δ + b)) := by
    let J (ω : ℤ → ShellField d) (y : V) := G ω y i l - F (ω 0) i l
    have hF' : Measurable (fun ω : ℤ → ShellField d ↦ F (ω 0) i l) :=
      (measurable_pi_apply l).comp ((measurable_pi_apply i).comp
        (hF.comp (ShellField.measurable_shellCoordinate 0)))
    have hJ : StronglyMeasurable (Function.uncurry J) :=
      ((covariance_shell_average_entry_measurable m hVQ i l).sub
        (hF'.comp measurable_fst)).stronglyMeasurable
    have hbound (y : V) : eLpNorm (fun ω ↦ J ω y) 2 μ ≤ ENNReal.ofReal (C * (δ + b)) := by
      let X (ω : ℤ → ShellField d) := oneShellTensorAt 0 m (ω 0) ⟨x, hqx⟩
      let E (ω : ℤ → ShellField d) := G ω y i l - X ω i l
      let H (ω : ℤ → ShellField d) := W ω x i l - X ω i l
      have hE := hInc γ cstar M hM hR 0 m 0 hm ⟨y.1, hVQ y.2⟩ ⟨x, hqx⟩
        (hmargin y.1 (hVU y.2)) (hmargin x hx) 2 (by norm_num)
      have hEm : AEStronglyMeasurable E μ :=
        (continuous_apply l).comp_aestronglyMeasurable
          ((continuous_apply i).comp_aestronglyMeasurable hE.1)
      have hE' : eLpNorm E 2 μ ≤ ENNReal.ofReal (A * Real.sqrt 2 * δ) := by
        have hle : eLpNorm (fun ω ↦ matrixOperatorNorm (G ω y - X ω)) 2 μ ≤
            ENNReal.ofReal (A * Real.sqrt 2 * vecNorm (y.1 - x)) := by
          simpa only [X, G, ENNReal.ofReal_ofNat, Int.cast_zero, mul_zero, Real.rpow_zero,
            mul_one, neg_zero, zpow_zero] using hE.2
        refine (eLpNorm_mono_ae_real hEm (ae_of_all _ fun ω ↦ ?_)).trans (hle.trans ?_)
        · rw [Real.norm_eq_abs]
          exact abs_entry_le_matrixOperatorNorm (G ω y - X ω) i l
        · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hdiam y) (by positivity))
      have hHm : AEStronglyMeasurable H μ :=
        (hF'.aestronglyMeasurable.congr (hFae.mono fun ω h ↦
          (congrFun (congrFun h i) l).symm)).sub
          ((measurable_pi_apply l).comp ((measurable_pi_apply i).comp
            ((measurable_one_shell_tensor_at 0 m ⟨x, hqx⟩).comp
              (ShellField.measurable_shellCoordinate 0)))).aestronglyMeasurable
      have hH' : eLpNorm H 2 μ ≤ ENNReal.ofReal (B * b) := by
        have hh : ‖x - (0 : Vec d)‖ ≤ (3 : ℝ) ^ m / 4 := by
          simpa only [sub_zero] using covariance_frontier_margin x m hqx (hmargin x hx)
        refine (eLpNorm_mono_ae_real hHm
          (g := fun ω ↦ matrixOperatorNorm (W ω x - X ω)) (ae_of_all _ fun ω ↦ ?_)).trans
          (hCompare γ cstar M hM hR W hW 0 m hm x hh hqx).2
        rw [Real.norm_eq_abs]
        exact abs_entry_le_matrixOperatorNorm (W ω x - X ω) i l
      have heq : (fun ω ↦ J ω y) =ᵐ[μ] E - H := by
        filter_upwards [hFae] with ω hw
        change G ω y i l - F (ω 0) i l = E ω - H ω
        rw [← hw]
        simp only [E, H, sub_sub_sub_cancel_right]
      rw [eLpNorm_congr_ae heq]
      refine (eLpNorm_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
        ((add_le_add hE' hH').trans ?_)
      have hd' : 0 ≤ δ := Metric.diam_nonneg
      have hA' : 0 ≤ A * Real.sqrt 2 := by positivity
      rw [← ENNReal.ofReal_add (mul_nonneg hA' hd') (mul_nonneg hB.le hb)]
      apply ENNReal.ofReal_le_ofReal
      dsimp only [C]
      nlinarith only [mul_nonneg hA' hb, mul_nonneg hB.le hd']
    have hJbound := eLpNorm_integral_le_of_uniform_bound (ν := ν) hJ (ae_of_all ν hbound)
    have hEq : (fun ω ↦ D' ω i l) = fun ω ↦ ∫ y, J ω y ∂ν := by
      funext ω
      have hAvg := covariance_shell_subtype_average m hV hVQ hV₀ (ω 0) i l
      change volumeAverageMat U (oneShellTensor 0 m (ω 0)) i l - F (ω 0) i l = _
      rw [show volumeAverageMat U (oneShellTensor 0 m (ω 0)) =
          volumeAverageMat V (oneShellTensor 0 m (ω 0)) by
        ext a k
        simp only [volumeAverageMat, volumeAverage, hvol, Measure.restrict_congr_set hVUae],
        hAvg.2]
      change (∫ y : V, G ω y i l ∂ν) - F (ω 0) i l = ∫ y : V, G ω y i l - F (ω 0) i l ∂ν
      rw [integral_sub hAvg.1 (integrable_const _), integral_const, probReal_univ, one_smul]
    have h := (eLpNorm_congr_ae (Eventually.of_forall (congrFun hEq))).trans_le hJbound
    exact ⟨h.trans_lt ENNReal.ofReal_lt_top, h⟩
  have hD₀ := shell_matrix_operator_moment_of_entries (p := (2 : ℝ≥0∞))
    (by norm_num) hDₘ hentry
  have heq : (fun ω ↦ matrixOperatorNorm (D ω)) =ᵐ[μ]
      (fun ω ↦ matrixOperatorNorm (D' ω)) := by
    filter_upwards [hFae] with ω hw
    change matrixOperatorNorm (volumeAverageMat U (oneShellTensor 0 m (ω 0)) - W ω x) = _
    rw [hw]
  refine ⟨hD₀.1.ae_eq heq.symm, (eLpNorm_congr_ae heq).trans_le ?_⟩
  simpa only [mul_assoc, Int.cast_natCast] using hD₀.2

end AZCondensed
