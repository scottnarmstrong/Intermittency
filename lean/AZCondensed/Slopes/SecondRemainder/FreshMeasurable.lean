module

public import AZCondensed.Frozen.Defs.freshPairMatrix
import AZCondensed.Frozen.eq_solution_iff
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CorrectorMeasurableForcing

/-! Measurability of the fresh matrix used as boundary data for the comparison. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector
open scoped ENNReal Pointwise RealInnerProductSpace

namespace AZCondensed.Slopes

variable {d : ℕ}

private theorem freshGradient_lipschitz [NeZero d] {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U) {σ : ℝ} (hσ : 0 < σ)
    (ha : IsUniformlyElliptic U (fun _ ↦ σ • (1 : Mat d))) (e : Vec d) :
    LipschitzWith (Real.toNNReal σ⁻¹) (fun f : HilbertVectorL2 U ↦
      ZeroTraceSobolev.gradient (solutionZeroTrace U hU _ ha e (hilbertVectorL2ToVectorL2 f))) := by
  let : IsFiniteMeasure (volumeMeasureOn U) := isFiniteMeasure_restrict.2 hU.2.measure_lt_top.ne
  let D := ZeroTraceSobolev.gradient (U := U)
  let w (f : HilbertVectorL2 U) := solutionZeroTrace U hU _ ha e (hilbertVectorL2ToVectorL2 f)
  let X := Lp.const 2 (volumeMeasureOn U) (HilbertVec.ofVec e)
  have he (f : HilbertVectorL2 U) (v : ZeroTraceSobolev U) :
      ⟪σ • (X + D (w f)), D v⟫ = -⟪f, D v⟫ := by
    have hw := (eq_solution_iff U hU _ ha e (hilbertVectorL2ToVectorL2 f) (w f)).1 rfl v
    rw [L2.inner_def, L2.inner_def]
    refine (integral_congr_ae ?_).trans (hw.trans (congrArg Neg.neg (integral_congr_ae ?_)))
    · filter_upwards [Lp.coeFn_smul σ (X + D (w f)), Lp.coeFn_add X (D (w f)),
        Lp.coeFn_const 2 (volumeMeasureOn U) (HilbertVec.ofVec e),
        coeFn_hilbertVectorL2ToVectorL2 (D (w f)), coeFn_hilbertVectorL2ToVectorL2 (D v)]
        with x hs hadd hX hf hv
      rw [hs, Pi.smul_apply, hadd, Pi.add_apply, show X x = HilbertVec.ofVec e from hX,
        HilbertVec.inner_def, hf, hv, smul_matVecMul,
        show matVecMul (1 : Mat d) (e + (D (w f) x).toVec) = _ from Matrix.one_mulVec _]
      rfl
    · filter_upwards [coeFn_hilbertVectorL2ToVectorL2 f, coeFn_hilbertVectorL2ToVectorL2 (D v)]
        with x hf hv
      rw [hf, hv, HilbertVec.inner_def]
  apply LipschitzWith.of_dist_le_mul
  intro f g
  let v := w f - w g
  have heq : σ * ‖D v‖ ^ 2 = -⟪f - g, D v⟫ := by
    have h := congrArg₂ Sub.sub (he f v) (he g v)
    change ⟪σ • (X + D (w f)), D v⟫ - ⟪σ • (X + D (w g)), D v⟫ =
      -⟪f, D v⟫ - -⟪g, D v⟫ at h
    rw [← inner_sub_left, ← smul_sub, add_sub_add_left_eq_sub, ← map_sub,
      real_inner_smul_left, real_inner_self_eq_norm_sq] at h
    exact h.trans (by rw [inner_sub_left]; ring)
  have hle : σ * ‖D v‖ ^ 2 ≤ ‖f - g‖ * ‖D v‖ := by
    rw [heq]
    exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have hbound : ‖D v‖ ≤ σ⁻¹ * ‖f - g‖ := by
    obtain ho | hpos := (norm_nonneg (D v)).eq_or_lt
    · rw [← ho]
      positivity
    apply (le_inv_mul_iff₀ hσ).2
    exact le_of_mul_le_mul_right (by simpa only [pow_two, mul_assoc] using hle) hpos
  simpa only [dist_eq_norm, w, v, D, map_sub,
    Real.coe_toNNReal _ (inv_nonneg.2 hσ.le)] using hbound

private theorem freshForcing_representative (m L : ℤ) (e : Vec d) {U : Set (Vec d)}
    (hU : U = openCubeSet (originCube d m)) :
    ∃ F : (ℤ → ShellField d) → HilbertVectorL2 U, StronglyMeasurable F ∧
      ∀ ω, hilbertVectorL2ToVectorL2 (F ω) =ᵐ[volume.restrict U]
        fun x ↦ matVecMul (ShellField.sum (Finset.Ioc L m) ω x) e := by
  subst U
  let F := freshShellForcingL2 (originCube d m) (-1) L m e
  refine ⟨F, (measurable_freshShellForcingL2 (originCube d m) (-1) L m e).stronglyMeasurable, ?_⟩
  intro ω
  have hc := (continuous_streamForcing (-1) ω L m e).neg
  filter_upwards [coeFn_hilbertVectorL2ToVectorL2 (F ω),
    coeFn_toHilbertVectorL2OfVecField (memVectorL2_openCubeSet_of_continuous
      (originCube d m) hc)] with x hx hx'
  rw [hx, show F ω x = _ from hx']
  change (-streamForcing (-1) ω L m e) x = _
  simp only [Pi.neg_apply, streamForcing, neg_smul, one_smul, neg_neg]
  congr 1
  ext i j
  rw [Cutoff.finiteShellIncrement_apply_entry, ShellField.sum_apply, Matrix.sum_apply]

private theorem freshGradient_stronglyMeasurable (M : ABKModel d) (m : ℤ)
    (g : ℕ) (e : Vec d) :
    StronglyMeasurable (fun ω ↦ ZeroTraceSobolev.gradient (freshSolutionZeroTrace M 0 m g ω e)) := by
  let := neZero_of_model M
  let U := cube (0 : Vec d) m
  let L : ℤ := m - g
  have hQ : U = openCubeSet (originCube d m) := by
    change (0 : Vec d) +ᵥ openCubeSet (originCube d m) = _
    rw [zero_vadd]
  obtain ⟨F, hF, hForce⟩ := freshForcing_representative m L e hQ
  let σ := sigmaBar M L
  have hD : IsOpen U ∧ Bornology.IsBounded U :=
    ⟨(Model.cube_isDomain 0 m).1, (Model.cube_isDomain 0 m).2.1⟩
  have hσ : 0 < σ := (Annealed.sigmaBar M L).2
  have ha : IsUniformlyElliptic U (fun _ ↦ σ • (1 : Mat d)) := by
    refine ⟨fun i j ↦ memLp_top_const ((σ • (1 : Mat d)) i j),
      σ, hσ, ae_of_all _ fun _ ζ ↦ le_of_eq ?_⟩
    rw [smul_matVecMul, show matVecMul (1 : Mat d) ζ = ζ from Matrix.one_mulVec ζ,
      vecDot_smul_right, vecNormSq]
  have he (ω : ℤ → ShellField d) :
      freshSolutionZeroTrace M 0 m g ω e =
        solutionZeroTrace U hD _ ha e (hilbertVectorL2ToVectorL2 (F ω)) := by
    unfold freshSolutionZeroTrace
    dsimp only
    congr 1
    exact Lp.ext (MemLp.coeFn_toLp _ |>.trans (hForce ω).symm)
  simp_rw [he]
  exact (freshGradient_lipschitz hD hσ ha e).continuous.comp_stronglyMeasurable hF

theorem measurable_freshPairMatrix_centered (M : ABKModel d) (z : Vec d) (m L : ℤ)
    (hS : cube z (L - 2) ⊆ cube (0 : Vec d) m) :
    Measurable (freshPairMatrix M 0 z m L) := by
  let U := cube (0 : Vec d) m
  let S := cube z (L - 2)
  let : IsFiniteMeasure (volumeMeasureOn U) :=
    isFiniteMeasure_restrict.2 (Model.cube_isDomain 0 m).2.1.measure_lt_top.ne
  have hSm : @MeasurableSet (Vec d) MeasurableSpace.pi S :=
    (Model.cube_isDomain z (L - 2)).1.measurableSet
  apply measurable_pi_iff.2
  intro i
  apply measurable_pi_iff.2
  intro j
  let w (ω : ℤ → ShellField d) := ZeroTraceSobolev.gradient
    (freshSolutionZeroTrace M 0 m (m - L).toNat ω (Pi.single j 1))
  let G := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).compLpL 2
    (volumeMeasureOn U)).comp hilbertVectorL2ToVectorL2
  have hG := G.continuous.comp_stronglyMeasurable
    (freshGradient_stronglyMeasurable M m (m - L).toNat (Pi.single j 1))
  have he (ω : ℤ → ShellField d) :
      freshPairMatrix M 0 z m L ω i j =
        (1 : Mat d) i j + (volume S).toReal⁻¹ * scalarL2SetIntegralCLM S hSm (G (w ω)) := by
    change (1 : Mat d) i j + (volume S).toReal⁻¹ *
      (∫ x in S, hilbertVectorL2ToVectorL2 (w ω) x i) = _
    have hint := scalarL2SetIntegralCLM_apply (U := U) S hSm (G (w ω))
    change _ = ∫ x, G (w ω) x ∂(volume.restrict U).restrict S at hint
    rw [Measure.restrict_restrict hSm, Set.inter_eq_left.2 hS] at hint
    apply congrArg ((1 : Mat d) i j + (volume S).toReal⁻¹ * ·)
    refine (integral_congr_ae ?_).trans hint.symm
    have hGω : (G (w ω) : Vec d → ℝ) =ᵐ[volume.restrict U]
        fun x ↦ hilbertVectorL2ToVectorL2 (w ω) x i :=
      ContinuousLinearMap.coeFn_compLpL _ _
    have hGω' : (G (w ω) : Vec d → ℝ) =ᵐ[volume.restrict S]
        fun x ↦ hilbertVectorL2ToVectorL2 (w ω) x i :=
      ae_restrict_of_ae_restrict_of_subset hS hGω
    exact hGω'.symm
  simp_rw [he]
  exact measurable_const.add (((scalarL2SetIntegralCLM S hSm).continuous.comp_stronglyMeasurable
    hG).measurable.const_mul _)

end AZCondensed.Slopes
