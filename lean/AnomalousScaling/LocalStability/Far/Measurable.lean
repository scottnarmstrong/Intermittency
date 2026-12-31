module

public import AnomalousScaling.LocalStability.Defs.Quantities
public import AnomalousScaling.LocalStability.Exact.Adjoint
public import AnomalousScaling.Frozen.Defs.farSigma
public import AnomalousScaling.Frozen.Defs.sigmaIoc
public import AnomalousScaling.Frozen.Defs.sigmaBar
import AnomalousScaling.LocalStability.Meas.Mean
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.LocalStability.Meas.Solution
import AnomalousScaling.LocalStability.Whitney.Packing
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Measurability of the far-adjoint energy

Each term in the Whitney sum is a continuous squared (L^2) norm of the
difference of the restricted gradients. Thus the measurability of the adjoint
solutions suffices for AZ `sections/12-local-stability.tex:359`.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.LocalStability.Whitney
open scoped ENNReal

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

private noncomputable def far_restrictL2 {V W : Set (Vec d)} (h : V ⊆ W)
    (u : HilbertVectorL2 W) : HilbertVectorL2 V :=
  ((Lp.memLp u).mono_measure (Measure.restrict_mono h le_rfl)).toLp u

private theorem far_continuous_restrictL2 {V W : Set (Vec d)} (h : V ⊆ W) :
    Continuous (far_restrictL2 h : HilbertVectorL2 W → HilbertVectorL2 V) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun f g ↦ ?_)
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, far_restrictL2, far_restrictL2,
    ← MemLp.toLp_sub, Lp.norm_toLp, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
  rw [eLpNorm_congr_ae (Lp.coeFn_sub f g)]
  exact eLpNorm_mono_measure _ (Measure.restrict_mono h le_rfl)

private theorem far_lintegral_gradient_diff {V W U : Set (Vec d)} (hVW : V ⊆ W) (hVU : V ⊆ U)
    (f : HilbertVectorL2 W) (g : HilbertVectorL2 U) {c : ℝ} (hc : 0 ≤ c) :
    (∫⁻ x in V, ENNReal.ofReal (c * vecNormSq
      (hilbertVectorL2ToVectorL2 g x - hilbertVectorL2ToVectorL2 f x))) =
      ENNReal.ofReal (c * ‖far_restrictL2 hVU g - far_restrictL2 hVW f‖ ^ 2) := by
  let G := far_restrictL2 hVU g - far_restrictL2 hVW f
  have hr {S : Set (Vec d)} (h : V ⊆ S) (u : HilbertVectorL2 S) :
      far_restrictL2 h u =ᵐ[volume.restrict V] u := MemLp.coeFn_toLp _
  have hf := (ae_mono (Measure.restrict_mono hVW le_rfl)) (coeFn_hilbertVectorL2ToVectorL2 f)
  have hg := (ae_mono (Measure.restrict_mono hVU le_rfl)) (coeFn_hilbertVectorL2ToVectorL2 g)
  have hG := (Lp.coeFn_sub (far_restrictL2 hVU g) (far_restrictL2 hVW f)).trans
    ((hr hVU g).sub (hr hVW f))
  have heq : (fun x ↦ vecNormSq
      (hilbertVectorL2ToVectorL2 g x - hilbertVectorL2ToVectorL2 f x)) =ᵐ[volume.restrict V]
      fun x ↦ ‖G x‖ ^ 2 := by
    filter_upwards [hf, hg, hG] with x hx hy hz
    rw [hx, hy, hz, HilbertVec.norm_sq_eq_vecDot]
    rfl
  have hI : Integrable (fun x ↦ ‖G x‖ ^ 2) (volume.restrict V) :=
    (Lp.memLp G).integrable_norm_pow (by norm_num)
  rw [lintegral_congr_ae (heq.mono fun _ hx ↦ congrArg (fun r : ℝ ↦ ENNReal.ofReal (c * r)) hx),
    ← ofReal_integral_eq_lintegral_ofReal (hI.const_mul c)
      (ae_of_all _ fun x ↦ mul_nonneg hc (sq_nonneg ‖G x‖)),
    integral_const_mul]
  congr 2
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ (real_inner_self_eq_norm_sq _).symm)

/-- The far-adjoint energy is measurable for measurable families of zero-trace functions
on two domains containing the patch. -/
theorem measurable_farEnergySq_of_stronglyMeasurable [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {W U W' : Set (Vec d)} {L' : ℤ} {σ : ℤ → ℝ} (hσ : ∀ l, 0 ≤ σ l)
    (hW : patch W' L' ⊆ W) (hU : patch W' L' ⊆ U)
    {φ : Ω → ZeroTraceSobolev W} {φp : Ω → ZeroTraceSobolev U}
    (hφ : StronglyMeasurable φ) (hφp : StronglyMeasurable φp) :
    Measurable fun ω ↦ farEnergySq σ W' L' (fun x ↦
      hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (φp ω)) x -
        hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (φ ω)) x) := by
  unfold farEnergySq
  refine measurable_const.mul (Measurable.tsum fun Q ↦ measurable_const.mul ?_)
  let V := dilatedCube 5 Q.1
  have hV : V ⊆ patch W' L' := (dilatedCube_mono Q.1 (by norm_num)).trans
    (whitney_partition_b Q.2).2.2.2.2
  have hp := ((far_continuous_restrictL2 (hV.trans hU)).comp
    ZeroTraceSobolev.gradient.continuous).comp_stronglyMeasurable hφp
  have hh := ((far_continuous_restrictL2 (hV.trans hW)).comp
    ZeroTraceSobolev.gradient.continuous).comp_stronglyMeasurable hφ
  have hmeas := (hp.sub hh).measurable
  have heq (ω : Ω) :
      (⨍⁻ x in V, ENNReal.ofReal (σ (Q.1.scale + 2) * vecNormSq
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (φp ω)) x -
          hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (φ ω)) x)) ∂volume) =
      ENNReal.ofReal (σ (Q.1.scale + 2) *
        ‖far_restrictL2 (hV.trans hU) (ZeroTraceSobolev.gradient (φp ω)) -
          far_restrictL2 (hV.trans hW) (ZeroTraceSobolev.gradient (φ ω))‖ ^ 2) / volume V := by
    rw [setLAverage_eq, far_lintegral_gradient_diff (hV.trans hW) (hV.trans hU)
      _ _ (hσ (Q.1.scale + 2))]
  change Measurable (fun ω ↦ ⨍⁻ x in V, ENNReal.ofReal (σ (Q.1.scale + 2) * vecNormSq
    (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (φp ω)) x -
      hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (φ ω)) x)) ∂volume)
  simp_rw [heq]
  exact ((hmeas.norm.pow_const _).const_mul _).ennreal_ofReal.div_const _

/-- The squared far-adjoint energy is measurable for the joined far/upper-shell
sigma-algebra, for the solutions in the two modified fields. -/
theorem measurable_loc_farEnergySq [NeZero d] (M : ABKModel d) {n L' L m : ℤ}
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m)
    (hlo : ∃ c > 0, ∀ l, c ≤ sigmaBar M l) (hhi : ∃ B, ∀ l ≤ L' + 1, sigmaBar M l ≤ B)
    (h₁ : cube (latticePt n i.1.2) L' ⊆ cube (latticePt n i.1.1) L)
    (h₂ : cube (latticePt n i.1.1) L ⊆ cube (0 : Vec d) m) (ζ : Vec d) :
    let W' := cube (latticePt n i.1.2) L'
    let W := cube (latticePt n i.1.1) L
    let U := cube (0 : Vec d) m
    patch W' L' ⊆ W →
    ∀ (φ : (ℤ → ShellField d) → ZeroTraceSobolev W)
      (φp : (ℤ → ShellField d) → ZeroTraceSobolev U),
    (∀ ω, IsWeakSolution W (fun x ↦ matTranspose (patchCoeff M.nu (sigmaBar M) W' L' L ω x)) 0
      (((memLp_readoutFlux (latticePt n i.1.2) L' ζ).restrict W).toLp _) (φ ω)) →
    (∀ ω, IsWeakSolution U
      (fun x ↦ matTranspose (patchCoeffFine M.nu (sigmaBar M) W' L' L m ω x)) 0
      (((memLp_readoutFlux (latticePt n i.1.2) L' ζ).restrict U).toLp _) (φp ω)) →
    Measurable[farSigma M i ⊔ sigmaIoc M L' m] fun ω ↦
      farEnergySq (sigmaBar M) W' L' (fun x ↦
        hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (φp ω)) x -
          hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (φ ω)) x) := by
  intro W' W U hpatch φ φp hφ hφp
  obtain ⟨hm, hmp, -⟩ := measurable_patch_of_pair M hs i (σbar := sigmaBar M) hlo hhi h₁ h₂
  let : MeasurableSpace (ℤ → ShellField d) := farSigma M i ⊔ sigmaIoc M L' m
  have hW := cube_isDomain (latticePt n i.1.1) L
  have hU := cube_isDomain (0 : Vec d) m
  refine measurable_farEnergySq_of_stronglyMeasurable
    (fun l ↦ (Annealed.sigmaBar M l).2.le) hpatch (hpatch.trans h₂) ?_ ?_
  · let a := fun ω x ↦ matTranspose (patchCoeff M.nu (sigmaBar M) W' L' L ω x)
    have ha ω : IsUniformlyElliptic W (a ω) :=
      isUniformlyElliptic_matTranspose (isUniformlyElliptic_patchCoeff M.nu_pos hlo hhi hW.2.1)
    have hsol := stronglyMeasurable_solutionZeroTrace_of_prod hW (fun i j ↦ hm j i)
      ha (measurable_const (a := (0 : Vec d)))
      (((memLp_readoutFlux (latticePt n i.1.2) L' ζ).restrict W).toLp _)
    convert hsol using 1
    exact funext fun ω ↦ (eq_solution_iff W hW (a ω) (ha ω) 0 _ (φ ω)).2 (hφ ω)
  · let a := fun ω x ↦ matTranspose (patchCoeffFine M.nu (sigmaBar M) W' L' L m ω x)
    have ha ω : IsUniformlyElliptic U (a ω) :=
      isUniformlyElliptic_matTranspose (isUniformlyElliptic_patchCoeffFine M.nu_pos hlo hhi hU.2.1)
    have hsol := stronglyMeasurable_solutionZeroTrace_of_prod hU (fun i j ↦ hmp j i)
      ha (measurable_const (a := (0 : Vec d)))
      (((memLp_readoutFlux (latticePt n i.1.2) L' ζ).restrict U).toLp _)
    convert hsol using 1
    exact funext fun ω ↦ (eq_solution_iff U hU (a ω) (ha ω) 0 _ (φp ω)).2 (hφp ω)

end AnomalousScaling.LocalStability
