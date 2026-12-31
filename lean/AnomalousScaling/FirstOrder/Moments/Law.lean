module

public import AnomalousScaling.FirstOrder.Defs.Quantities
public import AnomalousScaling.Model.Core.Model
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Probability.IdentDistrib
import AnomalousScaling.FirstOrder.Moments.Error
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Root.Defs.Stability

/-!
# Only the law of the restriction matters

`sections/13-first-order.tex:241`: if the restriction of a random field `η` to `Q = x + □_l`
has the law of the restriction of `a_L`, then `ε(Q; η)` and `ε(Q; a_L)` have the same norms.
The restrictions are continuous maps on the closed cube.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

/-- **`13:241`**: only the law of the restriction to `Q` matters. -/
theorem foLaw_eLpNorm_eq [NeZero d] (M : ABKModel d) (L : ℤ) (x : Vec d) (l : ℤ) {t σ : ℝ}
    (ht : 0 < t) (hσ : 0 < σ) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {η : Ω' → CoeffField d} {ηQ : Ω' → C(closure (cube x l), Mat d)}
    {aQ : (ℤ → ShellField d) → C(closure (cube x l), Mat d)}
    (haQ : ∀ ω y, aQ ω y = (coeffField M.nu L ω).toFun y)
    (hlaw : IdentDistrib ηQ aQ P' M.P.toMeasure)
    (hη : ∀ᵐ ω' ∂P', ∀ y : closure (cube x l), η ω' y = ηQ ω' y) (q : ℝ≥0∞) :
    eLpNorm (fun ω' ↦ foError t σ x l (η ω')) q P' =
      eLpNorm (fun ω ↦ foError t σ x l (coeffField M.nu L ω).toFun) q M.P.toMeasure := by
  -- the retraction of `ℝ^d` onto the closed cube
  set h : ℝ := (3 : ℝ) ^ l / 2 with hh
  have hh0 : 0 < h := div_pos (zpow_pos three_pos _) two_pos
  set c : Vec d → Vec d := fun y i ↦ max (x i - h) (min (x i + h) (y i)) with hc
  have hcube : cube x l = Metric.ball x h := Set.ext fun y ↦ by
    rw [Metric.mem_ball, dist_eq_norm, mem_cube_iff_norm_sub_lt]
  have hmem : ∀ y, c y ∈ closure (cube x l) := fun y ↦ by
    rw [hcube, closure_ball x hh0.ne', Metric.mem_closedBall, dist_pi_le_iff hh0.le]
    intro i
    rw [Real.dist_eq, abs_le]
    have h1 : x i - h ≤ c y i := le_max_left _ _
    have h2 : c y i ≤ x i + h := max_le (by linarith only [hh0]) (min_le_left _ _)
    exact ⟨by linarith only [h1], by linarith only [h2]⟩
  set ρ : Vec d → closure (cube x l) := fun y ↦ ⟨c y, hmem y⟩ with hρ
  have hρc : Continuous ρ := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    exact continuous_const.max (continuous_const.min (continuous_apply i))
  have hρid : ∀ y ∈ cube x l, (ρ y : Vec d) = y := fun y hy ↦ by
    funext i
    rw [hcube, Metric.mem_ball, dist_pi_lt_iff hh0] at hy
    have h1 := hy i
    rw [Real.dist_eq, abs_lt] at h1
    change max (x i - h) (min (x i + h) (y i)) = y i
    rw [min_eq_right (by linarith only [h1.2]), max_eq_right (by linarith only [h1.1])]
  -- the fields with symmetric part `ν I`
  set S : Set C(closure (cube x l), Mat d) :=
    {f | ∀ y i j, f y i j + f y j i = 2 * M.nu * (1 : Mat d) i j} with hS
  have heval : ∀ (y : closure (cube x l)) (i j : Fin d),
      Continuous fun f : C(closure (cube x l), Mat d) ↦ f y i j := fun y i j ↦
    (continuous_eval_const y).matrix_elem i j
  have hSm : MeasurableSet S := by
    refine IsClosed.measurableSet ?_
    simp only [hS, Set.ofPred_forall]
    exact isClosed_iInter fun y ↦ isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_eq ((heval y i j).add (heval y j i)) continuous_const
  have haS : ∀ ω, aQ ω ∈ S := fun ω y i j ↦ by
    rw [haQ]
    exact coeffField_add_swap M.nu L ω y i j
  have hηS : ∀ᵐ ω' ∂P', ηQ ω' ∈ S :=
    hlaw.symm.ae_mem_snd hSm (Filter.Eventually.of_forall haS)
  have hAc : ∀ (f : C(closure (cube x l), Mat d)) (i j : Fin d),
      Continuous fun y ↦ f (ρ y) i j := fun f i j ↦ (f.continuous.comp hρc).matrix_elem i j
  have hell : ∀ f ∈ S, IsUniformlyElliptic (cube x l) fun y ↦ f (ρ y) := fun f hf ↦ by
    have h := Root.isUniformlyElliptic_rotCube_of_continuousOn (x := x) (l := l)
      (a := fun y ↦ f (ρ y)) (one_mem (Matrix.orthogonalGroup (Fin d) ℝ)) M.nu_pos
      (f.continuous.comp hρc).continuousOn fun y _ ↦ by
        ext i j
        simp only [symmPart, Matrix.smul_apply, smul_eq_mul]
        linarith only [hf (ρ y) i j]
    rwa [compare_rotCube_one] at h
  -- the error as a measurable function of the restriction
  set Φ₀ : S → ℝ := fun f ↦ foError t σ x l fun y ↦ f.1 (ρ y) with hΦ₀
  have hΦ₀m : Measurable Φ₀ :=
    measurable_foError (A := fun f : S ↦ fun y ↦ f.1 (ρ y)) M.nu_pos (fun f ↦ hAc f.1)
      (fun f y ↦ f.2 (ρ y))
      (fun y i j ↦ (heval (ρ y) i j).measurable.comp measurable_subtype_coe)
      (fun f ↦ hell f.1 f.2) ht hσ
  set Φ := Function.extend (Subtype.val : S → C(closure (cube x l), Mat d)) Φ₀ 0 with hΦ
  have hΦm : Measurable Φ :=
    (MeasurableEmbedding.subtype_coe hSm).measurable_extend hΦ₀m measurable_const
  have hΦS : ∀ f (hf : f ∈ S) (b : CoeffField d), (∀ y ∈ cube x l, f (ρ y) = b y) →
      Φ f = foError t σ x l b := by
    intro f hf b hb
    rw [hΦ, show f = (⟨f, hf⟩ : S).1 from rfl, Subtype.val_injective.extend_apply]
    exact foError_congr_ae (hell f hf)
      (ae_restrict_of_forall_mem (compare_cube_domain x l).1.isOpen.measurableSet hb) ht hσ
  have h1 : (fun ω' ↦ foError t σ x l (η ω')) =ᵐ[P'] Φ ∘ ηQ := by
    filter_upwards [hηS, hη] with ω' hf he
    refine (hΦS _ hf _ fun y hy ↦ ?_).symm
    rw [← he, hρid y hy]
  have h2 : (fun ω ↦ foError t σ x l (coeffField M.nu L ω).toFun) = Φ ∘ aQ := by
    funext ω
    refine (hΦS _ (haS ω) _ fun y hy ↦ ?_).symm
    rw [haQ, hρid y hy]
  rw [eLpNorm_congr_ae h1, h2]
  exact (hlaw.comp hΦm).eLpNorm_eq q

end AnomalousScaling.FirstOrder
