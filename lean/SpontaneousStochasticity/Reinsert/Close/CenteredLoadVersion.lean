module

public import SpontaneousStochasticity.Interfaces.Blocksetup
public import Homogenization.Sobolev.Foundations.CoerciveH1
import SpontaneousStochasticity.Reinsert.Close.PotentialRealization
import SpontaneousStochasticity.Blocksetup.PotentialHolderMeasurability
import Homogenization.Sobolev.MatchedPair.Core
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Centering the local potentials and their measurable versions -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces.Blocksetup
open scoped ENNReal

/-- The load obtained by moving a skew field to the right of the weak
equation, with the potential centered on its observation cube. -/
@[expose] noncomputable def reinsertionCenteredLoad {d : ℕ} (U : Set (Vec d))
    (H : CoeffField d) (w : Vec d → ℝ) (x : Vec d) : Vec d :=
  (w x - volumeAverage U w) • blockColumnDivergence H x

/-- The two normalized seminorms of a reinsertion load, combined by addition. -/
@[expose] noncomputable def reinsertionScaledLoadSeminorm {d : ℕ} (m j : ℤ)
    (z : Vec d) (σ β : ℝ) (F : Vec d → Vec d) : ℝ≥0∞ :=
  ENNReal.ofReal σ⁻¹ *
    (ENNReal.ofReal ((3 : ℝ) ^ ((1 - β) * (m : ℝ))) *
      Pairing.pairingHolderSeminormOn (openCube z ((3 : ℝ) ^ j)) (1 - β) (HilbertVec.ofVec ∘ F) +
    ENNReal.ofReal ((3 : ℝ) ^ ((3 / 8 : ℝ) * (j : ℝ))) * blockFractionalSeminorm z j F)

/-- A jointly measurable divergence field and a continuous version of a
measurable scalar L² class yield a jointly measurable centered load on
the cube, agreeing pointwise on the same event. -/
theorem exists_reinsertion_centered_load_version {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {U : Set (Vec d)} (hU : IsOpen U) [IsFiniteMeasure (volumeMeasureOn U)]
    (H : Ω → CoeffField d) (w : Ω → H1Function U)
    (hm : @AEMeasurable _ _ (borel _) _ (fun ω => (w ω).toScalarL2) μ)
    (hc : ∀ᵐ ω ∂μ, ContinuousOn (w ω).toFun U)
    (hH : Measurable (Function.uncurry (fun ω => blockColumnDivergence (H ω))))
    (hHc : ∀ ω, ContinuousOn (blockColumnDivergence (H ω)) U) :
    ∃ G : Ω → Vec d → Vec d, Measurable (Function.uncurry G) ∧
      ∀ᵐ ω ∂μ,
        Set.EqOn (G ω) (reinsertionCenteredLoad U (H ω) (w ω).toFun) U ∧
        ContinuousOn (reinsertionCenteredLoad U (H ω) (w ω).toFun) U := by
  obtain ⟨f, hf, he⟩ := exists_reinsertion_measurable_potential_version hU w hm hc
  let G (ω : Ω) := reinsertionCenteredLoad U (H ω) (f ω)
  have hmean : Measurable (fun ω => volumeAverage U (f ω)) := by
    change Measurable (fun ω => (volume U).toReal⁻¹ * ∫ x in U, f ω x)
    exact (hf.stronglyMeasurable.integral_prod_right (ν := volume.restrict U)).measurable.const_mul _
  have hW : Measurable (Function.uncurry G) := by
    change Measurable (fun p : Ω × Vec d => (f p.1 p.2 - volumeAverage U (f p.1)) •
      blockColumnDivergence (H p.1) p.2)
    exact (hf.sub (hmean.comp measurable_fst)).smul hH
  refine ⟨G, hW, ?_⟩
  filter_upwards [he, hc] with ω hw hcw
  have hav : volumeAverage U (f ω) = volumeAverage U (w ω).toFun := by
    unfold volumeAverage
    have heq : f ω =ᵐ[volume.restrict U] (w ω).toFun :=
      (ae_restrict_mem hU.measurableSet).mono fun _ hx => hw hx
    rw [integral_congr_ae heq]
  exact ⟨fun x hx => by simp only [G, reinsertionCenteredLoad, hav, hw hx],
    (hcw.sub continuousOn_const).smul (hHc ω)⟩

private theorem reinsertion_holder_sub_le {d : ℕ} {U : Set (Vec d)} (α : ℝ)
    (f g : Vec d → ℝ) :
    Pairing.pairingHolderSeminormOn U α (f - g) ≤
      Pairing.pairingHolderSeminormOn U α f + Pairing.pairingHolderSeminormOn U α g := by
  unfold Pairing.pairingHolderSeminormOn
  refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy => iSup_le fun hxy => ?_
  let r := euclideanDist x y ^ α
  have hr : 0 ≤ r := Real.rpow_nonneg (euclideanDist_nonneg _ _) _
  change ENNReal.ofReal (‖(f x - g x) - (f y - g y)‖ / r) ≤ _
  rw [sub_sub_sub_comm]
  apply le_trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (norm_sub_le (f x - f y) (g x - g y)) hr))
  rw [add_div, ENNReal.ofReal_add (div_nonneg (norm_nonneg _) hr)
    (div_nonneg (norm_nonneg _) hr)]
  have hp (v : Vec d → ℝ) :
      ENNReal.ofReal (‖v x - v y‖ / r) ≤
        ⨆ a ∈ U, ⨆ b ∈ U, ⨆ _ : a ≠ b,
          ENNReal.ofReal (‖v a - v b‖ / euclideanDist a b ^ α) :=
    le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le y (le_iSup_of_le hy (le_iSup_of_le hxy le_rfl))))
  exact add_le_add (hp f) (hp g)

/-- The difference of compatible local potentials retains a measurable
scalar class, continuity on the cube, and the sum of their order-24 bounds. -/
theorem reinsertion_holder_difference_moment {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {U : Set (Vec d)} (hU : IsOpen U) [IsFiniteMeasure (volumeMeasureOn U)]
    (α : ℝ) (hα : 0 ≤ α) (c : ℝ≥0∞) (u v : Ω → H1Function U) :
    let N := fun w ω => c * Pairing.pairingHolderSeminormOn U α ((w : Ω → H1Function U) ω).toFun
    (@AEMeasurable _ _ (borel _) _ (fun ω => (u ω).toScalarL2) μ) →
    (@AEMeasurable _ _ (borel _) _ (fun ω => (v ω).toScalarL2) μ) →
    (∀ᵐ ω ∂μ, ContinuousOn (u ω).toFun U) → (∀ᵐ ω ∂μ, ContinuousOn (v ω).toFun U) →
    MemLp (N u) 24 μ → MemLp (N v) 24 μ →
    let w := fun ω => u ω - v ω
    (@AEMeasurable _ _ (borel _) _ (fun ω => (w ω).toScalarL2) μ) ∧
    (∀ᵐ ω ∂μ, ContinuousOn (w ω).toFun U) ∧
    MemLp (N w) 24 μ ∧ eLpNorm (N w) 24 μ ≤ eLpNorm (N u) 24 μ + eLpNorm (N v) 24 μ := by
  intro N hu hv huc hvc huN hvN w
  let : MeasurableSpace (ScalarL2 U) := borel (ScalarL2 U)
  let : BorelSpace (ScalarL2 U) := ⟨rfl⟩
  have hw : AEMeasurable (fun ω => (w ω).toScalarL2) μ := by
    rw [show (fun ω => (w ω).toScalarL2) =
      (fun ω => (u ω).toScalarL2) - (fun ω => (v ω).toScalarL2) from
        funext fun ω => Homogenization.toScalarL2_sub (u ω) (v ω)]
    exact hu.sub hv
  have hwc : ∀ᵐ ω ∂μ, ContinuousOn (w ω).toFun U := by
    filter_upwards [huc, hvc] with ω huω hvω
    change ContinuousOn (u ω - v ω).toFun U
    rw [H1Function.sub_toFun]
    exact huω.sub hvω
  have hmeas : AEMeasurable (N w) μ := aemeasurable_const.mul
    (Blocksetup.blocksetup_holder_aemeasurable Set.Subset.rfl hU hα hw hwc)
  have hle : ∀ᵐ ω ∂μ, ‖N w ω‖ₑ ≤ ‖(N u + N v) ω‖ₑ := Filter.Eventually.of_forall fun ω => by
    simp only [enorm_eq_self, N, Pi.add_apply, ← mul_add, w, H1Function.sub_toFun]
    exact mul_le_mul_right (reinsertion_holder_sub_le α (u ω).toFun (v ω).toFun) c
  have hn := eLpNorm_mono_enorm_ae (p := 24) hmeas.aestronglyMeasurable hle
  exact ⟨hw, hwc, memLp_iff.mpr (hn.trans_lt (huN.add hvN).eLpNorm_lt_top),
    hn.trans (eLpNorm_add_le (by norm_num))⟩

end SpontaneousStochasticity.Reinsert
