module

public import SpontaneousStochasticity.Pairing.Basic
public import Homogenization.Sobolev.H1.Algebra.H1Function
import SpontaneousStochasticity.Blocksetup.PotentialHolderMeasurability
import Homogenization.Sobolev.Foundations.CoerciveH1
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ZeroTraceSobolev
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # The even and odd half-combinations of local potentials -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory
open scoped ENNReal

private theorem reinsertion_holder_half_signed {d : ℕ} (U : Set (Vec d)) (α : ℝ)
    (u v : Vec d → ℝ) (s : Bool) :
    let t := if s then -(1 : ℝ) else 1
    let w := (1 / 2 : ℝ) • (u + t • v)
    Pairing.pairingHolderSeminormOn U α w ≤
      Pairing.pairingHolderSeminormOn U α u + Pairing.pairingHolderSeminormOn U α v := by
  intro t w
  unfold Pairing.pairingHolderSeminormOn
  refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy => iSup_le fun hxy => ?_
  let r := euclideanDist x y ^ α
  have hr : 0 ≤ r := Real.rpow_nonneg (euclideanDist_nonneg _ _) _
  have habs : ‖t‖ = 1 := by cases s <;> simp [t]
  have hw : w x - w y = (1 / 2 : ℝ) • ((u x - u y) + t • (v x - v y)) := by
    change (1 / 2 : ℝ) * (u x + t * v x) - (1 / 2 : ℝ) * (u y + t * v y) =
      (1 / 2 : ℝ) * ((u x - u y) + t * (v x - v y))
    ring
  have hn : ‖w x - w y‖ ≤ ‖u x - u y‖ + ‖v x - v y‖ := by
    rw [hw, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans ?_
    have h := norm_add_le (u x - u y) (t • (v x - v y))
    rwa [norm_smul, habs, one_mul] at h
  have hp (f : Vec d → ℝ) :
      ENNReal.ofReal (‖f x - f y‖ / r) ≤ Pairing.pairingHolderSeminormOn U α f := by
    unfold Pairing.pairingHolderSeminormOn
    exact le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le y (le_iSup_of_le hy (le_iSup_of_le hxy le_rfl))))
  refine (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hn hr)).trans ?_
  rw [add_div, ENNReal.ofReal_add (div_nonneg (norm_nonneg _) hr) (div_nonneg (norm_nonneg _) hr)]
  exact add_le_add (hp u) (hp v)

/-- The half-sum and half-difference inherit the order-six Hölder control
of the signed corrections on the same cube. -/
theorem reinsertion_half_potential_moment {d : ℕ} {U : Set (Vec d)} (hU : IsOpen U)
    [IsFiniteMeasure (volumeMeasureOn U)] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (α : ℝ) (hα : 0 ≤ α) (c : ℝ≥0∞) (u v : Ω → H1Function U)
    (hum : @AEMeasurable _ _ (borel _) _ (fun ω => (u ω).toScalarL2) μ)
    (hvm : @AEMeasurable _ _ (borel _) _ (fun ω => (v ω).toScalarL2) μ)
    (hu : ∀ᵐ ω ∂μ, ContinuousOn (u ω).toFun U)
    (hv : ∀ᵐ ω ∂μ, ContinuousOn (v ω).toFun U) :
    let H (w : Ω → H1Function U) (ω : Ω) := c * Pairing.pairingHolderSeminormOn U α (w ω).toFun
    MemLp (H u) 6 μ → MemLp (H v) 6 μ →
    ∀ odd : Bool,
      let t := if odd then -(1 : ℝ) else 1
      let w (ω : Ω) := (1 / 2 : ℝ) • (u ω + t • v ω)
      (@AEMeasurable _ _ (borel _) _ (fun ω => (w ω).toScalarL2) μ) ∧
        (∀ᵐ ω ∂μ, ContinuousOn (w ω).toFun U) ∧
        MemLp (H w) 6 μ ∧ eLpNorm (H w) 6 μ ≤ eLpNorm (H u) 6 μ + eLpNorm (H v) 6 μ := by
  intro H hUₚ hVₚ odd t w
  let : MeasurableSpace (ScalarL2 U) := borel (ScalarL2 U)
  let : BorelSpace (ScalarL2 U) := ⟨rfl⟩
  have hw (ω : Ω) : (w ω).toScalarL2 =
      (1 / 2 : ℝ) • ((u ω).toScalarL2 + t • (v ω).toScalarL2) := by
    simp only [w, H1Function.toScalarL2_smul, H1Function.toScalarL2_add]
  have hm : AEMeasurable (fun ω => (w ω).toScalarL2) μ := by
    rw [show (fun ω => (w ω).toScalarL2) =
      (1 / 2 : ℝ) • ((fun ω => (u ω).toScalarL2) + t • fun ω => (v ω).toScalarL2) from
        funext hw]
    exact (hum.add (hvm.const_smul t)).const_smul (1 / 2 : ℝ)
  have hC : ∀ᵐ ω ∂μ, ContinuousOn (w ω).toFun U := by
    filter_upwards [hu, hv] with ω huω hvω
    simp only [w, H1Function.smul_toFun, H1Function.add_toFun]
    change ContinuousOn ((1 / 2 : ℝ) • ((u ω).toFun + t • (v ω).toFun)) U
    exact (huω.add (hvω.const_smul t)).const_smul (1 / 2 : ℝ)
  have hH : AEMeasurable (H w) μ := aemeasurable_const.mul
    (SpontaneousStochasticity.Blocksetup.blocksetup_holder_aemeasurable Set.Subset.rfl hU hα hm hC)
  have he : ∀ᵐ ω ∂μ, ‖H w ω‖ₑ ≤ ‖(H u + H v) ω‖ₑ := by
    refine Filter.Eventually.of_forall fun ω => ?_
    simp only [H, enorm_eq_self, Pi.add_apply, ← mul_add]
    apply mul_le_mul_right _ _
    simp only [w, H1Function.smul_toFun, H1Function.add_toFun]
    change Pairing.pairingHolderSeminormOn U α ((1 / 2 : ℝ) • ((u ω).toFun + t • (v ω).toFun)) ≤ _
    exact reinsertion_holder_half_signed U α (u ω).toFun (v ω).toFun odd
  have hn := eLpNorm_mono_enorm_ae (p := 6) hH.aestronglyMeasurable he
  exact ⟨hm, hC, memLp_iff.mpr (hn.trans_lt (hUₚ.add hVₚ).eLpNorm_lt_top),
    hn.trans (eLpNorm_add_le (by norm_num))⟩

end SpontaneousStochasticity.Reinsert
