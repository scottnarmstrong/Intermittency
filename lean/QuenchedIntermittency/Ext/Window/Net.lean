module

public import QuenchedIntermittency.Frozen.Defs.lowCellMoment
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import Mathlib.Analysis.Normed.Lp.PiLp

/-! # The cell-average root as a seminorm of the slope -/

public section

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace QuenchedIntermittency

/-- The (p)-th root of the average of the directional cell moments is a
seminorm in the slope for every (p\ge 1). This supplies the slope triangle
inequality for the far-cell net in Proposition 6.3. -/
theorem qwindow_lowCellMoment_seminorm {d : ℕ} [NeZero d] {ν : ℝ} (hν : 0 < ν)
    (s : ℤ) (x : Vec d) (n : ℤ) {p : ℝ} (hp : 1 ≤ p) (O : Set (Vec d))
    (hfin : {z : Fin d → ℤ | latticePt n z ∈ O}.Finite)
    (hne : {z : Fin d → ℤ | latticePt n z ∈ O}.Nonempty) (ω : ℤ → ShellField d) :
    ∃ S : Seminorm ℝ (Vec d), ∀ ζ, S ζ = lowCellMoment hν s x n p O ω ζ ^ (1 / p) := by
  let I := {z : Fin d → ℤ | latticePt n z ∈ O}
  let : Fintype I := hfin.fintype
  let : Nonempty I := hne.to_subtype
  have hcard : (0 : ℝ) < Nat.card I := by exact_mod_cast Nat.card_pos
  let q := ENNReal.ofReal p
  let : Fact (1 ≤ q) := ⟨ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp⟩
  let E := EuclideanSpace ℝ (Fin d)
  let B (z : I) := cubeMatrix hν s x (cube (latticePt n z) n) ω
  let L : Vec d →ₗ[ℝ] (I → E) :=
    { toFun := fun ζ z ↦ WithLp.toLp 2 ((B z).mulVec ζ)
      map_add' := fun u v ↦ by
        funext z
        change WithLp.toLp 2 ((B z).mulVec (u + v)) =
          WithLp.toLp 2 ((B z).mulVec u) + WithLp.toLp 2 ((B z).mulVec v)
        rw [Matrix.mulVec_add, WithLp.toLp_add]
      map_smul' := fun a ζ ↦ by
        funext z
        change WithLp.toLp 2 ((B z).mulVec (a • ζ)) = a • WithLp.toLp 2 ((B z).mulVec ζ)
        rw [Matrix.mulVec_smul, WithLp.toLp_smul] }
  have hq : q.toReal = p := ENNReal.toReal_ofReal (zero_le_one.trans hp)
  let a : ℝ≥0 := ⟨((Nat.card I : ℝ)⁻¹) ^ (1 / p), by positivity⟩
  let T := (WithLp.linearEquiv q ℝ (I → E)).symm.toLinearMap.comp L
  refine ⟨a • (normSeminorm ℝ (PiLp q fun _ : I ↦ E)).comp T, fun ζ ↦ ?_⟩
  change (a : ℝ) * ‖T ζ‖ = _
  have hq₀ : 0 < q.toReal := by rw [hq]; linarith
  rw [PiLp.norm_eq_sum hq₀, hq]
  unfold lowCellMoment cellAvg
  rw [finsum_eq_sum_of_fintype, Real.div_rpow
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _) (Nat.cast_nonneg _)]
  change ((Nat.card I : ℝ)⁻¹) ^ (1 / p) * _ = _
  rw [Real.inv_rpow hcard.le, ← div_eq_inv_mul]
  rfl

end QuenchedIntermittency
