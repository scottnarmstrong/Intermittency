module

public import SpontaneousStochasticity.Interfaces.Energygood
public import Algsuperdiff.Section3.Provider.BadEvents.IncrementGaugeTwoIndex
import SpontaneousStochasticity.Composite.BlockGauges
import Algsuperdiff.Section3.Provider.ErrorComparison.CubeMonotonicity

/-! # The common derivative smallness test on the four origin cubes -/

public section

namespace SpontaneousStochasticity.Energygood

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Section24
open Algsuperdiff.Section3.Provider.BadEvents
open Algsuperdiff.Section3.Provider.ErrorComparison

/-- The origin cube has zero base point at every integer scale. -/
theorem energygood_origin_basePoint {d : ℕ} (j : ℤ) :
    cubeBasePoint (originCube d j) = 0 := by
  funext i
  simp [cubeBasePoint, originCube]

/-- The unit-cube derivative gauge for each signed perturbation is
controlled by the common normalized size on the enlarged origin cube. -/
theorem block_signed_perturbation_bound {d : ℕ}
    (S : {r : ℝ // 0 < r}) (g : ShellField d) (adjoint : Bool) {m k : ℤ}
    (hk : k ≤ m + 3) :
    let f := if adjoint then g.negate else g
    S.1⁻¹ * (cubeUnitCube (originCube d k) f).gradientW1Infinity ≤
      Blocks.blockDerivativeSize (m + 3) 0 (ShellField.scale S.1⁻¹ g) := by
  intro f
  let Q := originCube d k
  let Qstar := originCube d (m + 3)
  let n := (m + 3 - k).toNat
  have hn : Qstar.scale - (n : ℤ) = k := by
    change m + 3 - ((m + 3 - k).toNat : ℤ) = k
    omega
  have hdesc : Q ∈ descendantsAtScale Qstar (Qstar.scale - (n : ℤ)) := by
    rw [hn]
    exact originCube_mem_descendantsAtScale hk
  calc
    _ ≤ S.1⁻¹ * cubeOscGauge Q f :=
      mul_le_mul_of_nonneg_left (gradientW1Infinity_cubeUnitCube_le Q f) (inv_nonneg.mpr S.2.le)
    _ ≤ Blocks.blockDerivativeSize Q.scale (cubeBasePoint Q) (ShellField.scale S.1⁻¹ f) :=
      Composite.composite_block_oscGauge_le Q f S
    _ ≤ (3 : ℝ) ^ (-(n : ℤ)) *
        Blocks.blockDerivativeSize Qstar.scale (cubeBasePoint Qstar) (ShellField.scale S.1⁻¹ f) :=
      Composite.composite_blockDerivativeSize_descendant Qstar Q n hdesc _
    _ ≤ _ := by
      have hscale : (3 : ℝ) ^ (-(n : ℤ)) ≤ 1 := by
        simpa only [zpow_zero] using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3)
          (show -(n : ℤ) ≤ 0 by omega)
      refine (mul_le_of_le_one_left (Composite.composite_blockDerivativeSize_nonneg Qstar _)
        hscale).trans ?_
      change Blocks.blockDerivativeSize (m + 3) (cubeBasePoint (originCube d (m + 3)))
        (ShellField.scale S.1⁻¹ f) ≤ _
      rw [energygood_origin_basePoint]
      cases adjoint
      · exact le_rfl
      · have he : (ShellField.scale S.1⁻¹ f : Vec d → Mat d) =
            ((ShellField.scale S.1⁻¹ g).negate : Vec d → Mat d) := by
          funext x
          change ShellField.scale S.1⁻¹ g.negate x = _
          rw [ShellField.scale_apply, ShellField.negate_apply, ShellField.negate_apply,
            ShellField.scale_apply, smul_neg]
        rw [he, ← energygood_origin_basePoint (d := d) (m + 3)]
        exact le_of_eq (Composite.composite_blockDerivativeSize_negate Qstar _)

end SpontaneousStochasticity.Energygood
