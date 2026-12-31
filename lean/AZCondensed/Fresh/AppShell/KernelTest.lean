module

public import AZCondensed.Fresh.AppShell.TestMoments
public import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepSchauderBridge
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! The deterministic test bound for translated kernels applied to a shell entry. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed

/-- The unit-shell test estimate for a scalar kernel centred at any point,
with the norm of the kernel taken in the full spatial Euclidean space. -/
theorem one_shell_tensor_kernel_test_moment (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (z : Vec d) (m : ℕ) (g : EuclideanSpace ℝ (Fin d) → ℝ), MemLp g 2 volume →
      ∀ (x : Vec d) (i k : Fin d) (q : ℝ), 1 ≤ q →
      let X := fun ω : ℤ → ShellField d ↦ ∫ y in cube z (m : ℤ),
        g (toEuc (x - y)) * oneShellTensor z (m : ℤ) (ω 0) y i k
      MemLp X (ENNReal.ofReal q) M.P.toMeasure ∧
        eLpNorm X (ENNReal.ofReal q) M.P.toMeasure ≤
          ENNReal.ofReal (C * Real.sqrt q) * eLpNorm g 2 volume := by
  obtain ⟨C, hC, htest⟩ := one_shell_tensor_test_moment d hd
  refine ⟨C, hC, ?_⟩
  intro M γ cstar hM z m g hg x i k q hq X
  let Q := cube z (m : ℤ)
  have hp : MeasurePreserving (fun y : Vec d ↦ toEuc (x - y)) volume volume :=
    (PiLp.volume_preserving_toLp (Fin d)).comp (volume.measurePreserving_sub_left x)
  let G (y : Vec d) := g (toEuc (x - y))
  have hg' : MemLp G 2 volume := hg.comp_measurePreserving hp
  let H₀ (y : Vec d) := G y • (basisVec i : Vec d)
  have hgQ := hg'.restrict Q
  let L : ℝ →L[ℝ] Vec d := (ContinuousLinearMap.id ℝ ℝ).smulRight (basisVec i)
  have hh : MemLp H₀ 2 (volume.restrict Q) := L.comp_memLp' hgQ
  let H := hh.toLp H₀
  let e : Vec d := Pi.single k 1
  have he : Book.Ch02.vecNorm e = 1 := by
    rw [Book.Ch02.vecNorm, show e = Pi.single k 1 from rfl, PiLp.toLp_single, PiLp.norm_single]
    norm_num
  have h := htest M γ cstar hM z m H e he q hq
  have hX : X = fun ω : ℤ → ShellField d ↦ ∫ y in Q,
      vecDot (H y) (matVecMul (oneShellTensor z (m : ℤ) (ω 0) y) e) := by
    funext ω
    apply integral_congr_ae
    filter_upwards [hh.coeFn_toLp] with y hy
    rw [show H y = H₀ y from hy, show H₀ y = G y • basisVec i from rfl, vecDot_smul_left]
    change G y * _ = G y * vecDot (basisVec i) ((oneShellTensor z (m : ℤ) (ω 0) y).mulVec e)
    rw [show e = Pi.single k 1 from rfl, Matrix.mulVec_single_one]
    simp [vecDot, basisVec_apply]
  have hH : eLpNorm (hilbertifyVecField H) 2 (volume.restrict Q) ≤ eLpNorm g 2 volume := by
    have hnorm : (fun y ↦ ‖hilbertifyVecField H y‖) =ᵐ[volume.restrict Q] fun y ↦ ‖G y‖ := by
      filter_upwards [hh.coeFn_toLp] with y hy
      change ‖HilbertVec.ofVec (H y)‖ = ‖G y‖
      rw [show H y = G y • basisVec i from hy, ← HilbertVec.ofVecL_apply, map_smul, norm_smul]
      have hB : ‖HilbertVec.ofVecL d (basisVec i)‖ = 1 := by
        change ‖WithLp.toLp 2 (basisVec i)‖ = 1
        rw [show basisVec i = (Pi.single i (1 : ℝ) : Vec d) by
          ext l
          simp [basisVec_apply, Pi.single_apply, eq_comm],
          PiLp.toLp_single, PiLp.norm_single]
        norm_num
      rw [hB, mul_one]
    have hm := (memHilbertVectorL2_hilbertifyVecField (Lp.memLp H)).aestronglyMeasurable
    rw [← eLpNorm_norm _ hm, eLpNorm_congr_ae hnorm, eLpNorm_norm _ hgQ.aestronglyMeasurable]
    exact (eLpNorm_mono_measure G Measure.restrict_le_self).trans
      (eLpNorm_comp_measurePreserving hg.aestronglyMeasurable hp).le
  rw [hX]
  exact ⟨h.1, h.2.trans (mul_le_mul_right hH _)⟩

end AZCondensed
