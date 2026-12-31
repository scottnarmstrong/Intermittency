module

public import AnomalousScaling.TwoLevel.Defs.LinearSlope
import AnomalousScaling.Frozen.eq_freshMatrix_iff
import AnomalousScaling.Frozen.eq_solution_iff
import Homogenization.PDE.DirichletRHS
import AnomalousScaling.TwoLevel.Defs.Box

/-!
# The fresh slope as an average of the parent correction

The fresh matrix applied to `ξ` is the inner-cube average of `∇ψ`
(AZ 09:405, used at 09:500). The affine function with slope `ξ` is
harmonic for the constant scalar coefficient.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} {n L' L m : ℤ}

private theorem solutionZeroTrace_scalar_eq_zero_slope [NeZero d] {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (hne : U.Nonempty) (σ : ℝ) (hσ : 0 < σ)
    (ξ : Vec d) (f : VectorL2 U) :
    let a : CoeffField d := fun _ ↦ σ • (1 : Mat d)
    let ha := const_isUniformlyElliptic hσ U
    solutionZeroTrace U ⟨hU.isOpen, hU.2.1.isBounded, hne⟩ a ha ξ f =
      solutionZeroTrace U ⟨hU.isOpen, hU.2.1.isBounded, hne⟩ a ha 0 f := by
  intro a ha
  let hUd : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty := ⟨hU.isOpen, hU.2.1.isBounded, hne⟩
  let w := solutionZeroTrace U hUd a ha 0 f
  symm
  apply (eq_solution_iff U hUd a ha ξ f w).2
  have hw := (eq_solution_iff U hUd a ha 0 f w).1 rfl
  intro v
  let G := fun u : ZeroTraceSobolev U ↦ hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient u)
  have : IsFiniteMeasure (volumeMeasureOn U) := hU.isFiniteMeasure_restrict_volume
  obtain ⟨v₀, -, hv⟩ := ZeroTraceSobolev.exists_h10Function hU v
  have hvG : G v =ᵐ[volume.restrict U] v₀.toH1Function.grad := by
    filter_upwards [v₀.toH1Function.coeFn_gradToHilbertVectorL2,
      coeFn_hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v)] with x h₁ h₂
    rw [h₂, ← hv, h₁]
    rfl
  have hzero : (∫ x in U, vecDot (σ • ξ) (G v x)) = 0 := by
    refine (integral_congr_ae (hvG.mono fun _ hx ↦ congrArg (vecDot (σ • ξ)) hx)).trans ?_
    exact integral_vecDot_const_zeroTraceGrad_eq_zero v₀ (σ • ξ)
  have hi (g : Vec d → Vec d) (hg : MemVectorL2 U g) :
      IntegrableOn (fun x ↦ vecDot (σ • g x) (G v x)) U :=
    integrableOn_vecDot_of_memVectorL2 (hg.const_smul σ) (Lp.memLp (G v))
  have hone (y : Vec d) : matVecMul (1 : Mat d) y = y := Matrix.one_mulVec y
  have hpoint (x : Vec d) : vecDot (matVecMul (a x) (ξ + G w x)) (G v x) =
      vecDot (σ • ξ) (G v x) + vecDot (σ • G w x) (G v x) := by
    change vecDot (matVecMul (σ • (1 : Mat d)) (ξ + G w x)) (G v x) = _
    rw [smul_matVecMul, hone, smul_add, vecDot_add_left]
  change (∫ x in U, vecDot (matVecMul (a x) (ξ + G w x)) (G v x)) =
    -∫ x in U, vecDot (f x) (G v x)
  rw [show (fun x ↦ vecDot (matVecMul (a x) (ξ + G w x)) (G v x)) =
      (fun x ↦ vecDot (σ • ξ) (G v x) + vecDot (σ • G w x) (G v x)) from funext hpoint,
    integral_add (hi (fun _ ↦ ξ) (memLp_const ξ)) (hi _ (Lp.memLp (G w))), hzero, zero_add]
  simpa only [a, G, zero_add, smul_matVecMul, hone] using hw v

/-- The characterization of the fresh matrix by the inner-cube average of the gradient of `ψ`. -/
theorem matVecMul_blockFresh_eq_twoPsi_average (M : ABKModel d)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m)
    (ω : ℤ → ShellField d) (ξ : Vec d) :
    matVecMul (blockFresh M hs i ω) ξ =
      volumeAverageVec (cube (latticePt n i.1.1) (L - 2))
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (twoPsi M n L m ω ξ))) := by
  have := neZero_of_model M
  let z := latticePt n (0 : Fin d → ℤ)
  let U := cube z m
  have hU : IsOpenBoundedConvexDomain U := (isBox_cube z m).isDomain
  have hscale : m - (↑(m - L).toNat : ℤ) = L := by omega
  unfold blockFresh
  rw [show matVecMul (freshMatrix M z m (m - L).toNat _ _ ω) ξ =
      freshAverage M z m (m - L).toNat _ ω ξ from
    (eq_freshMatrix_iff M z m _ _ _ ω _).1 rfl ξ]
  unfold freshAverage
  simp only [solutionGrad, add_sub_cancel_left]
  congr 1
  have hF : (memLp_freshForcing z m (m - L).toNat ω ξ).toLp _ =
      bandData ω L m z m (memLp_two_const_cube z m ξ) := by
    unfold bandData
    apply MemLp.toLp_congr
    exact ae_of_all _ fun x ↦ by simp only [shellBand, hscale]
  rw [hF]
  let u (k : ℤ) := solutionZeroTrace U (cube_isDomain z m)
    (fun _ ↦ sigmaBar M k • (1 : Mat d))
    (const_isUniformlyElliptic (Annealed.sigmaBar M k).2 U) ξ
    (bandData ω L m z m (memLp_two_const_cube z m ξ))
  change (hilbertVectorL2ToVectorL2
    (ZeroTraceSobolev.gradient (u (m - (↑(m - L).toNat : ℤ)))) : Vec d → Vec d) = _
  rw [hscale]
  have hu : u L = twoPsi M n L m ω ξ := solutionZeroTrace_scalar_eq_zero_slope hU
    (cube_isDomain z m).2.2 (sigmaBar M L) (Annealed.sigmaBar M L).2 ξ _
  rw [hu]

end AnomalousScaling.TwoLevel
