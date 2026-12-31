module

public import SpontaneousStochasticity.Interfaces.Fixed
public import Algsuperdiff.Section4.Support.NormalizedL2
import SpontaneousStochasticity.Fixed.StationaryRealization
import SpontaneousStochasticity.Tiling.CubeCoordinates
import SpontaneousStochasticity.Resolvent.Killed.Resolvent

/-! # The common weak stationary potentials on the Dirichlet cells -/

public section

namespace SpontaneousStochasticity.Dirmean

open Homogenization MeasureTheory Grad Interfaces.Fixed
open Algsuperdiff.Section4.Support

/-- A stationary correction can be realized by a harmonic potential whose
affine part is removed by subtracting the specified slope. -/
theorem exists_dirichlet_stationary_potential {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ}
    (hκ : Blocks.IsStationarySkewField P κ ρ) (ν : Set.Ioi (0 : ℝ)) (e : Vec d)
    (F : ShellGradientL2 P)
    (hF : IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) + κ ω 0) e F) (n : ℤ) :
    let Q := openCube (0 : Vec d) ((3 : ℝ) ^ n)
    ∃ u : ShellSequence d → H1Function Q, ∀ᵐ ω ∂P.toMeasure,
      IsDivFormWeakSolutionOn (fun x => ν.1 • (1 : Mat d) + κ ω x) Q (u ω) 0 ∧
      (u ω).grad = (fun x => e + (shellRealization F ω x).toVec) ∧
      isFixedCutoffCorrector F ω (fun x => (u ω).toFun x - vecDot e x) := by
  classical
  intro Q
  have he (ω : ShellSequence d) (z : Vec d) (j : ℤ) :
      ∃ L, IsEllipticFieldOn ν L (openCube z ((3 : ℝ) ^ j))
        (fun x => ν.1 • (1 : Mat d) + κ ω x) :=
    Resolvent.killed_exists_viscous_ellipticity (Resolvent.killed_openCube_domain _ _)
      ν.2 (hκ.2.2.1 ω) (hκ.2.1 ω).continuousOn
  have hex : ∀ᵐ ω ∂P.toMeasure, ∃ u : H1Function Q,
      IsDivFormWeakSolutionOn (fun x => ν.1 • (1 : Mat d) + κ ω x) Q u 0 ∧
      u.grad = (fun x => e + (shellRealization F ω x).toVec) ∧
      isFixedCutoffCorrector F ω (fun x => u.toFun x - vecDot e x) := by
    filter_upwards [Fixed.ae_fixed_stationary_harmonic_sublinear hP hκ ν e F hF]
      with ω ⟨u, hU, _, _⟩
    obtain ⟨L, hL⟩ := he ω 0 n
    obtain ⟨v, hve, hvg, hv⟩ := hU 0 n hL
    refine ⟨v, hv, hvg, ?_⟩
    rw [hve]
    intro M W g
    let j : ℤ := M.1
    have hW : W = openCube (0 : Vec d) ((3 : ℝ) ^ j) := by
      change openCube (0 : Vec d) ((3 : ℝ) ^ M.1) = _
      rw [zpow_natCast]
    obtain ⟨L', hL'⟩ := he ω 0 j
    obtain ⟨u', hu', hg', _⟩ := hU 0 j hL'
    rw [hW]
    let hD := Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ j)
    let : IsFiniteMeasure (volumeMeasureOn (openCube (0 : Vec d) ((3 : ℝ) ^ j))) :=
      hD.isFiniteMeasure_restrict_volume
    let a := H1Function.affineOnIsSobolevRegularDomain hD.isSobolevRegularDomain e
    let t := u' - a
    have ht : t.toFun = fun x => u x - vecDot e x := by
      funext x
      simp only [t, H1Function.sub_toFun, hu', a,
        H1Function.affineOnIsSobolevRegularDomain_apply, vecDot]
    have htg : t.grad = g := by
      funext x
      dsimp only [t]
      rw [H1Function.sub_grad]
      change (u'.grad x - a.grad x) = _
      rw [hg', H1Function.affineOnIsSobolevRegularDomain_grad]
      exact add_sub_cancel_left e _
    exact ⟨ht ▸ t.memL2, htg ▸ t.gradMemL2, htg ▸ ht ▸ t.hasWeakGradient⟩
  let u (ω : ShellSequence d) : H1Function Q :=
    if h : ∃ v : H1Function Q,
        IsDivFormWeakSolutionOn (fun x => ν.1 • (1 : Mat d) + κ ω x) Q v 0 ∧
        v.grad = (fun x => e + (shellRealization F ω x).toVec) ∧
        isFixedCutoffCorrector F ω (fun x => v.toFun x - vecDot e x)
    then h.choose else 0
  refine ⟨u, ?_⟩
  filter_upwards [hex] with ω hω
  dsimp only [u]
  rw [dite_eq_left hω]
  exact hω.choose_spec

end SpontaneousStochasticity.Dirmean
