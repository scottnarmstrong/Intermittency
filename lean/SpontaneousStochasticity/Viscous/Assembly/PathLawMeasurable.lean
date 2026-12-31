module

public import SpontaneousStochasticity.Viscous.Assembly.Law
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import SpontaneousStochasticity.Viscous.Assembly.CubeIterate
import SpontaneousStochasticity.Viscous.Assembly.PathTestBorel
import SpontaneousStochasticity.Viscous.Tests.Uniqueness

/-! # Joint weak Borel measurability of the canonical viscous path laws -/

public section

namespace SpontaneousStochasticity.Viscous

open Filter Homogenization MarkovProcess.Semigroup MeasureTheory Set
open scoped BoundedContinuousFunction Topology ZeroAtInfty

variable {d : ℕ} {gamma : ℝ} (hd : 2 ≤ d)
  (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)

/-- The path laws are Borel jointly in the regular sample, the positive
viscosity and the starting point. -/
theorem measurable_viscousPathLaw_joint :
    @Measurable _ _ inferInstance (borel (PathLaw d))
      (fun p : (OmegaReg d gamma × {v : ℝ // 0 < v}) × Vec d =>
        livePathLawFor hd hgamma p.1.1 p.1.2 p.2) := by
  let : NeZero d := ⟨by omega⟩
  apply measurable_pathLaw_of_pathTests
  intro k n f
  let lam (i : Fin k) : PositiveShift :=
    ⟨((n i : ℕ) : ℝ), Nat.cast_pos.mpr (n i).pos⟩
  let g (i : Fin k) : Vec d →ᵇ ℝ := (f i).toBCF
  let R (m : ℕ) : ℝ := 2 * (3 : ℝ) ^ m
  have hR (m : ℕ) : 0 < R m := by dsimp [R]; positivity
  let data (m : ℕ) :=
    List.ofFn fun i => (lam i, restrictBCF (openCube (0 : Vec d) (R m)) (g i))
  refine measurable_of_tendsto_metrizable
    (f := fun m p => viscousCubeIterate hd hgamma p.1.1 p.1.2 0 (hR m) (data m) p.2)
    (fun m => measurable_viscousCubeIterate_joint hd hgamma 0 (hR m) (data m))
    (tendsto_pi_nhds.2 fun p => ?_)
  have h := tendsto_viscousCubeIterate_integral hd
    (livePathLawFor_isViscousPathFamily hd hgamma p.1.1 p.1.2) p.2 lam g
  simpa only [viscousPathTest_univ] using h

/-- At fixed viscosity, the laws are Borel jointly in the sample and start. -/
theorem measurable_uncurry_viscousPathLaw (nu : {v : ℝ // 0 < v}) :
    @Measurable _ _ inferInstance (borel (PathLaw d))
      (Function.uncurry (fun j : OmegaReg d gamma => livePathLawFor hd hgamma j nu)) :=
  (measurable_viscousPathLaw_joint hd hgamma).comp
    ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)

end SpontaneousStochasticity.Viscous
