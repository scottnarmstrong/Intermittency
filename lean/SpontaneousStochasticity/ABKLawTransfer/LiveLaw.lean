module

public import Algsuperdiff.Section5.Field.StreamProcess
public import SpontaneousStochasticity.Viscous.Markov.Law
public import SpontaneousStochasticity.Frozen.Defs.IsStrongMarkovPathFamily
public import SpontaneousStochasticity.Frozen.Defs.OmegaReg
import SpontaneousStochasticity.Viscous.Markov.Restart

/-!
# The Euclidean path law of the ABK stream

The native law lives on the one-point compactification. At every Euclidean
start it is supported on the paths in the range of the live embedding.
-/

public section

namespace SpontaneousStochasticity.ABKLawTransfer

open Algsuperdiff.Section3 Algsuperdiff.Section5.Field
open DivergenceFormProcess.Form Homogenization MarkovProcess MeasureTheory
open SpontaneousStochasticity.Viscous

variable {d : ℕ} [NeZero d] (M : ABKModel d) (omega : FullSample d M.gamma)

/-- The Euclidean path law induced by the ABK stream process. -/
noncomputable def abkLivePathLaw : Vec d → PathLaw d :=
  livePathLaw (streamExhaustionTailInput M omega).toOnePointRegular

/-- Embedding the Euclidean law recovers the ABK process at each live start. -/
theorem abkLivePathLaw_map_livePath (x : Vec d) :
    letI := (streamExhaustionTailInput M omega).toOnePointRegular.metricSpace
    letI := (streamExhaustionTailInput M omega).toOnePointRegular.completeSpace
    (abkLivePathLaw M omega x).toMeasure.map livePath =
      streamProcess M omega (x : OnePoint (Vec d)) :=
  livePathLaw_map_livePath _ (isConservative_streamKernelSemigroup M omega) x

theorem abkLivePathLaw_toMeasure (x : Vec d) :
    letI := (streamExhaustionTailInput M omega).toOnePointRegular.metricSpace
    letI := (streamExhaustionTailInput M omega).toOnePointRegular.completeSpace
    (abkLivePathLaw M omega x).toMeasure =
      (streamProcess M omega (x : OnePoint (Vec d))).map descendLivePath :=
  livePathLaw_toMeasure _ x

theorem abkLivePathLaw_isStrongMarkov :
    IsStrongMarkovPathFamily (abkLivePathLaw M omega)
      (streamWholeSpaceResolvent M omega).kernelSemigroup :=
  livePathLaw_isStrongMarkov _ (isConservative_streamKernelSemigroup M omega)

end SpontaneousStochasticity.ABKLawTransfer
