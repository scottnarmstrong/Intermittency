module

public import SpontaneousStochasticity.PathModulus.Logarithmic
import SpontaneousStochasticity.PathModulus.HolderFromLog

/-! # Local Hölder regularity on the selection event -/

public section

namespace SpontaneousStochasticity.PathModulus

open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLattice)
open Filter Homogenization Homogenization.Book.Ch02 MarkovProcess MeasureTheory Set
open Interfaces.Gridselect Interfaces.Lpselect Interfaces.Markov Interfaces.Tight
open scoped ENNReal NNReal

/-- Almost every path is Hölder on every finite horizon for all positive exponents
below `1 / (2 - gamma)`. -/
theorem ae_localPathHolder
    {d : ℕ} [NeZero d] (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d))
    (cc : Set (ShellSequence d)) (hcc : Interfaces.Closed.isClosedCubeEvent hd hg P cc)
    (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (A : ℤ → ℤ → Vec d → Set (ShellSequence d))
    (hA : ∀ m n : ℤ, (d : ℤ) + 3 ≤ m - n →
      ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
        isSmallViscosityExitEvent hd hg P c m n z (A m n z))
    (k : {m : ℤ // m ≠ 0} → ℕ) (hk : ∀ m, isLimitGridGap d c m.1 (k m))
    (j : OmegaReg d gamma) (hj : j.1 ∈ omegaSel gamma cc (omegaTight cc A) (omegaEx k A))
    (neg : Bool) (L : Vec d → PathLaw d)
    (hL : isSelectedPathLaw hd hg (if neg then Gauge.negateOmegaReg j else j) L) (x : Vec d) :
    ∀ᵐ w ∂(L x).toMeasure, ∀ T : ℝ≥0, ∀ alpha ∈ Ioo (0 : ℝ) (1 / (2 - gamma)),
      ∃ H ≥ (0 : ℝ), ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
        vecNorm (w t - w s) ≤ H * ((t : ℝ) - (s : ℝ)) ^ alpha := by
  obtain ⟨C, hC, hlog⟩ := ae_logarithmic_pathModulus hd hg c hc hc1
  have hN (N : ℕ) := hlog P cc hcc A hA k hk j hj neg L hL (N : ℝ≥0) x
  filter_upwards [eventually_countable_forall.mpr hN] with w hw
  intro T alpha hα
  obtain ⟨N, hN⟩ := exists_nat_ge (T : ℝ)
  have hTN : T ≤ (N : ℝ≥0) := by exact_mod_cast hN
  obtain ⟨δ₀, hδ₀, hmod⟩ := hw N
  obtain ⟨H, hH, hHolder⟩ := pathModulus_holder_of_logarithmic w _ hC.le hα.1 hα.2 hδ₀ hmod
  exact ⟨H, hH, fun s t hst ht => hHolder s t hst (ht.trans hTN)⟩

end SpontaneousStochasticity.PathModulus
