module

public import AnomalousScaling.TwoLevel.Defs.Config
public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.Root.Algebra.Calculus
public import AnomalousScaling.Frozen.Defs.sigmaBar

/-!
# Admissibility at a root, at the root window and for a configuration

AZ Definition 9.1(d) (`d.two.level`, `sections/09-two-levels.tex:51`). The constants of the root
expansions (`C_X`, `δ_cnt`, `ε_0`, `s_0`, `𝔯_*`, `C_𝔱`, `p`, `D`, `N_*`) are arguments. The
argument `a` bounds the rates of the expansions: it is `a_*`, or `0` for expansions of rate zero.
The asserted bounds are `B q` on the norm `𝔫_q`, all satisfied by one expansion; `B q = ⊤`
asserts nothing at the order `q`. The nonnegative variable is `ℝ≥0∞`-valued.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} {n L' L m : ℤ} {h J0 Nstar h3 : ℕ}

/-- `Y` is admissible at the root `(V, c_V)` with marked scales `T`: it has an admissible
expansion there whose sixteenth power is admissible, with norms bounded by `B`. -/
@[expose] def IsAdmissibleAtRoot [NeZero d] (M : ABKModel d) (CX δcnt ε₀ : ℝ) (h : ℕ)
    (T : Finset ℤ) (V : AnomalousScaling.Root.Window d) (cV : ℤ) (s₀ rs Ct p : ℝ) (D a : ℕ)
    (Y : (ℤ → ShellField d) → ℝ≥0∞) (B : ℝ≥0∞ → ℝ≥0∞) : Prop :=
  AEMeasurable Y M.P.toMeasure ∧
    ∃ (ι : Type) (_ : Countable ι)
      (E : AnomalousScaling.Root.RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι Y),
      (∀ α, (E.index α).Admissible D a) ∧ (∀ α, ((E.power 15).index α).Admissible D a) ∧
        ∀ q, E.norm CX (AnomalousScaling.Root.radiusProfile Ct p M.gamma rs) q ≤ B q

/-- `Y` is admissible at the window `V` with specified cutoffs `Spec`: at every root whose cutoff
is specified, and, for rate zero (`a = 0`), at every root of the window. -/
@[expose] def IsAdmissibleAtWindow [NeZero d] (M : ABKModel d) (CX δcnt ε₀ : ℝ) (h Nstar : ℕ)
    (V : AnomalousScaling.Root.Window d) (Spec : ℤ → Prop) (s₀ rs Ct p : ℝ) (D a : ℕ)
    (Y : (ℤ → ShellField d) → ℝ≥0∞) (B : ℝ≥0∞ → ℝ≥0∞) : Prop :=
  ∀ cV T, AnomalousScaling.Root.IsRoot h Nstar V cV T → Spec cV ∨ a = 0 →
    IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p D a Y B

/-- The root window `V` of a configuration. -/
@[expose] noncomputable def configWindow (hs : IsTwoScales n h J0 Nstar h3 L' L m)
    (i : pairIndex d n L' L m) (v : Fin d → ℤ)
    (hv : v - i.1.2 ∈ subcubeIndex d n (L' - h3 - 2) (L' - 2)) : AnomalousScaling.Root.Window d :=
  rootWindow n (L' - h3) v hs.2.2.2.2.2.2.2.1
    (dvd_rootCentre (sub_le_self _ (Int.natCast_nonneg _)) hs.order.2.1 i.2 hv)

/-- The window of the child `W_z`. -/
@[expose] noncomputable def childWindow (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) : AnomalousScaling.Root.Window d :=
  rootWindow n L i.1.1 (hs.1.trans hs.2.1) i.2.1.1

/-- `Y` is admissible at `V` for the configuration `(i, v)`. -/
@[expose] def IsAdmissibleAtV [NeZero d] (M : ABKModel d) (CX δcnt ε₀ s₀ rs Ct p : ℝ) (D a : ℕ)
    (hs : IsTwoScales n h J0 Nstar h3 L' L m) (i : pairIndex d n L' L m) (v : Fin d → ℤ)
    (hv : v - i.1.2 ∈ subcubeIndex d n (L' - h3 - 2) (L' - 2))
    (Y : (ℤ → ShellField d) → ℝ≥0∞) (B : ℝ≥0∞ → ℝ≥0∞) : Prop :=
  IsAdmissibleAtWindow M CX δcnt ε₀ h Nstar (configWindow hs i v hv)
    (IsSpecifiedCutoff n h L (L' - h3) i.1.1 v) s₀ rs Ct p D a Y B

/-- `Y` is admissible for the configuration: admissible at `V` and at every child root
`(W_z, m)`. -/
@[expose] def IsAdmissibleForConfig [NeZero d] (M : ABKModel d) (CX δcnt ε₀ s₀ rs Ct p : ℝ)
    (D a : ℕ) (hs : IsTwoScales n h J0 Nstar h3 L' L m) (i : pairIndex d n L' L m)
    (v : Fin d → ℤ) (hv : v - i.1.2 ∈ subcubeIndex d n (L' - h3 - 2) (L' - 2))
    (Y : (ℤ → ShellField d) → ℝ≥0∞) (B : ℝ≥0∞ → ℝ≥0∞) : Prop :=
  IsAdmissibleAtV M CX δcnt ε₀ s₀ rs Ct p D a hs i v hv Y B ∧
    ∀ T, AnomalousScaling.Root.IsRoot h Nstar (childWindow hs.order i) m T →
      IsAdmissibleAtRoot M CX δcnt ε₀ h T (childWindow hs.order i) m s₀ rs Ct p D a Y B

end AnomalousScaling.TwoLevel
