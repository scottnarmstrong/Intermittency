module

public import AnomalousScaling.TwoLevel.Defs.Admissible

/-!
# Comparing admissible expansions at two orders `p`

The order `p` enters the norm `𝔫_q` of an expansion of admissible degree `D` only through the
base radius profile `𝔱_{𝔯_*}(p)` (AZ `07:62`), once per pure factor (`07:90`: admissible factors have
radius index zero). If the profile at `p` is at most `K` times the one at `p'`, the norm at `p` is
at most `K^D` times the one at `p'`, whatever the rates; and by monotonicity in `q` the bound
needed at `q` may be read off at any larger order `q'`. The transfer lemmas below carry
admissibility at a root, at the root window and for a configuration (AZ Definition 9.1(d)) from
`p'` to `p`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

/-- The profile of a pure index of base radii is `K^N`-Lipschitz in the base profile. -/
theorem profile_le_pow_mul_of_factors_zero {Atom : Type*} (i : PureIndex Atom) (CX : ℝ)
    {P P' : ℕ → ℝ≥0∞} {K : ℝ≥0∞} {N : ℕ} (hK : 1 ≤ K) (hP : P 0 ≤ K * P' 0)
    (hlen : i.factors.length ≤ N) (h0 : ∀ k ∈ i.factors, k.2 = 0) :
    i.profile CX P ≤ K ^ N * i.profile CX P' := by
  have e : ∀ P : ℕ → ℝ≥0∞, (i.factors.map (fun j ↦ P j.2)).prod = P 0 ^ i.factors.length :=
    fun P ↦ by
      rw [List.map_congr_left fun k hk ↦ congrArg P (h0 k hk)]
      simp
  unfold PureIndex.profile
  rw [e, e]
  calc _ ≤ 4 ^ min i.rate 1 * ENNReal.ofReal (Real.exp CX) ^ i.rate *
        (K * P' 0) ^ i.factors.length := by gcongr
    _ = K ^ i.factors.length * (4 ^ min i.rate 1 * ENNReal.ofReal (Real.exp CX) ^ i.rate *
        P' 0 ^ i.factors.length) := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr

/-- The norm of an expansion of degree at most `N` and base radii is `K^N`-Lipschitz in the base
profile, at any rate. -/
theorem expansion_norm_le_pow_mul_norm {Ω Atom ι : Type*} {Y : Ω → ℝ≥0∞}
    {m : MeasurableSpace Ω} [Countable ι] {outside : MeasurableSpace Ω} {countExp : Ω → ℝ≥0∞}
    {μ : @Measure Ω m} {error : Atom × ℕ → Ω → ℝ≥0∞}
    (E : Expansion ι μ outside countExp error Y) (CX : ℝ) {P P' : ℕ → ℝ≥0∞} {K : ℝ≥0∞}
    {N : ℕ} (hK : 1 ≤ K) (hP : P 0 ≤ K * P' 0)
    (hind : ∀ i, (E.index i).factors.length ≤ N ∧ ∀ k ∈ (E.index i).factors, k.2 = 0)
    (q : ℝ≥0∞) : E.norm CX P q ≤ K ^ N * E.norm CX P' q := by
  unfold Expansion.norm
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i ↦ ?_
  rw [← mul_assoc]
  exact mul_le_mul' (profile_le_pow_mul_of_factors_zero _ CX hK hP (hind i).1 (hind i).2) le_rfl

variable {d : ℕ} {n L' L m : ℤ} {h J0 Nstar h3 : ℕ}

/-- Admissibility at a root passes from the order `p'` to the order `p` when the base profile
at `p` is at most four times the one at `p'`, and the bound at each order `q` is at least `4^D`
times the bound at some order `q' ≥ q`. -/
theorem IsAdmissibleAtRoot.of_profile_le [NeZero d] {M : ABKModel d} {CX δcnt ε₀ : ℝ} {T : Finset ℤ}
    {V : Window d} {cV : ℤ} {s₀ rs Ct p p' : ℝ} {D a : ℕ} {Y : (ℤ → ShellField d) → ℝ≥0∞}
    {B B' : ℝ≥0∞ → ℝ≥0∞}
    (H : IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p' D a Y B')
    (hP : radiusProfile Ct p M.gamma rs 0 ≤ 4 * radiusProfile Ct p' M.gamma rs 0)
    (hB : ∀ q, ∃ q' ≥ q, 4 ^ D * B' q' ≤ B q) :
    IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p D a Y B := by
  obtain ⟨hm, ι, hι, E, hE, hE15, hn⟩ := H
  refine ⟨hm, ι, hι, E, hE, hE15, fun q ↦ ?_⟩
  obtain ⟨q', hq', hb⟩ := hB q
  calc _ ≤ 4 ^ D * E.norm CX (radiusProfile Ct p' M.gamma rs) q :=
        expansion_norm_le_pow_mul_norm E CX (by norm_num) hP
          (fun j ↦ ⟨(hE j).1, (hE j).2.2⟩) q
    _ ≤ 4 ^ D * B' q' := mul_le_mul' le_rfl ((E.norm_mono _ _ hq').trans (hn q'))
    _ ≤ B q := hb

/-- The transfer for the root window of a configuration. -/
theorem IsAdmissibleAtV.of_profile_le [NeZero d] {M : ABKModel d} {CX δcnt ε₀ s₀ rs Ct p p' : ℝ}
    {D a : ℕ} {hs : IsTwoScales n h J0 Nstar h3 L' L m} {i : pairIndex d n L' L m}
    {v : Fin d → ℤ} {hv : v - i.1.2 ∈ subcubeIndex d n (L' - h3 - 2) (L' - 2)}
    {Y : (ℤ → ShellField d) → ℝ≥0∞} {B B' : ℝ≥0∞ → ℝ≥0∞}
    (H : IsAdmissibleAtV M CX δcnt ε₀ s₀ rs Ct p' D a hs i v hv Y B')
    (hP : radiusProfile Ct p M.gamma rs 0 ≤ 4 * radiusProfile Ct p' M.gamma rs 0)
    (hB : ∀ q, ∃ q' ≥ q, 4 ^ D * B' q' ≤ B q) :
    IsAdmissibleAtV M CX δcnt ε₀ s₀ rs Ct p D a hs i v hv Y B :=
  fun cV T hT hc ↦ (H cV T hT hc).of_profile_le hP hB

/-- The transfer for a configuration. -/
theorem IsAdmissibleForConfig.of_profile_le [NeZero d] {M : ABKModel d}
    {CX δcnt ε₀ s₀ rs Ct p p' : ℝ} {D a : ℕ} {hs : IsTwoScales n h J0 Nstar h3 L' L m}
    {i : pairIndex d n L' L m} {v : Fin d → ℤ}
    {hv : v - i.1.2 ∈ subcubeIndex d n (L' - h3 - 2) (L' - 2)} {Y : (ℤ → ShellField d) → ℝ≥0∞}
    {B B' : ℝ≥0∞ → ℝ≥0∞}
    (H : IsAdmissibleForConfig M CX δcnt ε₀ s₀ rs Ct p' D a hs i v hv Y B')
    (hP : radiusProfile Ct p M.gamma rs 0 ≤ 4 * radiusProfile Ct p' M.gamma rs 0)
    (hB : ∀ q, ∃ q' ≥ q, 4 ^ D * B' q' ≤ B q) :
    IsAdmissibleForConfig M CX δcnt ε₀ s₀ rs Ct p D a hs i v hv Y B :=
  ⟨H.1.of_profile_le hP hB, fun T hT ↦ (H.2 T hT).of_profile_le hP hB⟩

end AnomalousScaling.TwoLevel
