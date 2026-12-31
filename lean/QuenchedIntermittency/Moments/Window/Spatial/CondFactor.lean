module

public import AnomalousScaling.Root.Defs.Expansion
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
import AnomalousScaling.Weighted.Tree.Estimate
import AnomalousScaling.Weighted.Tree.Child
import AnomalousScaling.Weighted.TreeBottom.CondHolder

/-!
# The conditional bound of a window factor

Step 3 of Proposition 5.4(b), for abstract random variables: the size of the tree is integrated by the
conditional Cauchy–Schwarz inequality, and the three terms in the bound of the window error are added. The
second part evaluates the index which lists the canonical root error `k` times.
-/

public section

open MeasureTheory ProbabilityTheory Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Weighted AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace QuenchedIntermittency.Moments

/-- Integrate a tree bound with the size `Ξ` over a smaller σ-algebra which contains the weight. -/
theorem qiwinB5_pull_root {Ω : Type*} {g v m : MeasurableSpace Ω}
    {μ : @Measure Ω m} [IsProbabilityMeasure μ] (hgv : g ≤ v) (hv : v ≤ m)
    {F Ξ Φ : Ω → ℝ≥0∞} {K : ℝ≥0∞} (hΞ : Measurable[v] Ξ) (hΦ : Measurable[g] Φ)
    (htree : ∀ᵐ ω ∂μ, condLExp v μ F ω ≤ K * Ξ ω * Φ ω)
    (hsize : ∀ᵐ ω ∂μ, condLExp g μ (fun η ↦ Ξ η ^ (2 : ℝ)) ω ≤ 8) :
    ∀ᵐ ω ∂μ, condLExp g μ F ω ≤ 3 * K * Φ ω := by
  have hg := hgv.trans hv
  have hΞm := ((hΞ.mono hv le_rfl).aemeasurable (μ := μ))
  have hΞcs := wtCondLExp_holder hg hΞm (aemeasurable_const (b := (1 : ℝ≥0∞)))
    Real.HolderConjugate.two_two
  simp only [mul_one, ENNReal.one_rpow, condLExp_const hg μ] at hΞcs
  have hp := wtCondLExp_mul_of_measurable hg (hΦ.const_mul K) hΞm
  have hh : ∀ᵐ ω ∂μ, condLExp v μ F ω ≤ (K * Φ ω) * Ξ ω :=
    htree.mono fun ω h ↦ h.trans_eq (mul_right_comm ..)
  filter_upwards [tree_condLExp_tower hgv hv F, condLExp_mono (mΩ := g) hh, hp, hΞcs, hsize]
    with ω ht hb he hc hs
  rw [← ht]
  refine hb.trans (he.le.trans ?_)
  have h3 : condLExp g μ Ξ ω ≤ 3 := hc.trans
    ((ENNReal.rpow_le_rpow hs (by norm_num)).trans
      ((ENNReal.rpow_le_rpow (by norm_num : (8 : ℝ≥0∞) ≤ 9) (by norm_num)).trans_eq
        (by rw [show (9 : ℝ≥0∞) = 3 ^ (2 : ℝ) by norm_num, ← ENNReal.rpow_mul]; norm_num)))
  exact (mul_le_mul' le_rfl h3).trans_eq (by ac_rfl)

/-- The conditional expectation of `U L` when `U ≤ J (1 + Y + E)`, the products `L` and `Y L` have the
conditional bound `3 K Φ`, and `E ≥ 1` is measurable for the conditioning σ-algebra. -/
theorem qiwin_condLExp_factor_le {Ω : Type*} {g m : MeasurableSpace Ω}
    {μ : @Measure Ω m} [IsProbabilityMeasure μ] (hg : g ≤ m) {U L Y E Φ : Ω → ℝ≥0∞} {J K : ℝ≥0∞}
    (hL : Measurable[m] L) (hY : Measurable[m] Y) (hE : Measurable[g] E) (hE1 : ∀ ω, 1 ≤ E ω)
    (hU : ∀ ω, U ω ≤ J * (1 + Y ω + E ω))
    (h₀ : ∀ᵐ ω ∂μ, condLExp g μ L ω ≤ 3 * K * Φ ω)
    (h₁ : ∀ᵐ ω ∂μ, condLExp g μ (fun η ↦ Y η * L η) ω ≤ 3 * K * Φ ω) :
    ∀ᵐ ω ∂μ, condLExp g μ (fun η ↦ U η * L η) ω ≤ 9 * (J * K) * (E ω * Φ ω) := by
  let B := fun η ↦ Y η * L η
  let D := E * L
  let P := (L + B) + D
  have hBm : Measurable[m] B := hY.mul hL
  have hDm : Measurable[m] D := (hE.mono hg le_rfl).mul hL
  have hdom : ∀ᵐ ω ∂μ, U ω * L ω ≤ J * P ω := Filter.Eventually.of_forall fun ω ↦
    (mul_le_mul' (hU ω) (le_refl (L ω))).trans_eq
      (by dsimp only [P, D, B, Pi.add_apply, Pi.mul_apply]; ring)
  have hpull := wtCondLExp_mul_of_measurable (μ := μ) hg hE hL.aemeasurable
  have hsm := condLExp_smul (P := μ) (mΩ := g) P ((hL.add hBm).add hDm).aemeasurable J
  have ha₁ := condLExp_add_left (P := μ) (mΩ := g) B hL.aemeasurable
  have ha₂ := condLExp_add_right (P := μ) (mΩ := g) (L + B) hDm.aemeasurable
  filter_upwards [condLExp_mono (mΩ := g) hdom, hsm, ha₁, ha₂, hpull, h₀, h₁]
    with ω hdom' hsm' ha₁' ha₂' hpull' h₀ h₁
  refine hdom'.trans ?_
  change condLExp g μ (J • P) ω ≤ _
  rw [hsm']
  change J * condLExp g μ ((L + B) + D) ω ≤ _
  have hEL : condLExp g μ (E * L) ω = E ω * condLExp g μ L ω := hpull'
  rw [ha₂', Pi.add_apply, ha₁', Pi.add_apply, hEL]
  have hbase : 3 * K * Φ ω ≤ 3 * K * (E ω * Φ ω) :=
    mul_le_mul' le_rfl (le_mul_of_one_le_left' (hE1 ω))
  have hlast : E ω * condLExp g μ L ω ≤ 3 * K * (E ω * Φ ω) :=
    (mul_le_mul' (le_refl (E ω)) h₀).trans_eq (by ac_rfl)
  calc
    _ ≤ J * (3 * K * (E ω * Φ ω) + 3 * K * (E ω * Φ ω) + 3 * K * (E ω * Φ ω)) :=
      mul_le_mul' le_rfl (add_le_add (add_le_add (h₀.trans hbase) (h₁.trans hbase)) hlast)
    _ = _ := by ring

/-- The index of rate zero which lists the root error of type `cor` with the parameter `1/32` and the
base radius `k` times. -/
@[expose] def qiwin_corIndex (k : ℕ) : PureIndex RootAtom :=
  ⟨0, List.replicate k ((.cor, false), 0)⟩

/-- The value of `qiwin_corIndex k` is the `k`-th power of the canonical root error. -/
theorem qiwin_corIndex_eval {d : ℕ} (k : ℕ) (N : (ℤ → ShellField d) → ℝ≥0∞) (ν γ : ℝ) (σ : ℤ → ℝ)
    (w : Window d) (cut : ℤ) (s₀ rs : ℝ) (ω : ℤ → ShellField d) :
    (qiwin_corIndex k).eval N (rootError ν γ σ w cut s₀ rs) ω =
      canonicalError ν γ σ w cut .cor (1 / 32) rs ω ^ k := by
  simp [qiwin_corIndex, PureIndex.eval, rootError]

/-- The profile of `qiwin_corIndex k` is the `k`-th power of the profile at the base radius. -/
theorem qiwin_corIndex_profile (k : ℕ) (CX : ℝ) (ρ : ℕ → ℝ≥0∞) :
    (qiwin_corIndex k).profile CX ρ = ρ 0 ^ k := by
  simp [qiwin_corIndex, PureIndex.profile]

end QuenchedIntermittency.Moments
