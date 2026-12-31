module

public import AnomalousScaling.Frozen.Defs.matInner
public import IntermittentField.Exponents.Joining.WindowB.Window
public import IntermittentField.Frozen.Defs.sphereProb
public import Mathlib.Analysis.Convex.Function
public import QuenchedIntermittency.Ext.UpdB.Extended.JoinWindow
public import QuenchedIntermittency.Frozen.Defs.IsDissipationExponent
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
import IntermittentField.Exponents.Quenched.FrobAll
import IntermittentField.Frozen.exists_isEnergyMeasure
import QuenchedIntermittency.Common.Rates.LogRate
import QuenchedIntermittency.Ext.UpdB.Extended.Dissipation
import QuenchedIntermittency.Ext.UpdB.Extended.Join
import QuenchedIntermittency.Ext.UpdB.Extended.Properties
import QuenchedIntermittency.Ext.UpdB.Extended.TraceMoments
import QuenchedIntermittency.Ext.UpdB.LocalDim.SmallDim
import QuenchedIntermittency.Zero.Limits.Bridge

/-!
# The exponents at the orders up to `γ ^ (-1 + δ)`

`sections/12-order.tex:67-115` (Step 4 of the proof of Theorem 3.19): the smoothed joining argument
at the wide orders gives the exponents of the structure functions and of the dissipation, their
convexity, continuity and bounds, and the almost sure upper bounds for the cell averages.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Weighted AnomalousScaling.Root IntermittentField
open QuenchedIntermittency.Common QuenchedIntermittency.Zero
open Homogenization.Book.Ch02 (vecNorm)
open scoped ENNReal

namespace QuenchedIntermittency

variable {d : ℕ}

/-- A limit of the real logarithmic rates of `𝒮⁰_p(N)`, the same for all unit `e'`, determines the
exponent. -/
theorem order_isInviscidExponent_iff [NeZero d] {M : ABKModel d} {p ξ : ℝ}
    (h : ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
      (∀ (N : ℤ) (hN : 2 ≤ N), 0 < inviscidStructureFn M e' p N hN ∧
        inviscidStructureFn M e' p N hN < ⊤) ∧
      Tendsto (fun k : ℕ ↦ Real.logb 3 (inviscidStructureFn M e' p (k + 2) (by omega)).toReal /
        ((k : ℝ) + 2)) atTop (𝓝 ξ)) (x : ℝ) : IsInviscidExponent M p x ↔ x = ξ := by
  have he : Book.Ch02.vecNorm (Pi.single 0 1 : Vec d) = 1 := by simp [Book.Ch02.vecNorm]
  refine ⟨fun hx ↦ qizero_eq_of_logRate (hx _ he) (h _ he).2, ?_⟩
  rintro rfl e' he'
  exact qicommon_tendsto_logRate (Eventually.of_forall fun k ↦ (h e' he').1 _ _) (h e' he').2

/-- A limit of the real logarithmic rates of `𝒟_q(N)`, the same for all energy measures, determines
the dissipation exponent. -/
theorem order_isDissipationExponent_iff {M : ABKModel d} {q ζ : ℝ}
    (hex : ∃ μ, IsEnergyMeasure M 0 μ)
    (h : ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      (∀ k : ℕ, 0 < dissipationMoment M μ q ((k : ℤ) + 2) (by omega) ∧
        dissipationMoment M μ q ((k : ℤ) + 2) (by omega) < ⊤) ∧
      Tendsto (fun k : ℕ ↦ Real.logb 3 (dissipationMoment M μ q ((k : ℤ) + 2) (by omega)).toReal /
        ((k : ℝ) + 2)) atTop (𝓝 ζ)) (x : ℝ) : IsDissipationExponent M q x ↔ x = ζ := by
  obtain ⟨μ, hμ⟩ := hex
  refine ⟨fun hx ↦ qizero_eq_of_logRate (hx μ hμ) (h μ hμ).2, ?_⟩
  rintro rfl μ' hμ'
  exact qicommon_tendsto_logRate (Eventually.of_forall (h μ' hμ').1) (h μ' hμ').2

/-- Step 4 of the proof of Theorem 3.19 (`12-order.tex:67–115`): exponents at the orders up to
`γ^{−1+δ}`. `C_reg` first; for `δ ∈ (0,1)` a threshold `γ_e(δ)`; for `γ ≤ γ_e` and every law, with
`P_δ = γ^{−1+δ} ≥ 2`: the cell moments of `𝒮⁰_p` are integrable; one function `ξf` gives the
exponent `ξ_p` for every real `p ∈ [2, P_δ]`, convex, continuous on the closed interval, with
`ξ_p/p` nondecreasing and `γp/2 ≤ ξ_p ≤ min(p·max(C_reg√γ, C_reg log 3·γp/2), p/4)`; the dissipation
exponent is `μ_q = ξ_{2q} − γq` for `q ∈ [1, P_δ/2]`; an energy measure exists, its sphere-averaged
cell moments are integrable; and almost surely, for all such `p`, `q` and `η > 0`, eventually in
`N`, `⨍ (B:B)^{p/2} ≤ 3^{N(ξ_p+η)}` and `⨍ (tr |Q|⁻¹M_γ(Q))^q ≤ 3^{N(ξ_{2q}−γq+η)}` over the cells
`Q ∈ 𝒞_{−N}(A_*)` (`01-statements.tex:85–94` in the eventual form). -/
theorem inviscidExponent_extended_range (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ Creg : ℝ, 1 ≤ Creg ∧ ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ γe : ℝ, 0 < γe ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γe →
      let Pδ : ℝ := γ ^ (-1 + δ)
      2 ≤ Pδ ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      (∀ (p : ℝ), 2 ≤ p → ∀ (N : ℤ), 2 ≤ N →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
          Integrable (fun ω ↦ cellAvg (cellIndex d (-N) (-2)) fun y ↦
            Book.Ch02.vecNorm (matVecMul (matTranspose
              (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω)) e') ^ p) M.P.toMeasure) ∧
      ∃ ξf : ℝ → ℝ,
        (∀ p ∈ Set.Icc (2 : ℝ) Pδ, ∀ x : ℝ, IsInviscidExponent M p x ↔ x = ξf p) ∧
        ConvexOn ℝ (Set.Icc 2 Pδ) ξf ∧ ContinuousOn ξf (Set.Icc 2 Pδ) ∧
        MonotoneOn (fun p ↦ ξf p / p) (Set.Icc 2 Pδ) ∧
        (∀ p ∈ Set.Icc (2 : ℝ) Pδ, γ * p / 2 ≤ ξf p ∧
          ξf p ≤ min (p * max (Creg * Real.sqrt γ) (Creg * Real.log 3 * γ * p / 2)) (p / 4)) ∧
        (∀ q ∈ Set.Icc (1 : ℝ) (Pδ / 2), ∀ x : ℝ,
          IsDissipationExponent M q x ↔ x = ξf (2 * q) - γ * q) ∧
        (∃ μ, IsEnergyMeasure M 0 μ) ∧
        ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
        (∀ q ∈ Set.Icc (1 : ℝ) (Pδ / 2), ∀ (N : ℤ), 2 ≤ N →
          Integrable (fun ω ↦ cellAvg (cellIndex d (-N) (-2)) fun y ↦
            ∫ ξ, vecDot (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d)))
              (matVecMul (((volume (cube (latticePt (-N) (y : Fin d → ℤ)) (-N))).toReal)⁻¹ •
                μ ω (cube (latticePt (-N) (y : Fin d → ℤ)) (-N)))
                (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d)))) ^ q ∂sphereProb d) M.P.toMeasure) ∧
        let B : ℕ → (Fin d → ℤ) → (ℤ → ShellField d) → Mat d := fun N y ω ↦
          inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω
        ∀ᵐ ω ∂M.P.toMeasure,
          (∀ p ∈ Set.Icc (2 : ℝ) Pδ, ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
            cellAvg (cellIndex d (-(N : ℤ)) (-2)) (fun y ↦ matInner (B N y ω) (B N y ω) ^ (p / 2)) ≤
              (3 : ℝ) ^ (N * (ξf p + η))) ∧
          ∀ q ∈ Set.Icc (1 : ℝ) (Pδ / 2), ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
            cellAvg (cellIndex d (-(N : ℤ)) (-2)) (fun y ↦
              Matrix.trace
                (((volume (cube (latticePt (-(N : ℤ)) (y : Fin d → ℤ)) (-(N : ℤ)))).toReal)⁻¹ •
                μ ω (cube (latticePt (-(N : ℤ)) (y : Fin d → ℤ)) (-(N : ℤ)))) ^ q) ≤
              (3 : ℝ) ^ (N * (ξf (2 * q) - γ * q + η)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨Creg, hCreg, HE⟩ := order_exponent_of_join d hd cstar hcstar (B := d + 29)
    fun δ hδ ↦ order_join_of_window d hd cstar hcstar hδ (order_window d hd cstar hcstar hδ)
  refine ⟨Creg, hCreg, fun δ hδ₀ hδ₁ ↦ ?_⟩
  obtain ⟨γ₁, hγ₁, HE⟩ := HE δ ⟨hδ₀, hδ₁⟩
  obtain ⟨γ₂, hγ₂, HD⟩ := order_dissipation_rate d hd cstar hcstar ⟨hδ₀, hδ₁⟩
  obtain ⟨γ₃, hγ₃, HI⟩ := order_integrable_dissipation d hd cstar hcstar
  obtain ⟨γ₄, hγ₄, HT⟩ := order_trace_ae d hd cstar hcstar
  obtain ⟨γ₅, hγ₅, HB⟩ := quenched_frob_all d hd cstar hcstar
  obtain ⟨γ₆, hγ₆, HM⟩ := exists_isEnergyMeasure d hd cstar hcstar
  obtain ⟨γ₇, hγ₇, HS⟩ := qidim_integrable_cellAvg d hd cstar hcstar
  refine ⟨min (min (min γ₁ γ₂) (min γ₃ γ₄)) (min (min γ₅ γ₆) γ₇), by positivity, fun γ hγ hle ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨⟨hle₁, hle₂⟩, hle₃, hle₄⟩, ⟨hle₅, hle₆⟩, hle₇⟩ := hle
  obtain ⟨hP, HE⟩ := HE γ hγ hle₁
  refine ⟨hP, fun M hM hrot ↦ ⟨HS γ hγ hle₇ M hM hrot, ?_⟩⟩
  obtain ⟨ξ, hξ, hlim, hconv, hcont, hmono, hbd⟩ := HE M hM hrot
  have hex := (HM γ hγ hle₆ M hM hrot).1 0
  have hq {q : ℝ} (hq : q ∈ Set.Icc 1 (γ ^ (-1 + δ) / 2)) :
      2 * q ∈ Set.Icc 2 (γ ^ (-1 + δ)) := ⟨by linarith only [hq.1], by linarith only [hq.2]⟩
  have hdiss (q : ℝ) (hq' : q ∈ Set.Icc 1 (γ ^ (-1 + δ) / 2)) :=
    HD γ hγ hle₂ q hq'.1 (hq hq').2 M hM hrot (ξ (2 * q)) (hξ (2 * q) (hq hq'))
  refine ⟨ξ, fun p hp ↦ order_isInviscidExponent_iff (hlim p hp), hconv, hcont, hmono, hbd,
    fun q hq' ↦ order_isDissipationExponent_iff hex (hdiss q hq'), hex, fun μ hμ ↦
    ⟨fun q hq' ↦ HI γ hγ hle₃ M hM hrot μ hμ q hq'.1, ?_⟩⟩
  have he : Book.Ch02.vecNorm (Pi.single 0 1 : Vec d) = 1 := by simp [Book.Ch02.vecNorm]
  have hfrob := HB γ hγ hle₅ M hM hrot _ he (γ ^ (-1 + δ)) ξ hP hconv
    (fun p hp ↦ (by have := hp.1; positivity : 0 < γ * p / 2).trans_le (hbd p hp).1)
    fun p hp ↦ (hlim p hp _ he).2
  filter_upwards [hfrob, HT γ hγ hle₄ M hM hrot μ hμ _ ξ hP hconv (fun p hp ↦ (hbd p hp).1)
    fun q hq' ↦ hdiss q hq' μ hμ] with ω h₁ h₂
  exact ⟨fun p hp η hη ↦ h₁ p hp.1 hp.2 η hη, h₂⟩

end QuenchedIntermittency
