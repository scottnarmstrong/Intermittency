module

public import QuenchedIntermittency.Ext.UpdB.OrderLowerFinal.CellPair
public import QuenchedIntermittency.Ext.UpdB.OrderLowerFinal.SampleEvent
import AnomalousScaling.TwoLevel.ChainA.Cubes
import QuenchedIntermittency.Ext.UpdB.OrderLowerFinal.PairMean

/-!
# The event of the sample and its copy

Section 11, Step 6h (`12-order.tex:381–398`). `exists_pair_event`: with the constants of
`exists_sample_event`, the pair is in `𝖠 ∩ 𝖥_o` with probability at least `(1/4) exp(-3δ(s + C_g))`, and there
(e.ord6.cell) holds, with the slope `(1/2) exp((1-ε') c_K √γ S L_act)`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Prelim AnomalousScaling.Root AnomalousScaling.Weighted
open QuenchedIntermittency.OrderBlock QuenchedIntermittency.OrderLowerCopy
open QuenchedIntermittency.OrderLowerBlock QuenchedIntermittency.OrderTilt
open QuenchedIntermittency.OrderTiltEvent QuenchedIntermittency.Separation
open scoped ENNReal

namespace QuenchedIntermittency.OrderLowerFinal

/-- The lower bound `(1/2) exp((1-ε') c_K √γ N)` of the slope. -/
@[expose] noncomputable def pairSlope {d : ℕ} [NeZero d] (M : ABKModel d) (cstar ε' : ℝ) (r : ℕ)
    (K γ N : ℝ) : ℝ :=
  1 / 2 * Real.exp ((1 - ε') * tiltedMean M cstar r K * Real.sqrt γ * N)

/-- **The event of the pair** (`12-order.tex:381–398`). -/
theorem exists_pair_event (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {Λ₀ Λ₁ ε' : ℝ} (hΛ₀ : 0 < Λ₀) (hΛ : Λ₀ ≤ Λ₁)
    (hε' : 0 < ε') (hε'₁ : ε' ≤ 1 / 4) {ε₀ δcnt CX : ℝ} (hCX : 1 ≤ CX)
    (hTriple : IsRegularityTriple d cstar ε₀ δcnt CX) {Cδ : ℝ} (hCδ : 0 ≤ Cδ) {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hs₀' : s₀ ≤ 1 / 128) {jd N : ℕ} (hN : jd + 4 = 2 * N) (hjd1 : 1 ≤ jd)
    (hjd : 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2) {κ : ℝ} (hκ : 0 < κ)
    (r₀ : ℕ) {δch δm εd : ℝ} (hδch : 0 < δch) (hδm : 0 < δm) (hεd : 0 < εd) (hεd₁ : εd ≤ 1) :
    ∃ r : ℕ, r₀ ≤ r ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ δm ∧ ∃ act outer inner hom spacer : ℤ,
    ∃ H e₁ γ₀ ϱ₀ Cg : ℝ, ∃ S₁ : ℤ, 0 < e₁ ∧ 0 < γ₀ ∧ 0 < ϱ₀ ∧ 0 ≤ Cg ∧
    ∀ l : ℤ, l ≤ -S₁ → let G := copyBlocks act outer inner hom spacer jd l
    l + jd + 4 ≤ -1 ∧ (1 - εd) * (-(l : ℝ) - Cg) ≤ G.count * act ∧
    (G.active.card : ℝ) = G.count * act ∧
    ∀ (γ : ℝ) (M : ABKModel d), γ ≤ γ₀ → IsShellModel M γ cstar → IsRotationInvariant M →
    molecularRatio M.nu γ cstar (G.cutoff 1) ≤ ϱ₀ → (∀ k ∈ G.active, l < k) ∧
    ∀ h : ℕ, H ≤ (h : ℝ) → ∀ Tm : Finset ℤ, IsMarkedScales h Tm → ∀ n : ℤ, n + 2 ≤ l →
    ∀ rs : ℝ, 0 ≤ rs → ∀ p : ℝ, 0 < p → ∀ K ∈ Set.Icc Λ₀ Λ₁,
    let μ := tiltCopyLaw M cstar r 0 G.active K l (cube 0 (l + jd))
    ∃ A : Set (ℤ → ShellField d), MeasurableSet A ∧ A ⊆ likelihoodEvent M cstar r G.active K δch ∧
    ∀ Ξ : Fin 3 → (ℤ → ShellField d) → ℝ≥0∞,
      (∀ i, Measurable[outsideSigma M (baseWindow d l)] (Ξ i)) →
      (∀ i, ∀ᵐ ω ∂completedLaw M,
        condLExp (sigmaGT M l ⊔ sigmaLE M l (cube 0 (l + jd))ᶜ) (completedLaw M)
          (fun η ↦ Ξ i η ^ (2 : ℝ)) ω ≤ 8) →
      let E := (Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' copyGoodEvent M jd l e₁ Ξ :
        Set ((ℤ → ShellField d) × (ℤ → ShellField d)))
      1 / 4 * Real.exp (-(3 * δ * (-(l : ℝ) + Cg))) ≤ μ.real E ∧
      ∀ y : Vec d, cube (0 : Vec d) (-1) ⊆ cube y 0 → cube y 0 ⊆ cube 0 1 →
      ∀ᵐ q ∂μ, q ∈ E →
      ENNReal.ofReal (lowCellMoment M.nu_pos l 0 n p (cube 0 (l - 2)) q.2
          (growthDirection M y (l + jd + 4) q.1)) ≤
        ENNReal.ofReal ((2 / pairSlope M cstar ε' r K γ (G.count * act)) ^ p) *
          ENNReal.ofReal (lowCellMoment M.nu_pos 0 y n p (cube 0 (l - 2)) q.2 (basisVec 0)) +
        ∑ i, ENNReal.ofReal (pairFactor d e₁ κ γ i ^ p) *
          ((rootIndex i).eval (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h Tm (baseWindow d l) l)
            (rootError M.nu M.gamma (sigmaBar M) (baseWindow d l) l s₀ rs) q.2 ^ p *
              rootMaximal M Cδ n p l q.2) := by
  obtain ⟨H, δ₀, hδ₀, hcell⟩ :=
    exists_pair_cell_le d hd hcstar.1 hCX hTriple hCδ hs₀ hs₀' hN hjd1 hjd hκ
  choose! e₁ γp he₁ hγp hcell using hcell
  obtain ⟨r, hr, δ, hδ, hδm', act, outer, inner, hom, spacer, T, hT, C, γ₀, ϱ₀, Cg, S₁, hγ₀, hϱ₀, hCg,
    hev⟩ := exists_sample_event d hd cstar hcstar hΛ₀ hΛ hε' hε'₁ hδ₀ hjd r₀ hδch hδm hεd hεd₁ e₁ he₁
  refine ⟨r, hr, δ, hδ, hδm', act, outer, inner, hom, spacer, H, e₁ T C, min γ₀ (γp T C), ϱ₀, Cg, S₁,
    he₁ T hT C, lt_min hγ₀ (hγp T hT C), hϱ₀, hCg, ?_⟩
  intro l hl G
  obtain ⟨hl1, hdens, hcard, hev⟩ := hev l hl
  refine ⟨hl1, hdens, hcard, fun γ M hγ hM hR hmol ↦ ?_⟩
  obtain ⟨hactive, hev⟩ := hev γ M (hγ.trans (min_le_left ..)) hM hR hmol
  refine ⟨hactive, ?_⟩
  intro h hh Tm hTm n hn rs hrs p hp K hK μ
  obtain ⟨A, hA, hAL, hAprob, hAgood⟩ := hev K hK
  refine ⟨A, hA, hAL, ?_⟩
  intro Ξ hΞ h8 E
  refine ⟨hAprob Ξ hΞ h8, fun y hy hy' ↦ ?_⟩
  filter_upwards [tiltCopyLaw_ae_gt M cstar r 0 K (cube 0 (l + jd)) (I := G.active),
    tiltCopyLaw_ae_le M cstar r 0 K (cube 0 (l + jd)) (I := G.active),
    tiltCopyLaw_ae_snd M cstar r K (I := G.active) (jd := jd) (l := l) (Cutoff.ae_lowerTailGood M)]
    with q hgt hle hgood hq
  obtain ⟨h1, h2, h3, h4⟩ := hAgood q.1 hq.1
  exact hcell T hT C M γ hM (hγ.trans (min_le_right ..)) h hh Tm hTm n l hn (by omega) rs hrs p hp q.2 q.1
    hgood h1 hgt hle h2 h3 hq.2.1 y ((TwoLevel.chainA_cube_subset _ hl1).trans hy)
    (pairSlope M cstar ε' r K γ (G.count * act)) (by unfold pairSlope; positivity) (h4 y hy hy')

end QuenchedIntermittency.OrderLowerFinal
