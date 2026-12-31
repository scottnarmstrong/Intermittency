module

public import AnomalousScaling.Ext.Increment.Recurrence.ObservedVectors
public import AnomalousScaling.FirstOrder.OneShell12.ReductionWeighted
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Prelim.RegAB.Triple
public import AnomalousScaling.SecondOrder.Chain1.Geometry
public import AnomalousScaling.TwoLevel.Window.Objects
import AnomalousScaling.Ext.Second.Range
import AnomalousScaling.Ext.Statements.TranslatedWeights
import AnomalousScaling.SecondOrder.Chain23.Slope
import AnomalousScaling.SecondOrder.Slopes.Data
import AnomalousScaling.SecondOrder.Slopes.Joint.Bounds
import AnomalousScaling.SecondOrder.Slopes.Translate
import AnomalousScaling.TwoLevel.A2.Main
import AnomalousScaling.TwoLevel.B4.Main

/-!
# The coarse slope against weights

AZ, Lemma 14.7 (`sections/14-increments.tex:57-63`): the envelope of the coarse slope has bounded
moments against every weight at the grandchild. The second theorem is the form for the windows of
the chain and the families of vectors observed there.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra AnomalousScaling.TwoLevel
open AnomalousScaling.Weighted AnomalousScaling.SecondOrder AnomalousScaling.FirstOrder
open scoped ENNReal

namespace AnomalousScaling

/-- **AZ Lemma 14.7**: the envelope `Z` of the coarse slope satisfies `E[Z^{2p} W] ≤ C^{2p} E[W]`
for every weight `W` of the shells up to the scale `L'` of the grandchild whose moments against an
expansion at the root of the grandchild are bounded by `Cw` times the norm of the expansion. The
envelope does not depend on `W`. The parent is centred at `3^n w`.

The number `Cw` has the role of `C₁`. As in the source, only `C` and `γ₀` depend on it; `J₁` and
`c₀` do not. Differences from the source: the parent may be translated; the bound of `W` is assumed
only for expansions at the root of the grandchild; the parameters of Section 8 are fixed before the
weights, and any admissible ones will do; the weight need not have mean one; `𝓗₂` is not needed. -/
theorem coarse_slope_envelope_of_weights :
    ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ cstar κ : ℝ, cstar ∈ Set.Ioc 0 (3 / 2) →
    κ ∈ Set.Ioo (2 / 3) 1 →
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∀ cT ∈ Set.Ioc (0 : ℝ) 1,
    ∀ ε₀ δcnt CX : ℝ, ε₀ ∈ Set.Ioc 0 (1 / 4) → δcnt ∈ Set.Ioc 0 1 → 1 ≤ CX →
      Prelim.IsRegularityTriple d cstar ε₀ δcnt CX →
    ∀ s₀ : ℝ, 0 < s₀ → s₀ < min (1 / 32) ((128 * ((j + 3 * J + 3 : ℕ) : ℝ))⁻¹ / 8) →
    ∃ E₀ : ℝ, ∀ (Estar : ℝ) (N D : ℕ), E₀ ≤ Estar →
      Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
      max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
      2 ^ 12 * N ≤ D →
    ∃ Ct₀ : ℝ, ∀ Ct : ℝ, Ct₀ ≤ Ct →
    ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ Cw : ℝ, 1 ≤ Cw → ∃ C : ℝ, 1 ≤ C ∧ Cw ≤ C ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (r : Fin (blockLength κ M.gamma).toNat) (a : ℕ) (L' L m : ℤ)
      (hs : IsTwoScales n (blockLength κ M.gamma).toNat J₀ (j + 3 * J + 3) 0 L' L m),
      L' = residueScale n (blockLength κ M.gamma) r a →
      L' + J * blockLength κ M.gamma ≤ L →
    ∀ (i : pairIndex d n L' L m) (w : Fin d → ℤ),
    ∃ Z : (ℤ → ShellField d) → ℝ≥0∞,
      Measurable[sigmaLE M L' Set.univ] Z ∧ (∀ ω, 1 ≤ Z ω) ∧
      (∀ q : ℝ, 1 ≤ q → q ≤ p → ∀ᵐ ω ∂completedLaw M,
        @foCondNorm _ (completedSigma M) (sigmaLE M L' Set.univ) (completedLaw M) (4 * q)
            (fun η ↦ ENNReal.ofReal
              (matrixOperatorNorm (windowSlope M hs.order 1 (latticePt n w) i η))) ω ≤
          ENNReal.ofReal (C * Real.sqrt (q * γ)) * Z ω) ∧
      ∀ W : (ℤ → ShellField d) → ℝ≥0∞, Measurable[sigmaLE M L' Set.univ] W →
        (∀ V : Window d, V.scale = L' → V.rot = 1 → V.centre = latticePt n i.1.2 →
          ∀ T : Finset ℤ, IsAdapted n (blockLength κ M.gamma).toNat r a T →
          IsRoot (blockLength κ M.gamma).toNat (j + 3 * J + 3) V L T →
          ∀ (ι : Type) [Countable ι] (Y : (ℤ → ShellField d) → ℝ≥0∞)
            (E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ (blockLength κ M.gamma).toNat
              T V L s₀ (rStar cT cstar M.gamma (blockLength κ M.gamma).toNat) ι Y),
            (∀ α, (E.index α).Admissible D 32) →
            ∫⁻ ω, Y ω ^ p * W ω ∂completedLaw M ≤
              (ENNReal.ofReal Cw * E.norm CX (radiusProfile Ct p M.gamma
                (rStar cT cstar M.gamma (blockLength κ M.gamma).toNat))
                  (ENNReal.ofReal (16 * ((D : ℝ) + 3) * p))) ^ p * ∫⁻ ω, W ω ∂completedLaw M) →
        ∫⁻ ω, Z ω ^ (2 * p) * W (envPull 1 (latticePt n w) ω) ∂completedLaw M ≤
          ENNReal.ofReal (C ^ (2 * p)) * ∫⁻ ω, W ω ∂completedLaw M :=
  so_slopes_of_weights 2 one_le_two (two_level_b_of_if two_level_a)

/-- **Lemma 14.7 for observed families** on the windows of the chain: the envelope `Z` of the coarse
slope on a grandchild satisfies `E[Z^{2p} ⨍_y |η_y|^p] ≤ C^{2p} s` for every family `η` which is
observed there with mean `s`, for a class `𝒲 t` of a family with the moment bounds at the root at
the choice `P`. Only `C` and `γ₀` depend on `t`; `J₁` and `c₀` do not. The coarse slope is bounded
for a parent centred at the origin; the bound of the weight is carried there by its stationarity
(`RootBound.translate`). -/
theorem exists_chain_slope_of_observed (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∀ᶠ P in LocalStability.choices d cstar κ (j + 3 * J + 3),
    ∀ (Λ : Type*) (𝒲 : Λ → LocalStability.WeightClass d κ), LocalStability.RootMomentsAt 𝒲 cstar P →
    ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ t : Λ, ∃ C : ℝ, 1 ≤ C ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (res : Fin (blockLength κ M.gamma).toNat) (a : ℕ) {k₀ k l m : ℤ}
      (hs : IsTwoScales n (blockLength κ M.gamma).toNat J₀ (j + 3 * J + 3) 0 k₀ k l),
      k₀ = residueScale n (blockLength κ M.gamma) res a →
      k₀ + J * blockLength κ M.gamma ≤ k →
    ∀ i : pairIndex d n k₀ k m,
    ∃ Z : (ℤ → ShellField d) → ℝ≥0∞,
      Measurable[sigmaLE M k₀ Set.univ] Z ∧
      (∀ y : pairCells d n k₀ i.1, ∀ q : ℝ, 1 ≤ q → q ≤ p → ∀ᵐ ω ∂completedLaw M,
        @foCondNorm _ (completedSigma M) (sigmaLE M k₀ Set.univ) (completedLaw M) (4 * q)
          (fun η ↦ ENNReal.ofReal (matrixOperatorNorm (so_chain_slope M hs.order y.1 η))) ω ≤
            ENNReal.ofReal (C * Real.sqrt (q * γ)) * Z ω) ∧
      ∀ {s : ℝ≥0∞} {η : pairCells d n k₀ i.1 → (ℤ → ShellField d) → Vec d}, 0 < s → s < ⊤ →
        IsObservedFamily (𝒲 t) M p n res a s η →
        ∫⁻ ω, Z ω ^ (2 * p) * ENNReal.ofReal (cellAvg (pairCells d n k₀ i.1) fun y ↦
          vecNorm (η y ω) ^ p) ∂completedLaw M ≤ ENNReal.ofReal (C ^ (2 * p)) * s := by
  obtain ⟨J₁, HS⟩ := coarse_slope_envelope_of_weights d hd cstar κ hcstar hκ
  refine ⟨J₁, fun J j J₀ hJ hj hJ₀ ↦ ⟨1, ⟨one_pos, le_rfl⟩,
    fun cT hcT ε₀ δcnt CX hε hδ hCX hreg s₀ hs₀ hs₀' ↦ ?_⟩⟩
  obtain ⟨E₀, HS⟩ := HS J j J₀ hJ hj hJ₀ cT hcT ε₀ δcnt CX hε hδ hCX hreg s₀ hs₀ hs₀'
  refine ⟨E₀, 0, fun Estar N D hE hN₁ hN₂ hD ↦ ?_⟩
  obtain ⟨Ct₀, HS⟩ := HS Estar N D hE hN₁ hN₂ hD
  refine ⟨max 1 Ct₀, le_max_left _ _, fun Ct hCt Λ 𝒲 ⟨c₁, hc₁, HR⟩ ↦ ?_⟩
  obtain ⟨c₂, hc₂, HS⟩ := HS Ct ((le_max_right _ _).trans hCt)
  refine ⟨min c₁ c₂, ⟨lt_min hc₁.1 hc₂.1, (min_le_left _ _).trans hc₁.2⟩, fun t ↦ ?_⟩
  obtain ⟨CR, hCR, HR⟩ := HR t
  obtain ⟨C, hC, -, HS⟩ := HS CR hCR
  refine ⟨C, hC, fun c hc ↦ ?_⟩
  obtain ⟨g₁, hg₁, HR⟩ := HR c ⟨hc.1, hc.2.trans (min_le_left _ _)⟩
  obtain ⟨g₂, hg₂, HS⟩ := HS c ⟨hc.1, hc.2.trans (min_le_right _ _)⟩
  refine ⟨min g₁ g₂, ⟨lt_min hg₁.1 hg₂.1, (min_le_left _ _).trans hg₁.2⟩, ?_⟩
  intro γ p hp M hM hrot n res a k₀ k l m hs hk₀ hgap i
  have hp1 : 1 ≤ p := one_le_two.trans hp.2.2.1
  have hpR : (γ, p) ∈ pressureRange κ c g₁ :=
    ⟨hp.1, hp.2.1.trans (min_le_left _ _), hp1, hp.2.2.2⟩
  have hh : 4 ≤ (blockLength κ M.gamma).toNat := by
    rw [hM.1]
    exact (Second.pressure_blockLength_range hκ.1 hc.1 (hc.2.trans ((min_le_left _ _).trans hc₁.2))
      hg₁.2 hpR).2.1
  obtain ⟨hcentre, hslope⟩ := so_chain_slope_window M hs.order i
  set w := soCentre n l i.1.2
  set i₀ := so_chain_pair n k₀ k l hs.order i.1.2
  obtain ⟨Z, hZm, -, hZc, hZW⟩ := HS γ p ⟨hp.1, hp.2.1.trans (min_le_right _ _), hp.2.2⟩ M hM hrot
    n res a k₀ k l hs hk₀ hgap i₀ w
  refine ⟨Z, hZm, fun y q hq hqp ↦ by simpa only [hslope y] using hZc q hq hqp,
    fun {s η} hs0 hs1 hη ↦ ?_⟩
  let Q (ω : ℤ → ShellField d) := s⁻¹ * ENNReal.ofReal (cellAvg (pairCells d n k₀ i.1) fun y ↦
    vecNorm (η y ω) ^ p)
  have hQm : Measurable[sigmaLE M k₀ Set.univ] Q := (ENNReal.measurable_ofReal.comp
    ((hη.measurable_cellAvg (zero_le_one.trans hp1)).mono (sup_le_sup_right (iSup₂_mono fun _ _ ↦
      biSup_mono fun _ _ ↦ Set.mem_univ _) _) le_rfl)).const_mul _
  have hQ1 : ∫⁻ ω, Q ω ∂completedLaw M = 1 := by
    rw [so_lintegral_completedLaw M (NullMeasurable.aemeasurable
      (hQm.mono (sigmaLE_le_completedSigma M _ _) le_rfl)),
      lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hs0.ne'), hη.mean]
    exact ENNReal.inv_mul_cancel hs0.ne' hs1.ne
  -- the weight of the pair centred at the origin
  let W (ω : ℤ → ShellField d) := Q (envPull 1 (latticePt n (-w)) ω)
  have hWm : Measurable[sigmaLE M k₀ Set.univ] W := hQm.comp (so_measurable_sigmaLE M hrot k₀ _)
  have hWQ (ω : ℤ → ShellField d) : W (envPull 1 (latticePt n w) ω) = Q ω := by
    have h : latticePt n (-w) + latticePt n w = 0 := by
      ext k
      simp [latticePt]
    simp only [W, so_envPull_one_add, h, so_envPull_one_zero]
  have hW1 : ∫⁻ ω, W ω ∂completedLaw M = 1 :=
    (@MeasurePreserving.lintegral_comp _ _ (completedSigma M) (completedSigma M)
      (completedLaw M) (completedLaw M) _ (so_measurePreserving_completed M hrot (latticePt n (-w)))
        _ (hQm.mono (sigmaLE_le_completedSigma M _ _) le_rfl)).trans hQ1
  have hWb : LocalStability.RootBound
      { cT, ε₀, δcnt, CX, s₀, Estar, Ct, N, D, Nstar := j + 3 * J + 3, aStar := 32 }
      cstar M p n res a i₀.1.2 W CR := by
    refine LocalStability.RootBound.translate hrot (x := w) (fun j' ↦ ?_)
      (hcentre ▸ HR γ p hpR M hM hrot n res a i.1.2 _ hη.mem)
    obtain ⟨-, -, h1, -, h2, -⟩ := hs
    exact (pow_dvd_pow _ (by omega)).trans (soCentre_dvd n l i.1.2 j')
  have h := hZW W hWm fun V hV hR hz T hT hrt ι _ Y E hE ↦ by
    have hV' : V = rootWindow n k₀ i₀.1.2 hs.order.1 (so_dvd_grandCentre hs.order.2.1 i₀) := by
      obtain ⟨_, _, _, _⟩ := V
      dsimp only at hV hR hz
      subst hV hR hz
      rfl
    subst hV'
    rw [hW1, mul_one]
    exact hWb k₀ hk₀ hs.order.1 _ T k hT hrt ι Y E hE
  simp only [hWQ, hW1, mul_one] at h
  refine (lintegral_congr fun ω ↦ ?_).trans_le ((lintegral_const_mul' s _ hs1.ne).trans_le
    ((mul_le_mul' le_rfl h).trans_eq (mul_comm _ _)))
  dsimp only [Q]
  rw [mul_left_comm, ← mul_assoc s, ENNReal.mul_inv_cancel hs0.ne' hs1.ne, one_mul]

end AnomalousScaling
