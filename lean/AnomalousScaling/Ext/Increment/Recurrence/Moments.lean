module

public import AnomalousScaling.Ext.Increment.Recurrence.DecouplingWeights
public import AnomalousScaling.Ext.Increment.Recurrence.ObservedVectors
public import AnomalousScaling.Ext.Increment.Recurrence.RootMoments
public import AnomalousScaling.Frozen.residueScale_ge_base
import AnomalousScaling.Ext.Increment.First

/-!
# Moments of the increments

AZ, Lemma 14.17 (`sections/14-increments.tex:218-228`), with its three parts in one statement.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra AnomalousScaling.Weighted
open scoped ENNReal

namespace AnomalousScaling

variable (d : ℕ) [NeZero d]

/-- **AZ Lemma 14.17**: at a step `b` of a residue where `𝒟` is almost monotone, for a window `V` of
scale `l = m_b`: (a) the moments of `S'*_V(a_l)` against `Y^p`, for `Y` with an admissible expansion
at a root of `V`; (b) the increment vectors of `V` are observed for `𝒟`, for the class
`incrementWeights`, which has the moment bounds of Definition 14.1(a); (c) the moments of the
increments of a linear family of solutions of sizes at most `Y`, against the shells above `l`.

The bounds hold for every shift `ϑ`. The class `incrementWeights` does not depend on any `C₁`, so it
is a family of one class. The moment bounds in (b) hold at every admissible choice of the parameters
of Section 8, in particular at one choice which serves for all lemmas of Section 14, and those in
(a) and (c) at the given one, which may be any of them.

Differences from the source: the norms in (a) and (c) have the orders `2p` and `4p`, which are
smaller than that of the source; `𝓗₂` for `𝒮_p` is not needed. In (c) the family enters
through its values `u i` at the basis vectors and the increments `v` of those. -/
theorem increment_weighted_moments (hd : 2 ≤ d) {cstar κ : ℝ} (hcstar : cstar ∈ Set.Ioc 0 (3 / 2))
    (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    LocalStability.RootMoments (fun _ : Unit ↦ incrementWeights d κ) cstar ∧
    LocalStability.ChildMoments (fun _ : Unit ↦ incrementWeights d κ) cstar ∧
    ∃ Cδ₀ cb : ℝ, 1 ≤ Cδ₀ ∧ cb ∈ Set.Ioc 0 1 ∧
    ∀ Cδ : ℝ, Cδ₀ ≤ Cδ → ∀ cT ∈ Set.Ioc (0 : ℝ) cb,
    ∀ ε₀ δcnt CX : ℝ, ε₀ ∈ Set.Ioc 0 (1 / 4) → δcnt ∈ Set.Ioc 0 1 → 1 ≤ CX →
    ∀ (Nstar aStar : ℕ) (s₀ : ℝ), 1 ≤ Nstar → s₀ ∈ Set.Ioc 0 (1 / 32) →
    ∀ (Estar : ℝ) (N D : ℕ), splitRareExponent d CX aStar ≤ Estar →
      Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
      max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
      2 * N ≤ D →
    ∃ Cfr : ℝ, 1 ≤ Cfr ∧ ∀ Ct : ℝ, Cfr ≤ Ct →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ} (hp : (γ, p) ∈ admissibleRange κ c γ₀),
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ {n : ℤ} {r : ℝ} (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1)) {e e' : Vec d},
      vecNorm e = 1 → ∀ he' : vecNorm e' = 1,
    ∀ ϑ : cube (0 : Vec d) 0,
    let 𝒟 := incrementCellStructure M n r hr ϑ e' he' p hp.2.2.1
    let h := (blockLength κ M.gamma).toNat
    let rs := rStar cT cstar γ h
    ∀ (res : Fin h) (b : ℕ),
    let x (a : ℕ) :=
      𝒟 ⟨residueScale n (blockLength κ M.gamma) res a, residueScale_ge_base n _ res a⟩
    (∀ a a' : ℕ, a ≤ a' → a' ≤ b → 0 < x a ∧ x a < ⊤ ∧ x a ≤ 2 * x a' ∧
      𝒟 ⟨n + 2, le_rfl⟩ ≤ 2 * x a') →
    -- (b)
    (∀ i : (Fin d → ℤ) × (Fin d → ℤ), IsObservedFamily (incrementWeights d κ) M p n res b (i := i)
      (x b) fun y ↦ incrementVector M.nu_pos n (residueScale n (blockLength κ M.gamma) res b)
        (residueScale_ge_base n _ res b) i.2 y.1 y.2 ϑ r hr e' he') ∧
    ∀ V : Window d, V.scale = residueScale n (blockLength κ M.gamma) res b →
    ∀ (cV : ℤ) (T : Finset ℤ), IsRoot h Nstar V cV T → IsAdapted n h res b T →
    ∀ (ι : Type) [Countable ι] (Y : (ℤ → ShellField d) → ℝ≥0∞)
      (E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι Y),
      (∀ α, (E.index α).factors.length ≤ D ∧ (E.index α).rate ≤ aStar) →
      -- (a)
      (∫⁻ ω, Y ω ^ p * obsMaximal (incrementObservable n ϑ r e' p) (sigmaBar M) Cδ V
          (coeffField M.nu V.scale ω) ∂completedLaw M ≤
        (ENNReal.ofReal C * E.norm CX (radiusProfile Ct p γ rs) (ENNReal.ofReal (2 * p))) ^ p *
          x b) ∧
      -- (c)
      ∀ X : (ℤ → ShellField d) → ℝ≥0∞, Measurable[sigmaGT M V.scale] X →
      ∀ v : (ℤ → ShellField d) → cellIndex d n (V.scale - 2) → Vec d,
      (∀ᵐ ω ∂completedLaw M, ∃ (u : Fin d → H1Function V.carrier) (g : Fin d → Vec d → Vec d),
        (∀ i, IsAdmissiblePair V (coeffField M.nu V.scale ω) (u i) (g i) ∧
          normalizedSize (sigmaBar M) Cδ V.scale V.carrier (u i).toFun (g i) ≤ Y ω) ∧
        ∀ (y : cellIndex d n (V.scale - 2)) i, ballIncrement r (latticePt n y + (3 : ℝ) ^ n • ϑ.1)
          (latticePt n y + (3 : ℝ) ^ n • ϑ.1 + r • e')
          (fun x ↦ (u i).toFun (matVecMul (V.rot : Mat d) (x + V.centre))) =
            ENNReal.ofReal |v ω y i|) →
      ∫⁻ ω, X ω ^ p * ENNReal.ofReal (cellAvg (cellIndex d n (V.scale - 2)) fun y ↦
          vecNorm (v ω y) ^ p) ∂completedLaw M ≤
        (ENNReal.ofReal C * eLpNorm X (ENNReal.ofReal (4 * p)) (completedLaw M) *
          E.norm CX (radiusProfile Ct p γ rs) (ENNReal.ofReal (4 * p))) ^ p * x b := by
  have hroot := incrementWeights_rootMoments hd hcstar hκ
  refine ⟨hroot, incrementWeights_childMoments hd hcstar hκ, ?_⟩
  obtain ⟨J₁, HI⟩ := inc_first d hd cstar hcstar κ hκ
  obtain ⟨_, cI, -, hcI, -, HI⟩ := HI J₁ (2 * J₁ + 2) _ le_rfl le_rfl rfl
  obtain ⟨Cδ₀, cb, hCδ₀, hcb, H⟩ := increment_root_moments d hd hcstar hκ
  refine ⟨Cδ₀, cb, hCδ₀, hcb, fun Cδ hCδ cT hcT ε₀ δcnt CX hε hδ hCX
    Nstar aStar s₀ hNstar hs₀ Estar N D
    hE hN hN' hD ↦ ?_⟩
  obtain ⟨Cfr, hCfr, H⟩ := H Cδ hCδ cT hcT ε₀ δcnt CX hε hδ hCX Nstar aStar s₀ hNstar hs₀ Estar N D
    hE hN hN' hD
  refine ⟨Cfr, hCfr, fun Ct hCt ↦ ?_⟩
  obtain ⟨C, c₀, hC, hc₀, H⟩ := H Ct hCt
  refine ⟨C, min c₀ cI, hC, ⟨lt_min hc₀.1 hcI, (min_le_left _ _).trans hc₀.2⟩, fun c hc ↦ ?_⟩
  obtain ⟨g₁, hg₁, H⟩ := H c ⟨hc.1, hc.2.trans (min_le_left _ _)⟩
  obtain ⟨g₂, hg₂, -, HI⟩ := HI c hc.1 (hc.2.trans (min_le_right _ _))
  refine ⟨min g₁ g₂, ⟨lt_min hg₁.1 hg₂, (min_le_left _ _).trans hg₁.2⟩, ?_⟩
  intro γ p hp M hM hrot n r hr e e' he he'
  obtain rfl : M.gamma = γ := hM.1
  intro ϑ 𝒟 h rs res b x hx
  have hhalf : ENNReal.ofReal (1 / 2) ≤ 𝒟 ⟨n + 2, le_rfl⟩ :=
    (HI M.gamma p ⟨hp.1, hp.2.1.trans (min_le_right _ _), hp.2.2⟩ M hM hrot r n hr e e' he he'
      ϑ).1.2.2.2
  have hh : (h : ℤ) = blockLength κ M.gamma := Int.toNat_of_nonneg (by have := res.2; omega)
  refine ⟨fun i ↦ increment_isObservedFamily hd M hrot _ i ϑ hr he' hp.2.2.1 rfl hhalf
    (hx b b le_rfl le_rfl).2.2.2 fun u hu ↦ (hx u b hu le_rfl).2.2.1, ?_⟩
  have H := H ⟨hp.1, hp.2.1.trans (min_le_left _ _), hp.2.2⟩ M hM hrot h hh n res res.2 ϑ hr he'
    hhalf b
  simp only [hh] at H
  exact H (residueScale_ge_base n _ res b) (hx b b le_rfl le_rfl).2.2.2
    fun u _ hu ↦ (hx u b hu le_rfl).2.2.1

end AnomalousScaling
