module

public import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.Defects
public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import AnomalousScaling.TwoLevel.Defs.Skew
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.Descent
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.Gap
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.OneBlock
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.TwoLevel.ChainB.ShellBounds

/-! # The block factor, for fixed fields

Step 5d(vi) of Section 11 (`sections/12-order.tex:214–218`) for deterministic fields: the
inner estimate is continued across the separating scales, where the full field
solves the equation, and the excess is absorbed by the weight `K`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open DivergenceFormProcess.Decay
open AnomalousScaling AnomalousScaling.TwoLevel

namespace QuenchedIntermittency.OrderBlock

private theorem rate_bounds {A τ m βo C₅ β e S : ℝ} (hA : 0 ≤ A) (hτ : 0 ≤ τ) (hm : 0 ≤ m)
    (hβo : 0 ≤ βo) (hAτ : A + τ ≤ 1) (hm₁ : m ≤ 1) (hβo₁ : βo ≤ 1) (hC : 1 ≤ C₅) (hβ : 0 ≤ β)
    (hβ₁ : C₅ * β ≤ 1) (he : 0 ≤ e ∧ e ≤ S) (hS : S ≤ 1) :
    0 ≤ A + τ + m + βo + C₅ * (e * β) + S ∧ A + τ + m + βo + C₅ * (e * β) + S ≤ 5 := by
  have h₀ : 0 ≤ C₅ * (e * β) := mul_nonneg (by linarith only [hC]) (mul_nonneg he.1 hβ)
  have h₁ := mul_le_mul_of_nonneg_left hβ₁ he.1
  constructor <;> linarith only [hA, hτ, hm, hβo, hAτ, hm₁, hβo₁, he.1, he.2, hS, h₀, h₁]

/-- **One block.** The first bound of `(e.ord5.block)` for deterministic fields. The depth of
the inner cube is `N`; the gap `g`, the weight `K` and the constant `C₇` do not depend on it. -/
theorem exists_block_step (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ (g : ℕ) (ε K C₇ : ℝ), 1 ≤ g ∧ 0 < ε ∧ ε ≤ 1 ∧ 1 ≤ K ∧ 1 ≤ C₇ ∧
      ∀ N : ℕ, ∃ C₅ : ℝ, 1 ≤ C₅ ∧
      ∀ (x : Vec d) (c v l M : ℤ), v = c + g → l = v + N → l + 2 ≤ M →
      ∀ (a : CoeffField d) (F Fa Fb Fo : Vec d → Mat d),
      (∀ i j, ContDiff ℝ 2 fun y ↦ F y i j) → (∀ i j, ContDiff ℝ 2 fun y ↦ Fa y i j) →
      (∀ i j, ContDiff ℝ 2 fun y ↦ Fb y i j) → (∀ i j, ContDiff ℝ 2 fun y ↦ Fo y i j) →
      (∀ y, matTranspose (F y) = -F y) → (∀ y, F y = Fa y + Fb y + Fo y) →
      IsUniformlyElliptic (cube x l) a → IsUniformlyElliptic (cube x M) (fun y ↦ a y + F y) →
      ∀ ν : ℝ, 0 < ν → (∀ᵐ p ∂volume.restrict (cube x l), symmPart (a p) = ν • (1 : Mat d)) →
      (∀ᵐ p ∂volume.restrict (cube x (l + 2)), symmPart (a p + F p) = ν • (1 : Mat d)) →
      ∀ (σ : ℝ) (s : ℤ → ℝ) (H : ℤ → Mat d), 0 < σ → (∀ r, 0 < s r) → s (l + 2) ≤ 2 * s l →
      (∀ r, matTranspose (H r) = -H r) →
      let e (r : ℤ) := homogErrorS (1 / 64) 1 x r (fun y ↦ a y + F y - H r) (s r)
      let Sa := ∑ r ∈ Finset.Icc v l, homogErrorS (1 / 64) 1 x r a σ
      let Ss := ∑ r ∈ Finset.Icc c v, e r
      e l ≤ 1 → e (l + 2) ≤ 1 → Sa ≤ ε → Ss ≤ ε →
      ∀ β βo : ℝ, 0 ≤ β → 0 ≤ βo → C₅ * β ≤ 1 → βo ≤ 1 →
      (∀ y ∈ cube x l, vecNorm (skewFieldDiv F y) ≤ σ * β * (3 : ℝ) ^ (-l)) →
      (∀ y ∈ cube x l, ∀ z ∈ cube x l, vecNorm (skewFieldDiv F y - skewFieldDiv F z) ≤
        σ * β * (3 : ℝ) ^ (-(2 * l)) * vecNorm (y - z)) →
      (∀ y ∈ cube x l, vecNorm (skewFieldDiv Fo y) ≤ σ * βo * (3 : ℝ) ^ (-l)) →
      ∀ ψa ψb : Fin d → H10Function (cube x l),
      (∀ i, IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube x l) (ψa i).toH1Function
        (fun y ↦ σ⁻¹ • matVecMul (Fa y) (basisVec i))) →
      (∀ i, IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube x l) (ψb i).toH1Function
        (fun y ↦ σ⁻¹ • matVecMul (Fb y) (basisVec i))) →
      ∀ T : Mat d, 1 ≤ matrixOperatorNorm (1 + T) → matrixOperatorNorm T ≤ 1 →
      let A := activeDefect x v T fun i ↦ (ψa i).toH1Function.toFun
      let τ := bufferDefect x v fun i ↦ (ψb i).toH1Function.toFun
      let m := innerOscillation x l (fun i ↦ (ψa i).toH1Function.toFun)
        fun i ↦ (ψb i).toH1Function.toFun
      A + τ ≤ 1 → m ≤ 1 →
      ∀ u : H1Function (cube x M),
      IsDivFormWeakSolutionOn (fun y ↦ a y + F y) (cube x M) u 0 →
      cubeFit K x c u.toFun ≤ matrixOperatorNorm (1 + T) *
        Real.exp (C₇ * (A + τ + m + βo + C₅ * (homogErrorS (1 / 64) 1 x l a σ * β) + Sa + Ss)) *
          cubeFit K x (l + 2) u.toFun := by
  obtain ⟨ε₁, C, hε₁, hε₁', hC, hinner⟩ := exists_block_inner d hd
  obtain ⟨k, ε₂, D, hε₂, hε₂', hD, hdesc⟩ := exists_centred_descent d
  obtain ⟨g, K, C₇, hgk, hK, hC₇, hgap⟩ := exists_gap_constants hC hD k
  refine ⟨g, min ε₁ ε₂, K, C₇, by omega, lt_min hε₁ hε₂, (min_le_left _ _).trans hε₁', hK, hC₇, ?_⟩
  intro N
  obtain ⟨C₅, hC₅, hinner⟩ := hinner N
  refine ⟨C₅, hC₅, ?_⟩
  intro x c v l M hv hl hM a F Fa Fb Fo hF hFa hFb hFo hsk hsum ha haF ν hν has hasF σ s H hσ hs hss
    hH e Sa Ss hel hel' hSa hSs β βo hβ hβo hβ₁ hβo₁ hb hbL hbo ψa ψb hψa hψb T hT hT₁ A τ m
    hAτ hm u hu
  have hsub : cube x (l + 2) ⊆ cube x M := compare_cube_mono x hM
  have hopen := (cube_isDomain x (l + 2)).1
  have h₁ := hinner x l v hl a F Fa Fb Fo hF hFa hFb hFo hsk hsum ha
    (compare_isUniformlyElliptic_mono haF hsub) ν hν has hasF σ (s l) (s (l + 2)) hσ (hs _) (hs _)
    hss (H l) (H (l + 2)) (hH _) (hH _) hel hel' (hSa.trans (min_le_left _ _)) β βo hβ hβo hβ₁ hβo₁
    hb hbL hbo ψa ψb hψa hψb T hm (u.restrict hopen hsub)
    (isDivFormWeakSolutionOn_restrict hopen hsub hu)
  change vecNorm (cubeSlope x v u.toFun - matVecMul (1 + T) (cubeSlope x (l + 2) u.toFun)) +
      cubeExcess x v u.toFun ≤ C * (cubeExcess x (l + 2) u.toFun + (A + τ + m + βo +
        C₅ * (homogErrorS (1 / 64) 1 x l a σ * β) + Sa) * cubeFit 1 x (l + 2) u.toFun) at h₁
  have hSs₀ : 0 ≤ Ss := Finset.sum_nonneg fun r _ ↦ homogErrorS_nonneg (by norm_num) ..
  have hR := rate_bounds (activeDefect_nonneg _ _ _ _) (bufferDefect_nonneg _ _ _)
    (innerOscillation_nonneg _ _ _ _) hβo hAτ hm hβo₁ hC₅ hβ hβ₁
    (homogErrorS_le_sum_Icc x a σ (show v ≤ l by omega)) (hSa.trans ((min_le_left _ _).trans hε₁'))
  have hcv : ((v : ℝ) - c) / 4 = (g : ℝ) / 4 := by rw [hv]; push_cast; ring
  have hd := hdesc x c v M (by omega) (by omega) (fun y ↦ a y + F y) haF s
    (fun r _ ↦ hs r) H (fun r _ ↦ hH r) u hu (hSs.trans (min_le_right _ _))
  simp only [cubeFit, one_mul, hcv] at hd h₁
  exact hgap d _ _ _ _ Ss _ _ _ T (cubeExcess_nonneg _ _ _) (cubeExcess_nonneg _ _ _) hR.1 hR.2
    hSs₀ hT hT₁ h₁ hd

end QuenchedIntermittency.OrderBlock
