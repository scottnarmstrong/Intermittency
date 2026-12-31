module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.height
public import MatrixChaos.Frozen.Defs.bK
import IntermittentField.Corollaries.Moments.FuseAvg
import IntermittentField.Corollaries.Moments.FusePair
import IntermittentField.Corollaries.Moments.Fuse3
import IntermittentField.Corollaries.Moments.Tree
import AnomalousScaling.Prelim.Pullback.Measurable
import MatrixChaos.Frozen.bHat_eq
import MatrixChaos.Frozen.exists_isSlBrownian
import IntermittentField.Frozen.tendsto_cells_separated

/-! # Proof of `IntermittentField.tendsto_moments_fusion`

Corollary 3.8(a), fusion, at `ν > 0` (`sections/06-genealogy.tex:131`): the functions `|x.1.1 e|^p |x.2.1 e|^q`,
`|x.1.1 e|^p`, `|x.2.1 e|^q` are continuous of polynomial growth, so by the last assertion of Corollary 3.7(c) their
cell averages converge to the expectations of the limit `(X₂X₁, X₂'X₁)`, which the three-mark tree computes:
`exp(λ₁A_d(a+b) + (λ₂-λ₁)(A_d(a)+A_d(b)))`; the ratio is `exp(λ₁(A_d(p+q)-A_d(p)-A_d(q))) = e^{bpqλ₁}`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

open IntermittentField.Corollaries.Moments

noncomputable section

theorem tendsto_moments_fusion (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R α : ℝ) (hα : 0 < α ∧ α < 1 / 2)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n₁ n₂ : ℕ → ℤ)
    (hn : ∀ N, n₂ N < n₁ N ∧ n₁ N ≤ m N - 2)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n₂ N + 2) ≤ R) (lam₁ lam₂ : ℝ)
    (hlam : 0 ≤ lam₁ ∧ lam₁ < lam₂)
    (hlim₁ : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n₁ N)) atTop (𝓝 lam₁))
    (hlim₂ : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n₂ N)) atTop (𝓝 lam₂))
    (e : Vec d) (he : Book.Ch02.vecNorm e = 1) (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    haveI : NeZero d := ⟨by omega⟩
    let Pairs : ℕ → (Fin d → ℤ) → Set ((Fin d → ℤ) × (Fin d → ℤ)) := fun N p ↦
      {c | c.1 - (3 : ℤ) ^ (n₁ N - n₂ N).toNat • p ∈ cellIndex d (n₂ N) (n₁ N) ∧
        c.2 - (3 : ℤ) ^ (n₁ N - n₂ N).toNat • p ∈ cellIndex d (n₂ N) (n₁ N) ∧
        α * (3 : ℝ) ^ n₁ N ≤ ‖latticePt (n₂ N) c.1 - latticePt (n₂ N) c.2‖}
    let b : ℕ → (Fin d → ℤ) → (ℤ → ShellField d) → ℝ := fun N y ω ↦
      Book.Ch02.vecNorm (matVecMul (cubeMatrix (M N).nu_pos (m N) 0
        (cube (latticePt (n₂ N) y) (n₂ N)) ω) e)
    let E : ℕ → ((Fin d → ℤ) × (Fin d → ℤ) → (ℤ → ShellField d) → ℝ) → ℝ≥0∞ := fun N f ↦
      ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (n₁ N) (m N - 2)) fun p ↦
        (∑ᶠ c : Pairs N p, f c ω) / Nat.card (Pairs N p)) ∂(M N).P.toMeasure
    Tendsto (fun N ↦ E N (fun c ω ↦ b N c.1 ω ^ p * b N c.2 ω ^ q) /
        (E N (fun c ω ↦ b N c.1 ω ^ p) * E N (fun c ω ↦ b N c.2 ω ^ q))) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (MatrixChaos.bK d 1 * p * q * lam₁)))) := by
  have : NeZero d := ⟨by omega⟩
  intro Pairs b E
  obtain ⟨Ω₀, _, P₀, G₀, hP₀, hG₀⟩ := MatrixChaos.exists_isSlBrownian (d := d) hd
    (σS2 := 1 / 2) (σΩ2 := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨Ω₁, _, P₁, hP₁, Xl, hind, h0, h1, h2, hmom⟩ :=
    exists_sepFamily hd hG₀ (l₁ := lam₁) (l₂ := lam₂) ⟨hlam.1, hlam.2.le⟩
  have H := IntermittentField.tendsto_cells_separated d hd cstar hcstar R α hα γ hγ hγ0 M hM hRot m n₁ n₂ hn hϱ
      lam₁ lam₂ hlam hlim₁ hlim₂
  dsimp only at H
  obtain ⟨-, -, H3⟩ := H Ω₀ P₀ G₀ hG₀ Ω₁ P₁ Xl hind h0 h1 h2
  have hfin (N : ℕ) (x : Fin d → ℤ) : (Pairs N x).Finite := by
    refine ((finite_cellIndex d (n₂ N) (n₁ N)).prod (finite_cellIndex d (n₂ N) (n₁ N))).image
      (fun z ↦ (z.1 + (3 : ℤ) ^ (n₁ N - n₂ N).toNat • x, z.2 + (3 : ℤ) ^ (n₁ N - n₂ N).toNat • x))
      |>.subset ?_
    rintro c ⟨h1, h2, -⟩
    exact ⟨(c.1 - (3 : ℤ) ^ (n₁ N - n₂ N).toNat • x, c.2 - (3 : ℤ) ^ (n₁ N - n₂ N).toNat • x),
      ⟨h1, h2⟩, by simp⟩
  let X : ℕ → (Fin d → ℤ) × (Fin d → ℤ) → (ℤ → ShellField d) → (Mat d × Mat d) × (Mat d × Mat d) :=
    fun N c ω ↦
      ((cubeMatrix (M N).nu_pos (m N) 0 (cube (latticePt (n₂ N) c.1) (n₂ N)) ω,
          energyTensor (M N) (m N) (cube (latticePt (n₂ N) c.1) (n₂ N)) ω),
        (cubeMatrix (M N).nu_pos (m N) 0 (cube (latticePt (n₂ N) c.2) (n₂ N)) ω,
          energyTensor (M N) (m N) (cube (latticePt (n₂ N) c.2) (n₂ N)) ω))
  let Y : Ω₁ → (Mat d × Mat d) × (Mat d × Mat d) := fun ω ↦
    ((Xl 1 ω * Xl 0 ω, Real.exp (-lam₂) • ((Xl 1 ω * Xl 0 ω).transpose * (Xl 1 ω * Xl 0 ω))),
      (Xl 2 ω * Xl 0 ω, Real.exp (-lam₂) • ((Xl 2 ω * Xl 0 ω).transpose * (Xl 2 ω * Xl 0 ω))))
  have key (r : Fin 2 → ℝ) (hr : ∀ i, 0 ≤ r i) :
      Tendsto (fun N ↦ E N fun c ω ↦ pairMom e r (X N c ω)) atTop
        (𝓝 (ENNReal.ofReal (∫ ω, pairMom e r (Y ω) ∂P₁))) := by
    obtain ⟨hI, -, hT⟩ := H3 (pairMom e r) (continuous_pairMom e hr) (pairMom_growth e hr)
    exact tendsto_lintegral_cellAvg (fun N ↦ (M N).P.toMeasure)
      (fun N ↦ cellIndex d (n₁ N) (m N - 2)) Pairs (fun N ↦ finite_cellIndex d _ _) hfin
      (fun N c ω ↦ pairMom e r (X N c ω)) (fun N c ω ↦ pairMom_nonneg e r _)
      (hI.mono fun N hN p hp c hc ↦ hN p hp c hc) hT
  have hval (r : Fin 2 → ℝ) : ∫ ω, pairMom e r (Y ω) ∂P₁ = Real.exp (lam₁ * growthExponent d (r 0 + r 1) +
      (lam₂ - lam₁) * (growthExponent d (r 0) + growthExponent d (r 1))) := by
    have : ∀ ω, pairMom e r (Y ω) = Book.Ch02.vecNorm (matVecMul (Xl 1 ω * Xl 0 ω) e) ^ r 0 *
        Book.Ch02.vecNorm (matVecMul (Xl 2 ω * Xl 0 ω) e) ^ r 1 := fun ω ↦ pairMom_eq e r (Y ω)
    simp only [this]
    exact hmom e he _ _
  have hlimF (a a' : ℝ) (ha : 0 ≤ a) (ha' : 0 ≤ a')
      (f : ℕ → (Fin d → ℤ) × (Fin d → ℤ) → (ℤ → ShellField d) → ℝ)
      (hf : ∀ N c ω, f N c ω = pairMom e ![a, a'] (X N c ω)) :
      Tendsto (fun N ↦ E N (f N)) atTop (𝓝 (ENNReal.ofReal (Real.exp (lam₁ * growthExponent d (a + a') +
        (lam₂ - lam₁) * (growthExponent d a + growthExponent d a'))))) := by
    have := key ![a, a'] (by intro i; fin_cases i <;> simp [ha, ha'])
    rw [hval] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
    refine this.congr fun N ↦ ?_
    have : (fun c ω ↦ pairMom e ![a, a'] (X N c ω)) = f N :=
      funext fun c ↦ funext fun ω ↦ (hf N c ω).symm
    rw [this]
  have hA := hlimF p q hp hq (fun N c ω ↦ b N c.1 ω ^ p * b N c.2 ω ^ q)
    (fun N c ω ↦ by simp [pairMom_eq, b, X])
  have hB := hlimF p 0 hp le_rfl (fun N c ω ↦ b N c.1 ω ^ p) (fun N c ω ↦ by simp [pairMom_eq, b, X])
  have hC := hlimF 0 q le_rfl hq (fun N c ω ↦ b N c.2 ω ^ q) (fun N c ω ↦ by simp [pairMom_eq, b, X])
  have hne (x : ℝ) : ENNReal.ofReal (Real.exp x) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hdiv := ENNReal.Tendsto.div hA (Or.inl (hne _))
    (ENNReal.Tendsto.mul hB (Or.inl (hne _)) hC (Or.inl (hne _)))
    (Or.inl (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
  convert hdiv using 2
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_div_of_pos
    (mul_pos (Real.exp_pos _) (Real.exp_pos _)), ← Real.exp_add, ← Real.exp_sub, bK_one hd]
  congr 2
  simp only [growthExponent]
  field_simp
  ring

end

end IntermittentField.Provider
