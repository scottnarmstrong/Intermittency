module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import LagrangianIntermittency.Frozen.Defs.windowOf
public import LagrangianIntermittency.Invariance.Event.Defs
public import LagrangianIntermittency.Invariance.Parameters.Defs
public import SpontaneousStochasticity.Brown.Path
import LagrangianIntermittency.Invariance.Fixed.Main
import LagrangianIntermittency.Invariance.Path.Main

/-!
# Proposition 4.6: the two estimates on the event `𝒢(y)`

`sections/10-clt.tex:73-114`. The event `𝒢(y)` (`llclt1_event`) is formed with a threshold constant
`C_A` at least as large as those of `llclt2_explicit` and `llclt3_path`; since the event `Q` shrinks
as `C_A` grows, every sample of `𝒢(y)` satisfies the hypotheses of both propositions, for both
signs.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section5.Support
open AnomalousScaling SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Invariance

/-- **Proposition `p.clt` on its event.** For `γ ≤ γ₂`, `m ≥ n + 2K₀ + 8`, `C_A' ≥ C_A`, every
`ω ∈ 𝒢(y)` formed with `C_A'`, both samples `±ω` and every `x ∈ y + □̄_{n+K−1}`: `e.clt.explicit`
for `s ∈ (0, s₊]`, the bound `ϑ` for the probability of leaving `y + □_{n+K}` before `2 s₊ τ_n`, and
`e.clt.path` with `η₁`. -/
theorem llinv_exists_sample (d : ℕ) (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar) {Creg : ℝ}
    (hCreg : 0 < Creg) {Cex cex : ℝ} (hCex : 1 ≤ Cex) (hcex : 0 < cex) (hcex1 : cex ≤ 1)
    {sp : ℝ} (hsp : 0 < sp) :
    ∃ (γ₂ : ℝ) (K₀ : ℕ) (CA C₂ C₃ : ℝ), 0 < γ₂ ∧ γ₂ ≤ 1 / 32 ∧ 0 < CA ∧ 1 ≤ C₂ ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ₂ →
    ∀ M : ABKModel d, IsShellModel M γ cstar →
    ∀ n m : ℤ, n + (2 * K₀ + 8 : ℕ) ≤ m → ∀ y : Vec d,
    ∀ (CregX CAX ε₀ CA' : ℝ), CA ≤ CA' →
    ∀ ω ∈ llclt1_event hd hγ M Cex cex CregX CAX ε₀ Creg CA' sp m n y,
    ∀ ω' ∈ ({ω, ShellField.negateSequence ω} : Set (ℤ → ShellField d)),
    ∀ x ∈ closure (cube y (n + ltpar_K γ (m - n) - 1)),
      (∀ s ∈ Set.Ioc (0 : ℝ) sp, ∀ ψ : Vec d → ℝ, (∀ v, |ψ v| ≤ 1) →
        (∀ v v', |ψ v - ψ v'| ≤ Book.Ch02.vecNorm (v - v')) →
        |(∫ w, Set.indicator
              {w : ContinuousPath (Vec d) | (((s * diffusiveTime M n).toNNReal : ℝ≥0) : ℝ≥0∞) <
                ContinuousPath.exitTime (cube y (n + ltpar_K γ (m - n))) w}
              (fun w ↦ ψ ((3 : ℝ) ^ (-n) • (w (s * diffusiveTime M n).toNNReal - x))) w
              ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω' x).toMeasure) -
            ∫ v, ψ (Real.sqrt (2 * s) • v) ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)| ≤
          ltpar_eta0 C₂ cex sp γ (ltpar_K γ (m - n)) s) ∧
      (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω' x).toMeasure
          {w | ContinuousPath.exitTime (cube y (n + ltpar_K γ (m - n))) w ≤
            ENNReal.ofReal (2 * sp * diffusiveTime M n)} ≤
        ENNReal.ofReal (ltpar_theta cex (ltpar_k0 sp) (ltpar_K γ (m - n))) ∧
      ∀ Ψ : C(Set.Icc (0 : ℝ) sp, Vec d) → ℝ, (∀ φ, |Ψ φ| ≤ 1) →
        (∀ φ φ', |Ψ φ - Ψ φ'| ≤ ⨆ s, Book.Ch02.vecNorm (φ s - φ' s)) →
        |(∫ w, Ψ (windowOf 0 sp (diffusiveTime M n) fun t ↦ (3 : ℝ) ^ (-n) • (w t - x))
              ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω' x).toMeasure) -
            ∫ w, Ψ (windowOf 0 sp 1 fun t ↦ w t)
              ∂(Brown.brownianPathLaw (d := d) ⟨1, one_pos⟩ 0).toMeasure| ≤
          ltpar_eta1 C₃ cex sp γ (ltpar_K γ (m - n)) := by
  obtain ⟨γa, Ka, CA₂, C₂, hγa, hγa32, -, hCA₂, hC₂, hfix⟩ :=
    llclt2_explicit d hd hcstar hCreg hCex hcex hcex1 hsp
  obtain ⟨γb, Kb, CA₃, C₃, hγb, -, -, hCA₃, -, hpath⟩ :=
    llclt3_path d hd hcstar hCreg hCex hcex hcex1 hsp
  refine ⟨min γa γb, max Ka Kb, max CA₂ CA₃, C₂, C₃, lt_min hγa hγb,
    (min_le_left _ _).trans hγa32, lt_max_of_lt_left hCA₂, hC₂, ?_⟩
  intro γ hγ hγ₂ M hM n m hnm y CregX CAX ε₀ CA' hCA' ω hω ω' hω' x hx
  obtain ⟨hsign, hexit, hcells₁, hcells₂⟩ := hω
  obtain ⟨hreg, hQ⟩ := hsign ω' hω'
  obtain ⟨hgood, -⟩ := hQ 0 zero_le_one
  have hQ' : ∀ CA : ℝ, 0 < CA → CA ≤ CA' → ∀ j : ℕ, j ≤ 1 →
      (⟨ω', hgood⟩ : Cutoff.CutoffSample d) ∈
        qEvent M Creg CA (n + ltpar_K γ (m - n) + j) y (γ ^ (1 / 3 : ℝ)) := by
    intro CA hCA hle j hj
    obtain ⟨_, h⟩ := hQ j hj
    exact qEvent_antitone_const M Creg hCA hle _ _ (Real.rpow_nonneg hγ.1.le _) h
  have hexit' := fun j hj ↦ (hexit j hj).2 ω' hω'
  have hcells₁' := fun z hz ↦ And.intro (hcells₁ z hz).1 ((hcells₁ z hz).2 ω' hω')
  have hcells₂' := fun z hz ↦ And.intro (hcells₂ z hz).1 ((hcells₂ z hz).2 ω' hω')
  have e0 : n + ltpar_K γ (m - n) + ((0 : ℕ) : ℤ) = n + ltpar_K γ (m - n) := by simp
  have h2 := hfix γ hγ (hγ₂.trans (min_le_left _ _)) M hM n m (by omega) y ⟨ω', hgood⟩ hreg
    (fun l z ↦ exitThreshold M CregX CAX ε₀ l z ω) 0 zero_le_one
    (hQ' CA₂ hCA₂ ((le_max_left _ _).trans hCA') 0 zero_le_one) (hexit 0 zero_le_one).1
    (hexit' 0 zero_le_one)
    (fun z hz1 hz2 ↦ hcells₁' z (llclt1_centers_mono y
      (M := n + ltpar_K γ (m - n) + ((0 : ℕ) : ℤ)) (by omega) _ ⟨hz1, hz2⟩))
    x (by rwa [e0])
  rw [e0] at h2
  have h3 := hpath γ hγ (hγ₂.trans (min_le_right _ _)) M hM n m (by omega) y ⟨ω', hgood⟩ hreg
    (fun l z ↦ exitThreshold M CregX CAX ε₀ l z ω)
    (hQ' CA₃ hCA₃ ((le_max_right _ _).trans hCA'))
    (fun j hj ↦ (hexit j hj).1) hexit' hcells₁' hcells₂' x hx
  exact ⟨h2.1, h2.2, h3⟩

end LagrangianIntermittency.Invariance
