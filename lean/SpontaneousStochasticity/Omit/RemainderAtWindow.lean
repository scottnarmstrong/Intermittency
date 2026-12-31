module

public import SpontaneousStochasticity.Omit.LocalRemainder
import SpontaneousStochasticity.Omit.LocalPairWindow
import SpontaneousStochasticity.Omit.PatchObservables
import SpontaneousStochasticity.Resolvent.Killed.Variational
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # The expected signed remainder using the large-cube equations -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Pairing PairingScaling
open Interfaces.Compare Interfaces.Energy Algsuperdiff.Section4.Support
open scoped ENNReal

/-- Aggregate one signed pairing order. The small energy and load
bounds are used for the first factor, and the second factor needs
only a uniform order-eight bound on the patches. -/
theorem exists_omission_remainder_at_window (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar)
    (Creg : ℝ) (hreg : Interfaces.Common.isCutoffPairingRegularityConstant d cstar Creg) :
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < C ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → Creg * Real.sqrt γ ≤ 1 →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (m k : ℤ), 0 ≤ k →
        let σ : ℝ := effectiveDiffusivity P hP m ν
        let β := Creg * Real.sqrt γ
        let n := m + k
        let Q := openCube (0 : Vec d) ((3 : ℝ) ^ (n + 2))
        let I := openCube (0 : Vec d) ((3 : ℝ) ^ (n + 1))
        let U := openCube (0 : Vec d) ((3 : ℝ) ^ n)
        let z := fun l : Fin d → ℤ => (3 : ℝ) ^ (m - 1) • fun i => (l i : ℝ)
        let V := fun l => openCube (z l) ((3 : ℝ) ^ (m + 2))
        let A := fun ω x => ν.1 • (1 : Mat d) + Blocks.retainedShellSum m ∅ ∅ ω x
        ∀ (adjoint : Bool) (χ : Vec d → ℝ) (T : Finset (Fin d → ℤ))
          (φ : (Fin d → ℤ) → Vec d → ℝ) (Bφ B D₀ M₀ N₀ : ℝ),
          0 ≤ Bφ → 0 ≤ B → 0 ≤ D₀ → 0 ≤ M₀ → 0 ≤ N₀ →
          tsupport χ ⊆ U → (∀ x, χ x = ∑ l ∈ T, φ l x) →
          (T.card : ℝ) ≤ (7 : ℝ) ^ d * (((3 : ℝ) ^ k) ^ d) →
          (∀ l ∈ T, ContDiff ℝ 1 (φ l) ∧ HasCompactSupport (φ l) ∧
            tsupport (φ l) ⊆ openCube (z l) ((3 : ℝ) ^ m) ∧
            pairingTestSize m (φ l) ≤ ENNReal.ofReal Bφ ∧ V l ⊆ I) →
        ∀ (g h : ShellSequence d → Vec d → Vec d),
          Measurable (Function.uncurry g) → Measurable (Function.uncurry h) →
        ∀ (M N D : ShellSequence d → ℝ) (Y : (Fin d → ℤ) → ShellSequence d → ℝ),
          MemLp M 2 P.toMeasure → eLpNorm M 2 P.toMeasure ≤ ENNReal.ofReal M₀ →
          MemLp N 8 P.toMeasure → eLpNorm N 8 P.toMeasure ≤ ENNReal.ofReal N₀ →
          MemLp D 2 P.toMeasure → eLpNorm D 2 P.toMeasure ≤ ENNReal.ofReal D₀ →
          (∀ l ∈ T, MemLp (Y l) 8 P.toMeasure ∧ eLpNorm (Y l) 8 P.toMeasure ≤ ENNReal.ofReal B) →
          (∀ᵐ ω ∂P.toMeasure, blockNormalizedEnergy ν σ I (g ω) ≤ D ω ∧
            (∀ l ∈ T, blockNormalizedEnergy ν σ (V l) (h ω) ≤ Y l ω) ∧
            ∃ (u v : H1Function Q) (F G : Vec d → Vec d),
              u.grad =ᵐ[volume.restrict Q] g ω ∧ v.grad =ᵐ[volume.restrict Q] h ω ∧
              IsDivFormWeakSolutionOn (fun x => comparisonOrient adjoint (A ω x)) Q u F ∧
              IsDivFormWeakSolutionOn (fun x => comparisonOrient (!adjoint) (A ω x)) Q v G ∧
              ContinuousOn F (closure Q) ∧ ContinuousOn G (closure Q) ∧
              ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((1 - β) * ((n + 2 : ℤ) : ℝ))) *
                pairingHolderSeminormOn Q (1 - β) (HilbertVec.ofVec ∘ F) ≤ ENNReal.ofReal (M ω) ∧
              ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((1 - β) * ((n + 2 : ℤ) : ℝ))) *
                pairingHolderSeminormOn Q (1 - β) (HilbertVec.ofVec ∘ G) ≤ ENNReal.ofReal (N ω)) →
          let f := fun ω => ν.1 * volumeAverage U (fun x => χ x * vecDot (g ω x) (h ω x))
          Integrable f P.toMeasure ∧ ENNReal.ofReal |∫ ω, f ω ∂P.toMeasure| ≤
            ENNReal.ofReal (C * Bφ * σ * (B + N₀) * (D₀ + M₀)) * localPairingFourthMoment hP Creg m ν := by
  obtain ⟨γ₀, C, hg, hg32, hC, H⟩ := exists_omission_local_remainder d cstar hcstar Creg hreg
  refine ⟨γ₀, C, hg, hg32, hC, ?_⟩
  intro γ hγ hsmall hβ P hP ν m k hk σ β n Q I U z V A adjoint χ T φ Bφ B D₀ M₀ N₀ hBφ hB hD₀ hM₀ hN₀
    hχ hsum hcard hφ g h hg' hh M N D Y hM hMn hN hNn hD hDn hY hp
  let Y' := fun l ω => |Y l ω| + |N ω|
  have hYn (l : Fin d → ℤ) (hl : l ∈ T) : AEStronglyMeasurable (Y' l) P.toMeasure ∧
      eLpNorm (Y' l) 8 P.toMeasure ≤ ENNReal.ofReal (B + N₀) := by
    have H := hY l hl
    have h₁ : MemLp (fun ω => |Y l ω|) 8 P.toMeasure := H.1.abs
    have h₂ : MemLp (fun ω => |N ω|) 8 P.toMeasure := hN.abs
    refine ⟨(h₁.add h₂).aestronglyMeasurable, ?_⟩
    have h₁n : eLpNorm (fun ω => |Y l ω|) 8 P.toMeasure = eLpNorm (Y l) 8 P.toMeasure := by
      simpa only [Real.norm_eq_abs] using eLpNorm_norm (Y l) H.1.aestronglyMeasurable
    have h₂n : eLpNorm (fun ω => |N ω|) 8 P.toMeasure = eLpNorm N 8 P.toMeasure := by
      simpa only [Real.norm_eq_abs] using eLpNorm_norm N hN.aestronglyMeasurable
    refine (eLpNorm_add_le (f := fun ω => |Y l ω|) (g := fun ω => |N ω|) (by norm_num)).trans ?_
    rw [h₁n, h₂n, ENNReal.ofReal_add hB hN₀]
    exact add_le_add H.2 hNn
  have hσ : 0 < σ := (effectiveDiffusivity P hP m ν).2
  have hDn' : eLpNorm (fun ω => blockNormalizedEnergy ν σ I (g ω)) 2 P.toMeasure ≤ ENNReal.ofReal D₀ := by
    let : IsFiniteMeasure (volume.restrict I) := isFiniteMeasure_restrict.mpr
      ((Classical.volume_openCube_side _ (by positivity)).trans_ne ENNReal.ofReal_ne_top)
    refine (eLpNorm_mono_ae_real (omission_patch_energy_measurable I ν.1 σ hg').aestronglyMeasurable
      ?_).trans hDn
    filter_upwards [hp] with ω hω
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg _ _))]
    exact hω.1
  refine H γ hγ hsmall P hP ν m k adjoint χ T φ Bφ (B + N₀) D₀ M₀ hBφ (add_nonneg hB hN₀) hD₀ hM₀
    hχ hsum hcard hφ g h hg' hh M Y' hM hMn hYn hDn' ?_
  have hIo := (Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ (n + 1))).isOpen
  have hIQ : closure I ⊆ Q := omission_closure_openCube_subset 0 (by positivity)
    (zpow_lt_zpow_right₀ (by norm_num) (show n + 1 < n + 2 by omega))
  filter_upwards [hp] with ω ⟨_, hYω, u, v, F, G, hu, hv, huF, hvG, hFc, hGc, hFn, hGn⟩
  obtain ⟨uI, vI, huI, hvI, huF', hvG', Hloc⟩ :=
    omission_local_pair_window (ν := ν.1) hIo hIQ hσ hβ m (n + 2) (by dsimp only [n]; omega)
      huF hvG hu hv hFc hGc hFn hGn
  refine ⟨uI, vI, F, G, huI, hvI, huF', hvG', fun l hl => ?_⟩
  obtain ⟨hFv, hGv, hFvC, hGvC, hFvN, hGvN⟩ := Hloc (V l) (hφ l hl).2.2.2.2
  refine ⟨hFv, hGv, hFvC, hGvC, hFvN, hGvN.trans ?_⟩
  have hY₀ : 0 ≤ |Y l ω| := abs_nonneg _
  have hNabs : 0 ≤ |N ω| := abs_nonneg _
  change _ ≤ ENNReal.ofReal (abs (abs (Y l ω) + abs (N ω)))
  rw [abs_of_nonneg (add_nonneg hY₀ hNabs), ENNReal.ofReal_add hY₀ hNabs]
  exact add_le_add (ENNReal.ofReal_le_ofReal ((hYω l hl).trans (le_abs_self _))) le_rfl

end SpontaneousStochasticity.Omit
