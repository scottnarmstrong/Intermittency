module

public import SpontaneousStochasticity.Interfaces.Energy
public import SpontaneousStochasticity.Grad.BoundedSolve
import SpontaneousStochasticity.Energy.TopMoments
import SpontaneousStochasticity.Energy.DepthHolder
import SpontaneousStochasticity.Energy.Admissible.DepthMoments
import all SpontaneousStochasticity.Energy.FullBlock
import SpontaneousStochasticity.Composite.BlockReflection
import SpontaneousStochasticity.Composite.BlockClass

/-! # Energy bounds for the restored cutoff at all intermediate scales -/

public section

namespace SpontaneousStochasticity.Energy

open Homogenization MeasureTheory Algsuperdiff.Section4.Support
open Interfaces.Energy Blocks Grad
open scoped ENNReal Matrix.Norms.Elementwise

/-- The order-64 energy bound for the restored and sign-reversed full cutoffs,
including both adjoints, using the local depth at the supplied admissible constant. -/
theorem block_full_energy_of_admissible
    (d : ℕ) [NeZero d] (cstar Creg : ℝ) (hcstar : 0 < cstar)
    (hreg : Interfaces.Common.isCutoffPairingRegularityConstant d cstar Creg) :
    ∃ γ₀ K : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < K ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h0 : ℤ),
      IsActiveEnergyBlock γ cstar ν 1 m c1 h0 →
      let h := blockWidth c1 γ
      let σ : ℝ := effectiveDiffusivity P hP m ν
      ∀ flip : Bool,
      let I := if flip then Finset.Ioc m (m + h0) else ∅
      let a := fun ω => ν.1 • (1 : Mat d) + retainedShellSum (m + h) ∅ I ω 0
      ∀ e : Vec d, ‖HilbertVec.ofVec e‖ = 1 →
      ∀ (z : Vec d) (r : ℝ), (m : ℝ) ≤ r → r ≤ ((m + h : ℤ) : ℝ) →
      ∀ F Ft : ShellGradientL2 P,
        IsShellStationaryGradient P a e F →
        IsShellStationaryGradient P (fun ω => (a ω).transpose) e Ft →
        let Q := openCube z ((3 : ℝ) ^ r)
        let D (W : ShellGradientL2 P) ω := blockNormalizedEnergy ν.1 σ Q
          (blockGradientRealization e W ω)
        MemLp (D F) 64 P.toMeasure ∧ MemLp (D Ft) 64 P.toMeasure ∧
          eLpNorm (D F) 64 P.toMeasure + eLpNorm (D Ft) 64 P.toMeasure ≤ ENNReal.ofReal K := by
  obtain ⟨gT, KT, hgT, hgT32, hKT, Htop⟩ := block_top_energy d cstar hcstar
  obtain ⟨CA, gD, B, hCr, hCrA, _, hgD, _, hB, Hdepth⟩ :=
    block_top_depth_moment_of_admissible d cstar Creg hreg
  have hCA : 0 ≤ CA := (zero_le_one.trans hCr).trans hCrA
  let A := (3 : ℝ) ^ ((d : ℝ) / 2) * (Creg * (3 : ℝ) ^ CA)
  let K := A * (B ^ (1 / 128 : ℝ) * KT)
  have hK : 0 < K := by
    dsimp only [K, A]
    exact mul_pos
      (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (mul_pos (zero_lt_one.trans_le hCr)
        (Real.rpow_pos_of_pos (by norm_num) _)))
      (mul_pos (Real.rpow_pos_of_pos hB _) hKT)
  refine ⟨min gT gD, K + K, lt_min hgT hgD, (min_le_left _ _).trans hgT32,
    add_pos hK hK, ?_⟩
  intro γ hγ hsmall P hP ν m c1 h0 hact h σ flip I a e he z r hrm hrj F Ft hF hFt Q D
  let j := m + h
  let κ := fun (ω : ShellSequence d) (x : Vec d) => retainedShellSum j ∅ I ω x
  have hκ : κ ∈ blockSkewChoices d m h h0 := by
    cases flip
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hκclass : IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ j) := by
    obtain ⟨_, _, _, _, hh0, hh0'⟩ := hact
    cases flip
    · exact retainedShellSum_cutoff_isStationarySkewField hP j
    · exact Composite.composite_band_isStationarySkewField hP m (m + h0) j
        (by omega) (by dsimp only [j]; omega) true
  let τ : ShellSequence d → ShellSequence d := if flip then Composite.blockReflect I else id
  have hτ : MeasurePreserving τ P.toMeasure P.toMeasure := by
    cases flip
    · exact MeasurePreserving.id _
    · exact Composite.blockReflect_measurePreserving hP I
  have hκτ (ω : ShellSequence d) (x : Vec d) : κ ω x = retainedShellSum j ∅ ∅ (τ ω) x := by
    cases flip
    · rfl
    · exact congrArg (fun (f : C(Vec d, Mat d)) => f x)
        (Composite.blockReflect_retainedShellSum j ∅ I ω).symm
  have ⟨⟨hFtop, hFn⟩, ⟨hFttop, hFtn⟩⟩ :=
    Htop γ hγ (hsmall.trans (min_le_left _ _)) P hP ν m c1 h0 hact κ hκ e he z F Ft hF hFt
  let N := CutoffRegularity.localCutoffDepth hP ν (1 - CA * Real.sqrt γ) Creg j j z
  obtain ⟨_, _, hN, hNfin, hBnd⟩ := Hdepth hP hγ (hsmall.trans (min_le_right _ _)) ν j z
  have hNτ := hN.comp hτ.measurable
  have hBndτ : (∫⁻ ω,
      ENNReal.ofReal ((3 : ℝ) ^ (64 * (d : ℝ) * ((N (τ ω)).toNat : ℝ))) ∂P.toMeasure) ≤
      ENNReal.ofReal B := by
    let f (ω : ShellSequence d) := ENNReal.ofReal ((3 : ℝ) ^ (64 * (d : ℝ) * ((N ω).toNat : ℝ)))
    have hf : Measurable f := (measurable_of_countable
      fun n : ℕ∞ => ENNReal.ofReal ((3 : ℝ) ^ (64 * (d : ℝ) * (n.toNat : ℝ)))).comp hN
    exact (hτ.lintegral_comp hf).trans_le hBnd
  obtain ⟨hM, hMn⟩ := block_depth_factor_moment d hNτ hB.le hBndτ
  have hwidth : ((j : ℝ) - m) ≤ (Real.sqrt γ)⁻¹ := by
    have hfloor : (h : ℝ) ≤ c1 * (Real.sqrt γ)⁻¹ := Int.floor_le _
    dsimp only [j]
    rw [Int.cast_add, add_sub_cancel_left]
    exact hfloor.trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hact.2.2.1
        (inv_nonneg.mpr (Real.sqrt_nonneg _)))
  have hQ : volume Q < ∞ := by
    change volume (openCube z ((3 : ℝ) ^ r)) < ∞
    rw [Classical.volume_openCube_side z (by positivity)]
    exact ENNReal.ofReal_lt_top
  let U (W : ShellGradientL2 P) ω :=
    blockNormalizedEnergy ν.1 σ (openCube z ((3 : ℝ) ^ j)) (blockGradientRealization e W ω)
  have hbound (adjoint : Bool) (W : ShellGradientL2 P)
      (hW : IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) +
        (if adjoint then -κ ω 0 else κ ω 0)) e W)
      (hU : MemLp (U W) 256 P.toMeasure)
      (hn : eLpNorm (U W) 256 P.toMeasure ≤ ENNReal.ofReal KT) :
      MemLp (D W) 64 P.toMeasure ∧ eLpNorm (D W) 64 P.toMeasure ≤ ENNReal.ofReal K := by
    have he := energy_ae_depth_comparison hP hγ ν m j hCr hCA hwidth τ hτ hκclass hκτ adjoint e z W hW r hrm hrj hNfin
    have hn' := (eLpNorm_le_eLpNorm_of_exponent_le (f := U W) (by norm_num : (128 : ℝ≥0∞) ≤ 256)).trans hn
    refine block_energy_holder (block_normalized_energy_aestronglyMeasurable hP ν.1 σ Q hQ e W)
      hM (hU.mono_exponent (by norm_num)) (by dsimp only [A]; positivity) (Real.rpow_nonneg hB.le _)
      hMn hn' ?_
    filter_upwards [he] with ω hω
    have hd : 0 ≤ D W ω := mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg _ _)
    rw [Real.norm_of_nonneg hd]
    exact hω
  have hFt' : IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) + -κ ω 0) e Ft := by
    have ht (ω : ShellSequence d) : (a ω).transpose = ν.1 • (1 : Mat d) + -κ ω 0 := by
      change (ν.1 • (1 : Mat d) + κ ω 0).transpose = _
      rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hκclass.2.2.1]
    simpa only [ht] using hFt
  obtain ⟨hDF, hFn'⟩ := hbound false F hF hFtop hFn
  obtain ⟨hDFt, hFtn'⟩ := hbound true Ft hFt' hFttop hFtn
  exact ⟨hDF, hDFt, (add_le_add hFn' hFtn').trans_eq (ENNReal.ofReal_add hK.le hK.le).symm⟩

end SpontaneousStochasticity.Energy
