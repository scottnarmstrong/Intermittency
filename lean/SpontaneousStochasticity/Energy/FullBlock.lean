module

public import SpontaneousStochasticity.Energy.TopMoments
import SpontaneousStochasticity.Energy.DepthCases
import SpontaneousStochasticity.Energy.DepthHolder
import SpontaneousStochasticity.Energy.DepthMoments
import SpontaneousStochasticity.Fixed.StationaryRealization
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import SpontaneousStochasticity.Fixed.PhysicalCarrier
import SpontaneousStochasticity.Composite.BlockReflection
import SpontaneousStochasticity.Composite.BlockClass

/-! # Energy bounds for the restored cutoff at all intermediate scales -/

public section

namespace SpontaneousStochasticity.Energy

open Homogenization MeasureTheory Algsuperdiff.Section4.Support
open Interfaces.Energy Blocks Grad
open scoped ENNReal Matrix.Norms.Elementwise

private theorem energy_ae_depth_comparison {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (hγ : 0 < γ) (ν : {v : ℝ // 0 < v})
    (m j : ℤ) {CA Creg : ℝ} (hCreg : 1 ≤ Creg) (hCA : 0 ≤ CA)
    (hwidth : ((j : ℝ) - m) ≤ (Real.sqrt γ)⁻¹)
    (τ : ShellSequence d → ShellSequence d) (hτ : MeasurePreserving τ P.toMeasure P.toMeasure)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : IsStationarySkewField P κ ρ)
    (hκτ : ∀ ω x, κ ω x = retainedShellSum j ∅ ∅ (τ ω) x)
    (adjoint : Bool) (e z : Vec d) (F : ShellGradientL2 P)
    (hF : IsShellStationaryGradient P
      (fun ω => ν.1 • (1 : Mat d) + (if adjoint then -κ ω 0 else κ ω 0)) e F)
    (r : ℝ) (hrm : (m : ℝ) ≤ r) (hrj : r ≤ (j : ℝ)) :
    let N := CutoffRegularity.localCutoffDepth hP ν (1 - CA * Real.sqrt γ) Creg j j z
    let σ : ℝ := effectiveDiffusivity P hP m ν
    (∀ᵐ ω ∂P.toMeasure, N ω < ⊤) →
    ∀ᵐ ω ∂P.toMeasure,
      let g := blockGradientRealization e F ω
      blockNormalizedEnergy ν.1 σ (openCube z ((3 : ℝ) ^ r)) g ≤
        ((3 : ℝ) ^ ((d : ℝ) / 2) * (Creg * (3 : ℝ) ^ CA)) *
          ((3 : ℝ) ^ ((d : ℝ) * ((N (τ ω)).toNat : ℝ) / 2) *
            blockNormalizedEnergy ν.1 σ (openCube z ((3 : ℝ) ^ j)) g) := by
  intro N σ hN
  let κs (ω : ShellSequence d) (x : Vec d) := if adjoint then -κ ω x else κ ω x
  have hκs : IsStationarySkewField P κs ρ := by
    cases adjoint
    · exact hκ
    · exact stationarySkewField_neg hκ
  have hreg : ∀ᵐ ω ∂P.toMeasure, ω ∈ OmegaReg d γ :=
    (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet γ)).mpr (Model.omegaReg_measure_eq_one P hP)
  filter_upwards [hτ.quasiMeasurePreserving.ae hN, hτ.quasiMeasurePreserving.ae hreg,
    Fixed.ae_fixed_stationary_harmonic_sublinear hP hκs ν.1 e F hF] with ω hNω hregω hpot
  intro g
  obtain ⟨_, hpot, _, _⟩ := hpot
  obtain ⟨L, _, hL⟩ := Fixed.exists_fixed_skew_elliptic_on_openCube ν (κs ω)
    (hκs.2.1 ω) (hκs.2.2.1 ω) z j
  obtain ⟨u, _, hu, hsol⟩ := hpot z j hL
  change u.grad = g at hu
  let n := ⌈r⌉
  have hnj : n ≤ j := Int.ceil_le.mpr hrj
  have hmn : m ≤ n := by exact_mod_cast hrm.trans (Int.le_ceil r)
  have hsol' : IsDivFormWeakSolutionOn (fun x => ν.1 • (1 : Mat d) +
      (if adjoint then -retainedShellSum j ∅ ∅ (τ ω) x else retainedShellSum j ∅ ∅ (τ ω) x))
      (openCube z ((3 : ℝ) ^ j)) u 0 := by
    simpa only [κs, hκτ] using hsol
  have hcub := block_energy_le_top_depth hP hγ ν hCreg hCA hwidth z ⟨τ ω, hregω⟩
    adjoint hNω u hsol' n hmn hnj
  rw [hu] at hcub
  have hsub : openCube z ((3 : ℝ) ^ n) ⊆ openCube z ((3 : ℝ) ^ j) := by
    rw [Classical.openCube_eq_supBall z (by positivity), Classical.openCube_eq_supBall z (by positivity)]
    exact Metric.ball_subset_ball
      (div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hnj) (by norm_num))
  have hg : IntegrableOn (fun x => ‖HilbertVec.ofVec (g x)‖ ^ 2) (openCube z ((3 : ℝ) ^ j)) := by
    rw [← hu]
    have hmem := (HilbertVec.ofVecL d).toContinuousLinearMap.comp_memLp' u.grad_memVectorL2
    exact (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  have hceil := block_energy_le_ceiling z ν.1 σ r g (by
    rw [Real.rpow_intCast]
    exact hg.mono_set hsub)
  rw [Real.rpow_intCast] at hceil
  exact hceil.trans ((mul_le_mul_of_nonneg_left hcub (Real.rpow_nonneg (by norm_num) _)).trans_eq (by ring))

/-- The order-64 energy bound for the restored and sign-reversed full cutoffs,
including both adjoints, at every real scale in the block and every center. -/
theorem block_full_energy
    (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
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
  obtain ⟨Creg, CA, gD, B, hCr, hCrA, _, hgD, _, hB, Hdepth⟩ :=
    block_top_depth_moment d cstar hcstar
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
