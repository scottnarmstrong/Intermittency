module

public import AZCondensed.TwoLevel.Comparison.Chain
public import AZCondensed.TwoLevel.Comparison.ResidualData
public import AZCondensed.TwoLevel.Comparison.Admissibility
public import AZCondensed.Frozen.Defs.normalizedSize
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.LocalizedSkewDivergence
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.Carrier
import AZCondensed.TwoLevel.Comparison.Energy
import AZCondensed.Prelim.Cubes.Geometry

/-! # The weighted harmonic residuals along the interior chain -/

public section

open MeasureTheory Homogenization Book.Ch02 DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal Pointwise BigOperators Matrix.Norms.Elementwise

namespace AZCondensed.TwoLevel

/-- Proposition 7.3 (residual moments). The two-solution comparison and the parent-child energy
bound control each weighted harmonic residual along the chain. -/
theorem twoLevel_residual_moment_of_inputs (d : ℕ) (J : ℕ) (hJ : 64 ≤ J) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (fresh_moments : ∃ C C' γ₀ : ℝ, 0 < C ∧ 0 < C' ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ (γ : ℝ), 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z : Vec d) (m : ℤ) (g : ℕ) (U : Set (Vec d)),
      NullMeasurableSet U volume → U ⊆ cube z m → 0 < volume U →
    (∀ x ∈ U, ∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x - a)) →
    ∀ q : ℝ, 1 ≤ q →
    let L : ℤ := m - g
    let B := C * Real.sqrt q * (sigmaBar M L)⁻¹ *
      Real.sqrt (∑ k ∈ Finset.Ioc L m, (3 : ℝ) ^ (2 * γ * k))
    AEStronglyMeasurable (fun ω ↦ volumeAverageMat U (freshTensor M z m g ω)) M.P.toMeasure ∧
    eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm (volumeAverageMat U (freshTensor M z m g ω)))
        (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal B ∧
      B ≤ C' * Real.sqrt (q * γ * g) * (3 : ℝ) ^ (γ * g))
    (local_sigma :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ k k' : ℤ, 0 ≤ k' - k → k' - k ≤ 3 * (J : ℤ) * blockLength γ →
      sigmaBar M k / 2 ≤ sigmaBar M k' ∧ sigmaBar M k' ≤ 4 * sigmaBar M k ∧
      ((sigmaBar M k)⁻¹ + (sigmaBar M k')⁻¹) * (3 : ℝ) ^ (γ * (k' : ℝ)) ≤
        8 * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ)
    (forced_energy :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ A : ℝ, 1 ≤ A →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z x : Vec d) (m j : ℤ), x ∈ cube z (m - 2) →
    3 ≤ m - j → ((m - j : ℤ) : ℝ) ≤ γ ^ (-(1 / 2 : ℝ)) →
    ∀ (U : (ℤ → ShellField d) → H1Function (cube z m)) (g : (ℤ → ShellField d) → VectorL2 (cube z m)),
    (∀ᵐ ω ∂M.P.toMeasure, IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube z m) (U ω) (g ω)) →
    ∀ q : ℝ, 1 ≤ q → q ≤ A * p →
    ENNReal.ofReal (Real.sqrt (M.nu / sigmaBar M j)) *
        (∫⁻ ω, (ENNReal.ofReal (vectorNormalizedL2On (cube x j) (U ω).grad)) ^ (4 * q / 3)
          ∂M.P.toMeasure) ^ (3 / (4 * q)) ≤
      ENNReal.ofReal C *
        (∫⁻ ω, (normalizedSize M m (cube z m) (U ω) (g ω)) ^ (2 * q) ∂M.P.toMeasure) ^ (1 / (2 * q)))
    (local_drift :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ A : ℝ, 1 ≤ A →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n m L₁ c : ℤ), n + 2 ≤ c →
    ∀ (_hML : blockLength γ ≤ m - L₁) (_hLc : (J : ℤ) * blockLength γ ≤ L₁ - c),
    m - c ≤ 3 * (J : ℤ) * blockLength γ →
    ∀ k k' : Fin d → ℤ,
    let z : Vec d := (3 : ℝ) ^ (L₁ - 2) • fun i ↦ (k i : ℝ)
    let z' : Vec d := z + (3 : ℝ) ^ (c - 2) • fun i ↦ (k' i : ℝ)
    ∀ (_hz : z ∈ cube 0 (m - 2)), z' - z ∈ cube 0 (L₁ - 2) →
    ∀ (_hS : cube z L₁ ⊆ cube 0 m) (_hD : cube z' c ⊆ cube z L₁),
    ∀ (ξ : Vec d) (q : ℝ), 1 ≤ q → q ≤ A * p →
      (∫⁻ ω,
        let u := harmonicCubeFun M 0 m ω ξ
        let w_pc := twoLevelDifference M m L₁ z ω ξ
        let g_b : Vec d → Vec d := fun x ↦
          (u x - volumeAverage (cube z L₁) u) •
            DivergenceFormProcess.Decay.skewFieldDiv
              (fun y ↦ coeffField M.nu m ω y - coeffField M.nu L₁ ω y) x
        (ENNReal.ofReal (Algsuperdiff.Section4.Provider.ExcessDecay.oscillationScaled
          L₁ (cube z L₁) w_pc) + sizeDelta M L₁ (cube z L₁) g_b) ^ q
        ∂M.P.toMeasure) ^ (1 / q) ≤
      ENNReal.ofReal (C * Book.Ch02.vecNorm ξ * Real.sqrt (q * γ)))
    (local_shell_difference :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ (A Cη Cζ : ℝ), 1 ≤ A → 1 ≤ Cη → 1 ≤ Cζ →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (L : ℤ) (q t : ℝ), 1 ≤ q → q ≤ t → t ≤ A * p →
    let μ := M.P.toMeasure.completion
    ∀ ζ : (ℤ → ShellField d) → ℝ, (∀ᵐ ω ∂μ, 0 ≤ ζ ω) →
      Measurable[sigmaLE M L] ζ → (∫⁻ ω, ENNReal.ofReal (ζ ω) ∂μ) = 1 →
      (∫⁻ ω, (ENNReal.ofReal (ζ ω)) ^ (2 : ℕ) ∂μ) ≤ ENNReal.ofReal (Cζ ^ t) →
    ∀ (x : Vec d) (i : ℤ) (z : Fin 2 → Vec d) (m : Fin 2 → ℤ),
      3 * (J : ℝ) * blockLength γ ≤ γ ^ (-(1 / 2 : ℝ)) →
      (∀ a, 1 ≤ m a - L ∧ m a - L ≤ 3 * (J : ℤ) * blockLength γ) →
      (∀ a, L < i ∧ i ≤ m a ∧ x ∈ cube (z a) (m a - 2)) →
    ∀ (hsub : ∀ a, cube x i ⊆ cube (z a) (m a)),
    ∀ (η : Fin 2 → (ℤ → ShellField d) → Vec d), (∀ a, AEMeasurable (η a) M.P.toMeasure) →
    ∀ ξ : Vec d, vecNorm ξ = 1 →
    (∀ a, eLpNorm (fun ω ↦ vecNorm (η a ω - ξ)) (ENNReal.ofReal (32 * t)) M.P.toMeasure ≤
      ENNReal.ofReal (Cη * Real.sqrt (t * γ * blockLength γ))) →
    haveI := neZero_of_model M
    let hU : IsOpen (cube x i) := (Model.cube_isDomain x i).1
    let w := fun a ω ↦ (freshComparisonH1 M (z a) (m a) L ω (η a ω) ξ).restrict hU (hsub a)
    let R := fun ω ↦ ENNReal.ofReal ((3 : ℝ) ^ (-i) * normalizedL2On (cube x i)
      (cubeHarmonicCorrection x i (w 0 ω - w 1 ω)))
    let G := fun ω ↦ harmonicCubeGrad M (z 0) (m 0) ω (η 0 ω) -
      harmonicCubeGrad M (z 1) (m 1) ω (η 1 ω)
    AEMeasurable R μ ∧
      (∫⁻ ω, ENNReal.ofReal (ζ ω) * R ω ^ q ∂μ) ^ (1 / q) ≤
        ENNReal.ofReal (C * Real.sqrt (t * γ) * ((3 : ℝ) ^ (-((i - L : ℤ) : ℝ) / J) + Real.sqrt γ)) *
          (ENNReal.ofReal (Real.sqrt (M.nu / sigmaBar M L)) *
            (∫⁻ ω, (ENNReal.ofReal (vectorNormalizedL2On (cube x i) (G ω))) ^ (4 * t)
              ∂M.P.toMeasure) ^ (1 / (4 * t))) +
        ENNReal.ofReal (C * (blockLength γ : ℝ) ^ 3 * γ * Real.sqrt (t * q))) :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ Cζ : ℝ, 1 ≤ Cζ →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n m L₁ c : ℤ, n + 2 ≤ c → blockLength γ ≤ m - L₁ →
      (J : ℤ) * blockLength γ ≤ L₁ - c → m - c ≤ 3 * (J : ℤ) * blockLength γ →
    ∀ k ∈ cellIndex d (L₁ - 2) (m - 2), ∀ k' ∈ cellIndex d (c - 2) (L₁ - 2),
    let z : Vec d := (3 : ℝ) ^ (L₁ - 2) • fun l ↦ (k l : ℝ)
    let z' : Vec d := z + (3 : ℝ) ^ (c - 2) • fun l ↦ (k' l : ℝ)
    let μ := M.P.toMeasure.completion
    ∀ hS : cube z L₁ ⊆ cube (0 : Vec d) m,
    ∀ ζ : (ℤ → ShellField d) → ℝ, (∀ᵐ ω ∂μ, 0 ≤ ζ ω) → Measurable[sigmaLE M c] ζ →
      (∫⁻ ω, ENNReal.ofReal (ζ ω) ∂μ) = 1 →
      (∫⁻ ω, (ENNReal.ofReal (ζ ω)) ^ (2 : ℕ) ∂μ) ≤ ENNReal.ofReal (Cζ ^ (4 * p)) →
    ∀ q : ℝ, 1 ≤ q → q ≤ 4 * p → ∀ ξ : Vec d, vecNorm ξ = 1 →
    ∀ i : ℤ, c < i → i ≤ L₁ - 3 → ∀ hQ : cube z' i ⊆ cube z L₁,
    haveI := neZero_of_model M
    let hV : IsOpen (cube z' i) := (Model.cube_isDomain z' i).1
    let R := fun ω ↦ ENNReal.ofReal ((3 : ℝ) ^ (-i) * normalizedL2On (cube z' i)
      (cubeHarmonicCorrection z' i ((twoLevelResidualH1 M m L₁ c z hS ω ξ).restrict hV hQ)))
    AEMeasurable R μ ∧
      (∫⁻ ω, ENNReal.ofReal (ζ ω) * R ω ^ q ∂μ) ^ (1 / q) ≤
        ENNReal.ofReal (C * p * γ * ((3 : ℝ) ^ (-((i - c : ℤ) : ℝ) / J) + Real.sqrt γ) +
          C * (blockLength γ : ℝ) ^ 3 * γ * Real.sqrt (p * q)) := by
  classical
  obtain ⟨Cₐ, hCₐ, Cη, δₐ, hCη, hδₐ, _, Hₐ⟩ :=
    twoLevel_admissibility_of_inputs (d := d) J hJ cstar hcstar fresh_moments
  obtain ⟨Ce, hCe, E, δe, hE, hδe, _, He⟩ :=
    twoLevel_difference_energy_of_inputs d J hJ cstar local_sigma forced_energy local_drift
  obtain ⟨Cr, hCr, Hr⟩ := local_shell_difference
  let C₀ := max Cₐ (max Ce Cr)
  have hc : max 256 (3 * (J : ℝ)) ≤ C₀ := hCₐ.trans (le_max_left ..)
  have hpos : 0 < max 256 (3 * (J : ℝ)) := lt_of_lt_of_le (by norm_num) (le_max_left ..)
  have hiₐ : C₀⁻¹ ≤ Cₐ⁻¹ := inv_anti₀ (hpos.trans_le hCₐ) (le_max_left ..)
  have hie : C₀⁻¹ ≤ Ce⁻¹ := inv_anti₀ (hpos.trans_le hCe) ((le_max_left ..).trans (le_max_right ..))
  have hir : C₀⁻¹ ≤ Cr⁻¹ := inv_anti₀ (hpos.trans_le hCr) ((le_max_right ..).trans (le_max_right ..))
  refine ⟨C₀, hc, ?_⟩
  intro Cζ hCζ
  obtain ⟨D, δr, hD, hδr, _, Hr⟩ := Hr 4 Cη Cζ (by norm_num) hCη hCζ
  let C := 2 * D * E + 2 * D
  let δ₀ := min δₐ (min δe δr)
  refine ⟨C, min δ₀ C₀⁻¹, ?_,
    lt_min (lt_min hδₐ (lt_min hδe hδr)) (inv_pos.mpr (hpos.trans_le hc)), min_le_right .., ?_⟩
  · have hDE := mul_le_mul_of_nonneg_left hE (show 0 ≤ D by linarith only [hD])
    dsimp [C]
    nlinarith only [hDE, hD]
  intro γ hγ hγmax p hp hpγ M hs hr n m L c hc hmL hLc hmc k hk k' hk' z z' μ hS ζ hζ hζm hζ₁ hζ₂ q hq hqt
    ξ hξ i hci hiL hQ
  let := neZero_of_model M
  have hh : 0 ≤ (blockLength γ : ℝ) :=
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) (abs_nonneg _)).trans (Int.le_ceil _)
  have hγ' : γ ≤ δ₀ := hγmax.trans (min_le_left ..)
  have hγₐ : γ ≤ δₐ := hγ'.trans (min_le_left ..)
  have hγe : γ ≤ δe := hγ'.trans ((min_le_right ..).trans (min_le_left ..))
  have hγr : γ ≤ δr := hγ'.trans ((min_le_right ..).trans (min_le_right ..))
  obtain ⟨hη, hdev, hzero, hm₁, hL₁, hL₃, hgap, hz, hz', hzz', _, _⟩ :=
    Hₐ γ hγ hγₐ p hp (hpγ.trans hiₐ) M hs hr n m L c hc hmL hLc hmc k hk k' hk' ξ hξ
  have hz'₀ : z' - z ∈ cube 0 (L - 2) := by
    rw [Prelim.mem_cube_iff_coord] at hzz' ⊢
    simpa only [Pi.sub_apply, Pi.zero_apply, sub_zero] using hzz'
  have hD₀ : cube z' c ⊆ cube z L := twoLevel_inner_cube_subset hzz' (by omega)
  have hE₀ := He γ hγ hγe p hp (hpγ.trans hie) M hs hr n m L c hc hmL hLc hmc
    k k' hz hz'₀ hS hD₀ ξ hξ i hci hiL
  let Z : Fin 2 → Vec d := ![0, z]
  let N : Fin 2 → ℤ := ![m, L]
  let η : Fin 2 → (ℤ → ShellField d) → Vec d :=
    ![fun _ ↦ ξ, fun ω ↦ matVecMul (freshPairMatrix M 0 z m L ω) ξ]
  have hshort (a : Fin 2) : 1 ≤ N a - c ∧ N a - c ≤ 3 * (J : ℤ) * blockLength γ := by
    fin_cases a
    · exact ⟨hm₁, hmc⟩
    · exact ⟨hL₁, hL₃⟩
  have hinside (a : Fin 2) : c < i ∧ i ≤ N a ∧ z' ∈ cube (Z a) (N a - 2) := by
    have hh' : 0 ≤ blockLength γ := by exact_mod_cast hh
    have hm : L ≤ m := by omega
    fin_cases a
    · exact ⟨hci, (show i ≤ L by omega).trans hm, hz'⟩
    · exact ⟨hci, (show i ≤ L by omega), hzz'⟩
  have hsub (a : Fin 2) : cube z' i ⊆ cube (Z a) (N a) := by
    fin_cases a
    · exact hQ.trans hS
    · exact hQ
  have hηm (a : Fin 2) : AEMeasurable (η a) M.P.toMeasure := by
    fin_cases a
    · exact aemeasurable_const
    · exact hη.aemeasurable
  have hηd (a : Fin 2) :
      eLpNorm (fun ω ↦ vecNorm (η a ω - ξ)) (ENNReal.ofReal (32 * (4 * p))) M.P.toMeasure ≤
        ENNReal.ofReal (Cη * Real.sqrt ((4 * p) * γ * blockLength γ)) := by
    rw [show 32 * (4 * p) = 128 * p by ring]
    fin_cases a
    · exact hzero.trans_le zero_le
    · exact hdev.trans (ENNReal.ofReal_le_ofReal (by gcongr; linarith only [hp]))
  obtain ⟨hm, hR⟩ := Hr γ hγ hγr p hp (hpγ.trans hir) M hs hr c q (4 * p) hq hqt le_rfl
    ζ hζ hζm hζ₁ hζ₂ z' i Z N hgap hshort hinside hsub η hηm ξ hξ hηd
  let hV : IsOpen (cube z' i) := (Model.cube_isDomain z' i).1
  have hW (ω : ℤ → ShellField d) :
      (freshComparisonH1 M (Z 0) (N 0) c ω (η 0 ω) ξ).restrict hV (hsub 0) -
        (freshComparisonH1 M (Z 1) (N 1) c ω (η 1 ω) ξ).restrict hV (hsub 1) =
      (twoLevelResidualH1 M m L c z hS ω ξ).restrict hV hQ := by
    apply H1Function.ext
    · rw [H1Function.sub_toFun]
      change _ = (twoLevelResidualH1 M m L c z hS ω ξ).toFun
      rw [twoLevelResidualH1, H1Function.sub_toFun]
      rfl
    · rw [H1Function.sub_grad]
      change _ = (twoLevelResidualH1 M m L c z hS ω ξ).grad
      rw [twoLevelResidualH1, H1Function.sub_grad]
      rfl
  change AEMeasurable (fun ω ↦ ENNReal.ofReal ((3 : ℝ) ^ (-i) * normalizedL2On (cube z' i)
    (cubeHarmonicCorrection z' i
      ((freshComparisonH1 M (Z 0) (N 0) c ω (η 0 ω) ξ).restrict hV (hsub 0) -
        (freshComparisonH1 M (Z 1) (N 1) c ω (η 1 ω) ξ).restrict hV (hsub 1))))) μ at hm
  simp_rw [hW] at hm hR
  refine ⟨hm, ?_⟩
  have horder : 4 * (4 * p) = 16 * p := by ring
  rw [horder] at hR
  refine hR.trans ((add_le_add (mul_le_mul' le_rfl hE₀) le_rfl).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hsqrt (u : ℝ) : Real.sqrt (4 * p * u) = 2 * Real.sqrt (p * u) := by
    rw [mul_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    congr 1
    simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)
  rw [hsqrt γ, hsqrt q]
  have hCE : 2 * D * E ≤ C := le_add_of_nonneg_right (by positivity)
  have hCD : 2 * D ≤ C := le_add_of_nonneg_left (by positivity)
  have hprod := mul_le_mul_of_nonneg_right hCE (show 0 ≤ p * γ *
    ((3 : ℝ) ^ (-((i - c : ℤ) : ℝ) / J) + Real.sqrt γ) by positivity)
  have hrem := mul_le_mul_of_nonneg_right hCD (show 0 ≤ (blockLength γ : ℝ) ^ 3 * γ *
    Real.sqrt (p * q) by positivity)
  have hlead : D * (2 * Real.sqrt (p * γ)) * ((3 : ℝ) ^ (-((i - c : ℤ) : ℝ) / J) + Real.sqrt γ) *
      (E * Real.sqrt (p * γ)) =
      (2 * D * E) * (p * γ * ((3 : ℝ) ^ (-((i - c : ℤ) : ℝ) / J) + Real.sqrt γ)) := by
    calc
      _ = (2 * D * E) * ((Real.sqrt (p * γ)) ^ 2 *
        ((3 : ℝ) ^ (-((i - c : ℤ) : ℝ) / J) + Real.sqrt γ)) := by ring
      _ = _ := by rw [Real.sq_sqrt (by positivity)]
  rw [hlead]
  convert add_le_add hprod hrem using 1 <;> ring

end AZCondensed.TwoLevel
