module

public import AZCondensed.Local.ShellB.ComparisonData
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.sigmaLE
public import AZCondensed.Maximal.FunctionB.HarmonicReplacement
public import Mathlib.MeasureTheory.Measure.NullMeasurable
import AZCondensed.Local.ShellB2.Oscillation
import all AZCondensed.Model.Law.Completion -- for the lowerShellSigma equation
import AZCondensed.Local.ShellB.Chain
import AZCondensed.Local.ShellB.ChainMoments
import AZCondensed.Local.ShellB.GradientMeasurable
import AZCondensed.Local.ShellB.OscillationMeasurable
import AZCondensed.Local.ShellB.PoissonRealization
import AZCondensed.Local.ShellA.SlopeMoment
import AZCondensed.Local.OneCube.RotatedChain
import AZCondensed.Maximal.FunctionB.Sigma
import AZCondensed.Homogenization.Inputs.Diffusivity
import AZCondensed.Slopes.SecondRemainder.Expectation
import AZCondensed.Local.FreshSum.Residual
import AZCondensed.Prelim.Cubes.Geometry
import Algsuperdiff.Section5.Support.CubeCarrier
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicReplaceBridge
import Algsuperdiff.Section4.Provider.ExcessDecay.EdFinalInputs
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepOddValue
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Weighted oscillation propagation with the local threshold fixed before the auxiliary moments. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open Book.Ch02 (vecNorm)
open scoped ENNReal NNReal

namespace AZCondensed.Local

section

variable (d J : ℕ) [NeZero d] (cstar : ℝ)

variable (e_local_fresh_comparison :
  ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
  ∀ (A Cη : ℝ), 1 ≤ A → 0 ≤ Cη → ∀ Cζ : ℝ≥0, 1 ≤ Cζ →
  ∃ D γ₀ : ℝ, 0 < D ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
  ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
  ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
  ∀ (L : ℤ) (q t : ℝ), 1 ≤ q → q ≤ t → t ≤ A * p →
  ∀ (ζ : (ℤ → ShellField d) → ℝ≥0∞), Measurable[lowerShellSigma M.P.toMeasure L] ζ →
    (∫⁻ ω, ζ ω ∂M.P.toMeasure) = 1 →
    (∫⁻ ω, ζ ω ^ (2 : ℝ) ∂M.P.toMeasure) ≤ (Cζ : ℝ≥0∞) ^ t →
  ∀ (z x : Vec d) (m i : ℤ), 1 ≤ m - L → m - L ≤ 3 * (J : ℤ) * blockLength γ →
    ((3 * (J : ℤ) * blockLength γ : ℤ) : ℝ) ≤ γ ^ (-1 / 2 : ℝ) →
    L < i → i ≤ m → x ∈ cube z (m - 2) → cube x i ⊆ cube z m →
  ∀ (η : (ℤ → ShellField d) → Vec d), AEMeasurable η M.P.toMeasure →
  ∀ ξ : Vec d, euclideanNorm ξ = 1 →
    (∫⁻ ω, (ENNReal.ofReal (euclideanNorm (η ω - ξ))) ^ (32 * t) ∂M.P.toMeasure) ^
      (1 / (32 * t)) ≤ ENNReal.ofReal (Cη * Real.sqrt (t * γ * blockLength γ)) →
  let S := cube x i
  ∀ w : (ℤ → ShellField d) → H1Function S,
    (∀ ω, (w ω).toFun =ᵐ[volume.restrict S] shellComparisonRemainder M z m (m - L).toNat ω (η ω) ξ) →
  let R := fun ω ↦ ENNReal.ofReal (Maximal.localHarmonicResidual x i (w ω))
  (∫⁻ ω, ζ ω * R ω ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
    ENNReal.ofReal D * ENNReal.ofReal (Real.sqrt (t * γ) *
      ((3 : ℝ) ^ (-((i - L : ℤ) : ℝ) / (J : ℝ)) + Real.sqrt γ)) *
      ENNReal.ofReal (Real.sqrt (M.nu / sigmaBar M L)) *
      eLpNorm' (fun ω ↦ ENNReal.ofReal (vectorNormalizedL2On S (harmonicCubeGrad M z m ω (η ω))))
        (4 * t) M.P.toMeasure +
    ENNReal.ofReal (D * (blockLength γ : ℝ) ^ 3 * γ * Real.sqrt (t * q)))

variable (e_local_energy_osc :
  ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
  ∀ B : ℝ, 1 ≤ B →
  ∃ K D γ₀ : ℝ, 1 ≤ K ∧ 1 ≤ D ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
  ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
  ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
  ∀ (z x : Vec d) (m i : ℤ),
    0 ≤ m - i → ((m - i : ℤ) : ℝ) ≤ γ ^ (-(1 / 2 : ℝ)) →
    ∀ hx : (x ∈ cube z (m - 2) ∧ i < m) ∨ (x = z ∧ i = m),
  let Ω := NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure
  let μ := M.P.toMeasure.completion
  ∀ (η : Ω → Vec d), AEMeasurable η μ →
  ∀ q : ℝ, 1 ≤ q → q ≤ B * p →
  let S := cube x i
  let hS : IsOpen S ∧ Bornology.IsBounded S :=
    ⟨(Model.cube_isDomain x i).1, (Model.cube_isDomain x i).2.1⟩
  let grad := fun ω ↦ harmonicCubeGrad M z m ω (η ω)
  let G := fun ω ↦ ENNReal.ofReal
    (Real.sqrt (M.nu / sigmaBar M i) * vectorNormalizedL2On S (grad ω))
  let R := fun ω ↦
    have hg : MemVectorL2 S (grad ω) := (memVectorL2_harmonicCubeGrad M z m ω (η ω)).mono_measure
      (Measure.restrict_mono_set _ (by
        rcases hx with h | ⟨rfl, rfl⟩
        · exact cube_subset_of_mem_inner_two h.1 h.2
        · exact le_rfl))
    ENNReal.ofReal ((3 : ℝ) ^ (-i) * normalizedL2On S
      (ZeroTraceSobolev.toL2 (shellComparisonPoisson hS (hg.toLp (grad ω)))))
  eLpNorm' G q μ + eLpNorm' R q μ / ENNReal.ofReal (Real.sqrt (q * γ)) ≤
    ENNReal.ofReal K * eLpNorm' G (4 * q / 3) μ ∧
  ENNReal.ofReal K * eLpNorm' G (4 * q / 3) μ ≤
    ENNReal.ofReal D * eLpNorm' (fun ω ↦ ENNReal.ofReal (Book.Ch02.vecNorm (η ω))) (2 * q) μ)

include e_local_fresh_comparison e_local_energy_osc in
/-- Equation (7.27).
The weighted remainder oscillation decays down the chain, with an accumulated nonlinear error.
The threshold for the local range is uniform over the auxiliary parameters. -/
theorem weighted_fresh_oscillation_uniform_le_of_inputs
    (hd : 2 ≤ d) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hJ : 64 ≤ J) :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ A Cζ Cη : ℝ, 1 ≤ A → 1 ≤ Cζ → 1 ≤ Cη →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z₀ x : Vec d) (m₀ L j : ℤ), 1 ≤ m₀ - L →
    m₀ - L ≤ 3 * (J : ℤ) * blockLength γ →
    (3 * (J : ℝ) * blockLength γ) ≤ γ ^ (-(1 / 2 : ℝ)) →
    L ≤ j → (x ∈ cube z₀ (m₀ - 2) ∧ j < m₀ ∨ x = z₀ ∧ j = m₀) →
    ∀ (q t : ℝ), 1 ≤ q → q ≤ t → t ≤ A * p →
    ∀ (ζ : (ℤ → ShellField d) → ℝ), (∀ ω, 0 ≤ ζ ω) →
    @Measurable _ _ (sigmaLE M L) _ ζ →
    (∫⁻ ω, ENNReal.ofReal (ζ ω) ∂M.P.toMeasure) = 1 →
    (∫⁻ ω, ENNReal.ofReal (ζ ω) ^ (2 : ℝ) ∂M.P.toMeasure) ≤ ENNReal.ofReal (Cζ ^ t) →
    ∀ (η : (ℤ → ShellField d) → Vec d), AEMeasurable η M.P.toMeasure →
    ∀ ξ : Vec d, vecNorm ξ = 1 →
    (∫⁻ ω, ENNReal.ofReal (vecNorm (η ω - ξ)) ^ (32 * t) ∂M.P.toMeasure) ^ (1 / (32 * t)) ≤
      ENNReal.ofReal (Cη * Real.sqrt (t * γ * blockLength γ)) →
    (∫⁻ ω, ENNReal.ofReal (ζ ω) * (ENNReal.ofReal
      (oscillationScaled j (cube x j) (fun y ↦ harmonicCubeFun M z₀ m₀ ω (η ω) y -
        freshSolutionFun M z₀ m₀ (m₀ - L).toNat ω ξ y - vecDot (η ω - ξ) y))) ^ q
      ∂M.P.toMeasure) ^ (1 / q) ≤
      ENNReal.ofReal (C * Real.sqrt (t * γ) * (3 : ℝ) ^ (-((j - L : ℤ) : ℝ) / J) +
        C * (blockLength γ : ℝ) ^ 4 * γ * Real.sqrt (t * q)) := by
  obtain ⟨Dchain, hDchain, Hchain⟩ := oscillationScaled_le_top_and_chain_of_inputs d
    (nested_rotCube_oscillation_excess_le d)
  obtain ⟨G, hG, HG⟩ := shellB_chain_error_sum J (by omega)
  obtain ⟨Cσ, hCσ, γσ, hγσ, _, Hσ⟩ :=
    sigmaBar_comparison_of_local_gap_of_inputs d hd J hJ cstar hcstar (sigmaBar_scale_bounds d)
  obtain ⟨Cr, hCr, HR⟩ := e_local_fresh_comparison
  obtain ⟨Ce, hCe, HE⟩ := e_local_energy_osc
  let C₀ := max (max Cσ Cr) Ce
  have hC₀ : max 256 (3 * (J : ℝ)) ≤ C₀ :=
    hCσ.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hC₀pos : 0 < C₀ := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left _ _).trans hC₀)
  refine ⟨C₀, hC₀, ?_⟩
  intro A Cζ Cη hA hCζ hCη
  have hCζ' : 1 ≤ Cζ.toNNReal := by
    exact_mod_cast (show (1 : ℝ) ≤ (Cζ.toNNReal : ℝ) by
      rwa [Real.coe_toNNReal _ (zero_le_one.trans hCζ)])
  obtain ⟨Dr, γr, hDr, hγr, _, Hr⟩ := HR A Cη hA (zero_le_one.trans hCη) Cζ.toNNReal hCζ'
  obtain ⟨Ke, De, γe, _, hDe₁, hγe, _, He⟩ := HE (4 * A) (by linarith)
  have hDe : 0 < De := zero_lt_one.trans_le hDe₁
  obtain ⟨Ds, hDs, Hs⟩ := slope_moment_le A Cη hA (zero_le_one.trans hCη)
  let γ₀ := min C₀⁻¹ (min (min γσ γr) γe)
  let D := Dr * (1 + 2 * De * Ds)
  have hγ₀ : 0 < γ₀ := lt_min (inv_pos.mpr hC₀pos) (lt_min (lt_min hγσ hγr) hγe)
  have hγ₀' : γ₀ ≤ C₀⁻¹ := min_le_left _ _
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨max 1 (Dchain * D * G), γ₀, le_max_left _ _, hγ₀, hγ₀', ?_⟩
  intro γ hγ hγle p hp hpγ M hs hr z x m L j hm hm' hshortReal hLj hx' q t hq hqt ht
    weight _ hweight hζmass hζmoment η hη ξ hξ hslope
  have hshort : ((3 * (J : ℤ) * blockLength γ : ℤ) : ℝ) ≤ γ ^ (-1 / 2 : ℝ) := by
    push_cast
    simpa only [neg_div] using hshortReal
  let ζ := fun ω ↦ ENNReal.ofReal (weight ω)
  have hζ : Measurable[lowerShellSigma M.P.toMeasure L] ζ :=
    ENNReal.measurable_ofReal.comp hweight
  have hζmoment' : (∫⁻ ω, ζ ω ^ (2 : ℝ) ∂M.P.toMeasure) ≤
      (Cζ.toNNReal : ℝ≥0∞) ^ t := by
    rw [ENNReal.ofNNReal_toNNReal, ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans hCζ) (by linarith)]
    exact hζmoment
  let Y := fun ω ↦ ENNReal.ofReal (oscillationScaled j (cube x j)
    (shellComparisonRemainder M z m (m - L).toNat ω (η ω) ξ))
  have hnorm (v : Vec d) : vecNorm v = euclideanNorm v := by
    rw [euclideanNorm, ← Book.Ch02.vecNorm_sq_eq_vecNormSq, Real.sqrt_sq (Book.Ch02.vecNorm_nonneg v)]
  rw [hnorm] at hξ
  simp only [hnorm] at hslope
  change (∫⁻ ω, ζ ω * Y ω ^ q ∂M.P.toMeasure) ^ (1 / q) ≤ _
  have ht₁ : 1 ≤ t := hq.trans hqt
  have hγsmall : γ < 1 := hγle.trans_lt (hγ₀'.trans_lt (by
    exact (inv_lt_one₀ hC₀pos).2 (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 256)
      ((le_max_left _ _).trans hC₀))))
  have hh : 1 ≤ (blockLength γ : ℝ) := by
    exact_mod_cast (show (1 : ℤ) ≤ blockLength γ from Int.ceil_pos.mpr
      (mul_pos (by norm_num) (abs_pos.mpr (Real.logb_neg (by norm_num : (1 : ℝ) < 3) hγ hγsmall).ne)))
  have hparam {K : ℝ} (hK : max 256 (3 * (J : ℝ)) ≤ K) (hle : K ≤ C₀) :
      p ^ 2 * γ * blockLength γ ≤ K⁻¹ :=
    hpγ.trans (inv_anti₀ ((by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left _ _).trans hK)) hle)
  have Hσ' := Hσ γ hγ (hγle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))) p hp
    (hparam hCσ ((le_max_left _ _).trans (le_max_left _ _))) M hs hr
  have He' := He γ hγ (hγle.trans ((min_le_right _ _).trans (min_le_right _ _))) p hp
    (hparam hCe (le_max_right _ _)) M hs hr
  have Hr' := Hr γ hγ (hγle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))) p hp
    (hparam hCr ((le_max_right _ _).trans (le_max_left _ _))) M hs hr L q t hq hqt ht ζ hζ hζmass hζmoment'
  have hηmoment : eLpNorm' (fun ω ↦ ENNReal.ofReal (euclideanNorm (η ω))) (32 * t) M.P.toMeasure
      ≤ ENNReal.ofReal Ds := by
    simpa only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self, hnorm] using
      Hs M.P.toMeasure C₀ γ p t ((le_max_left _ _).trans hC₀) hγ (hγle.trans hγ₀') hp
        hpγ ht₁ ht η ξ hη (by rw [hnorm, hξ]) (by simpa only [hnorm] using hslope)
  have hηmeas : AEStronglyMeasurable (fun ω ↦ ENNReal.ofReal (euclideanNorm (η ω))) M.P.toMeasure :=
    (ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (Provider.Diffusivity.Corrector.continuous_euclideanNorm.measurable.comp_aemeasurable hη)).aestronglyMeasurable
  have hηmoment' : eLpNorm' (fun ω ↦ ENNReal.ofReal (euclideanNorm (η ω))) (2 * (4 * t)) M.P.toMeasure
      ≤ ENNReal.ofReal Ds :=
    (eLpNorm'_le_eLpNorm'_of_exponent_le (by linarith) (by linarith) _ hηmeas).trans hηmoment
  have hjm : j ≤ m := hx'.elim (fun h ↦ h.2.le) (fun h ↦ h.2.le)
  let W := cube z m
  let s := insert m (Finset.Ioc j (m - 2))
  let c (i : ℤ) := if i = m then z else x
  have hc (i : ℤ) (hi : i ∈ s) :
      L < i ∧ i ≤ m ∧ c i ∈ cube z (m - 2) ∧ cube (c i) i ⊆ W ∧
        ((c i ∈ cube z (m - 2) ∧ i < m) ∨ (c i = z ∧ i = m)) := by
    have hz : z ∈ cube z (m - 2) := by
      rw [Prelim.mem_cube_iff_coord]
      intro k
      rw [sub_self, abs_zero]
      positivity
    rcases Finset.mem_insert.1 hi with rfl | hi
    · simp [c, W, show L < i by omega, hz]
    · have h := Finset.mem_Ioc.1 hi
      have him : i < m := by omega
      have hx' : x ∈ cube z (m - 2) := by
        rcases hx' with hh' | ⟨_, hj'⟩
        · exact hh'.1
        · omega
      simp only [c, ite_eq_right him.ne]
      exact ⟨hLj.trans_lt h.1, him.le, hx', cube_subset_of_mem_inner_two hx' him, Or.inl ⟨hx', him⟩⟩
  choose v hv using fun ω ↦ exists_shellComparisonRemainder_h10 M z m L ω (η ω) ξ
  let S (i : ℤ) := cube (c i) i
  let V (i : ℤ) (hi : i ∈ s) (ω : ℤ → ShellField d) : H1Function (S i) :=
    (v ω).toH1Function.restrict (Model.cube_isDomain (c i) i).1 (hc i hi).2.2.2.1
  have hrep (i : ℤ) (hi : i ∈ s) (ω : ℤ → ShellField d) :
      (V i hi ω).toFun =ᵐ[volume.restrict (S i)]
        shellComparisonRemainder M z m (m - L).toNat ω (η ω) ξ := by
    exact ((Measure.absolutelyContinuous_of_le
      (Measure.restrict_mono_set _ (hc i hi).2.2.2.1)).ae_eq (hv ω))
  have hExists (i : ℤ) (hi : i ∈ s) (ω : ℤ → ShellField d) :
      ∃ H : H1Function (S i), IsWeaklyHarmonicOn (S i) H ∧
        HasZeroTraceDifferenceOn (S i) (V i hi ω) H ∧ (i = m → H.toFun = 0) := by
    by_cases him : i = m
    · subst i
      have hdom : S m = W := by simp [S, c, W]
      refine ⟨0, ?_, hasZeroTraceDifferenceOn_zero_of_representative hdom (V m hi ω) (v ω) rfl rfl, fun _ ↦ rfl⟩
      intro φ
      change ∫ x in S m, vecDot (0 : Vec d) (φ.toH1Function.grad x) = 0
      simp only [vecDot_zero_left, integral_zero]
    · obtain ⟨H, r, hH, hv, hg⟩ := exists_harmonicReplacementPair
        (Algsuperdiff.Section5.Support.isOpenBoundedConvexDomain_cubeSetAt (c i) i) (Model.cube_isDomain (c i) i).2.2 (V i hi ω)
      exact ⟨H, hH, ⟨r, fun y ↦ by rw [hv, sub_add_cancel], fun y ↦ by rw [hg, sub_add_cancel]⟩,
        fun hi ↦ (him hi).elim⟩
  choose H hH htr htop using hExists
  classical
  let R (i : ℤ) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
    if hi : i ∈ s then ENNReal.ofReal ((3 : ℝ) ^ (-i) * normalizedL2On (S i)
      (fun y ↦ V i hi ω y - H i hi ω y)) else 0
  let e (i : ℤ) := Real.sqrt (t * γ) *
      ((3 : ℝ) ^ (-((i - L : ℤ) : ℝ) / (J : ℝ)) + Real.sqrt γ) +
    (blockLength γ : ℝ) ^ 3 * γ * Real.sqrt (t * q)
  have he (i : ℤ) : 0 ≤ e i := by dsimp [e]; positivity
  have hbound (i : ℤ) (hi : i ∈ s) : AEMeasurable (R i) M.P.toMeasure ∧
      (∫⁻ ω, ζ ω * R i ω ^ q ∂M.P.toMeasure) ^ (1 / q) ≤ ENNReal.ofReal (D * e i) := by
    have hi' := hc i hi
    have higap : ((m - i : ℤ) : ℝ) ≤ γ ^ (-1 / 2 : ℝ) := by
      refine le_trans ?_ hshort
      exact_mod_cast (show m - i ≤ 3 * (J : ℤ) * blockLength γ by omega)
    let F (ω : ℤ → ShellField d) :=
      ENNReal.ofReal (vectorNormalizedL2On (S i) (harmonicCubeGrad M z m ω (η ω)))
    let si := Real.sqrt (M.nu / sigmaBar M i)
    have hF : AEMeasurable F M.P.toMeasure := by
      refine ((measurable_harmonicCubeGrad_norm M z m (S i) hi'.2.2.2.1 (hη.mk η)
        hη.measurable_mk).ennreal_ofReal).aemeasurable.congr ?_
      filter_upwards [hη.ae_eq_mk] with ω hω
      dsimp [F]
      rw [hω]
    have hη' : AEMeasurable η M.P.toMeasure.completion :=
      hη.comp_quasiMeasurePreserving (measurePreserving_shellB_completion M.P.toMeasure).quasiMeasurePreserving
    have H₀ := He' z (c i) m i (by omega) (by simpa only [neg_div] using higap) hi'.2.2.2.2 η hη' (4 * t)
      (by linarith) (by linarith only [ht])
    have hG : ENNReal.ofReal si * eLpNorm' F (4 * t) M.P.toMeasure ≤
        ENNReal.ofReal (De * Ds) := by
      have H := le_trans le_self_add (H₀.1.trans H₀.2)
      let Ω := NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure
      let μ : Measure Ω := M.P.toMeasure.completion
      let Z : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (euclideanNorm (η ω))
      have H' : eLpNorm' (fun ω : Ω ↦ ENNReal.ofReal (Real.sqrt (M.nu / sigmaBar M i) *
          vectorNormalizedL2On (S i) (harmonicCubeGrad M z m ω (η ω)))) (4 * t) μ ≤
          ENNReal.ofReal De * eLpNorm' (α := Ω) Z (2 * (4 * t)) μ := by
        simp only [hnorm] at H
        exact H
      have hg : (fun ω : Ω ↦ ENNReal.ofReal (Real.sqrt (M.nu / sigmaBar M i) *
          vectorNormalizedL2On (S i) (harmonicCubeGrad M z m ω (η ω)))) =
          fun ω : Ω ↦ ENNReal.ofReal si * F ω :=
        funext fun _ ↦ ENNReal.ofReal_mul (Real.sqrt_nonneg _)
      rw [hg] at H'
      have hcomF : eLpNorm' (fun ω : Ω ↦ ENNReal.ofReal si * F ω) (4 * t) μ =
          eLpNorm' (fun ω ↦ ENNReal.ofReal si * F ω) (4 * t) M.P.toMeasure :=
        eLpNorm'_ennreal_completion _ (aemeasurable_const.mul hF) _
      have hcomZ : eLpNorm' (α := Ω) Z (2 * (4 * t)) μ =
          eLpNorm' Z (2 * (4 * t)) M.P.toMeasure :=
        eLpNorm'_ennreal_completion _ hηmeas.aemeasurable _
      rw [hcomF, hcomZ, eLpNorm'_ennreal_const_mul hF _ (by linarith)] at H'
      exact H'.trans ((mul_le_mul' le_rfl hηmoment').trans_eq (ENNReal.ofReal_mul hDe.le).symm)
    have hσ := (Hσ' L i (by omega) (by omega)).2.1
    have hpL : 0 < sigmaBar M L := (Annealed.sigmaBar M L).2
    have hpi : 0 < sigmaBar M i := (Annealed.sigmaBar M i).2
    have hscale : Real.sqrt (M.nu / sigmaBar M L) ≤ 2 * Real.sqrt (M.nu / sigmaBar M i) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.sqrt_mul (sq_nonneg _)]
      apply Real.sqrt_le_sqrt
      rw [← mul_div_assoc, div_le_div_iff₀ hpL hpi]
      nlinarith [mul_le_mul_of_nonneg_left hσ M.nu_pos.le]
    have henergy :
        ENNReal.ofReal (Real.sqrt (M.nu / sigmaBar M L)) *
          eLpNorm' (fun ω ↦ ENNReal.ofReal (vectorNormalizedL2On (S i) (harmonicCubeGrad M z m ω (η ω))))
            (4 * t) M.P.toMeasure ≤ ENNReal.ofReal (2 * De * Ds) := by
      refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hscale) le_rfl).trans ?_
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), mul_assoc,
        mul_assoc (2 : ℝ) De Ds, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul' le_rfl hG
    have H := Hr' z (c i) m i hm hm' hshort hi'.1 hi'.2.1 hi'.2.2.1 hi'.2.2.2.1 η hη ξ hξ hslope
      (V i hi) (hrep i hi)
    have hR : (fun ω ↦ ENNReal.ofReal (Maximal.localHarmonicResidual (c i) i (V i hi ω))) =
        R i := by
      funext ω
      simpa only [R, dite_eq_left hi] using
        congrArg ENNReal.ofReal (freshSum_residual_eq (c i) i (hH i hi ω) (htr i hi ω))
    have hRmeas := (aemeasurable_freshSum_residual M z (c i) m i (m - L).toNat
      hi'.2.2.2.1 η hη ξ (V i hi) (hrep i hi)).ennreal_ofReal
    rw [hR] at H hRmeas
    refine ⟨hRmeas, H.trans ?_⟩
    rw [mul_assoc (ENNReal.ofReal Dr * _) _ _]
    refine (add_le_add (mul_le_mul' le_rfl henergy) le_rfl).trans ?_
    have h₁ : 0 ≤ Real.sqrt (t * γ) *
        ((3 : ℝ) ^ (-((i - L : ℤ) : ℝ) / (J : ℝ)) + Real.sqrt γ) := by positivity
    have h₂ : 0 ≤ (blockLength γ : ℝ) ^ 3 * γ * Real.sqrt (t * q) := by positivity
    rw [← ENNReal.ofReal_mul hDr.le, ← ENNReal.ofReal_mul (mul_nonneg hDr.le h₁),
      show Dr * (blockLength γ : ℝ) ^ 3 * γ * Real.sqrt (t * q) =
        Dr * ((blockLength γ : ℝ) ^ 3 * γ * Real.sqrt (t * q)) by ring,
      ← ENNReal.ofReal_add (by positivity) (mul_nonneg hDr.le h₂)]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [D, e]
    nlinarith [mul_nonneg hDr.le h₁, mul_nonneg (by positivity : 0 ≤ Dr * (2 * De * Ds)) h₂]
  have hpoint (ω : ℤ → ShellField d) : Y ω ≤ (Real.toNNReal Dchain : ℝ≥0∞) * ∑ i ∈ s, R i ω := by
    let H' (i : ℤ) (y : Vec d) :=
      if hi : i ∈ s then H i hi ω y else 0
    have hvMem := (v ω).toH1Function.memL2
    have hH' (i : ℤ) (hi : i ∈ Finset.Ioc j (m - 2)) : MemLp (H' i) 2 (volume.restrict (cube x i)) ∧
        Provider.Diffusivity.Corrector.IsWeaklyHarmonicOn (cube x i) (H' i) := by
      have hi' : i ∈ s := Finset.mem_insert_of_mem hi
      have hic : c i = x := ite_eq_right (by have := Finset.mem_Ioc.1 hi; omega)
      have HS : S i = cube x i := congrArg (fun y ↦ cube y i) hic
      have heq : H' i = (H i hi' ω).toFun := funext fun y ↦ dite_eq_left hi'
      rw [heq, ← HS]
      exact ⟨(H i hi' ω).memL2, Provider.Diffusivity.Corrector.isWeaklyHarmonicOn_of_forall_h10Function_integral_vecDot_grad_eq_zero
        (Model.cube_isDomain (c i) i).1 _ (hH i hi' ω)⟩
    have hb := Hchain z x m j hx' (v ω).toH1Function.toFun H' hvMem hH'
    have hsub : cube x j ⊆ W := by
      rcases hx' with h | ⟨rfl, rfl⟩
      · exact cube_subset_of_mem_inner_two h.1 h.2
      · exact le_rfl
    have hAE := (Measure.absolutelyContinuous_of_le (Measure.restrict_mono_set volume hsub)).ae_eq (hv ω)
    have hosc : Y ω = ENNReal.ofReal (oscillationScaled j (cube x j) (v ω).toH1Function.toFun) := by
      have hm := integral_congr_ae hAE
      simp only [Y, oscillationScaled, volumeAverage, ← hm]
      congr 2
      apply Schauder.normalizedL2On_congr_ae
      exact hAE.symm.sub (Filter.EventuallyEq.rfl)
    rw [hosc]
    refine (ENNReal.ofReal_le_ofReal hb).trans_eq ?_
    rw [ENNReal.ofReal_mul hDchain.le, ENNReal.ofNNReal_toNNReal]
    congr 1
    have hm' : m ∉ Finset.Ioc j (m - 2) := by simp
    rw [show s = insert m (Finset.Ioc j (m - 2)) from rfl, Finset.sum_insert hm',
      ENNReal.ofReal_add (mul_nonneg (by positivity) (normalizedL2On_nonneg _ _))
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg (by positivity) (normalizedL2On_nonneg _ _))]
    congr 1
    · have hi : m ∈ s := Finset.mem_insert_self _ _
      simp only [R, dite_eq_left hi, htop m hi ω rfl, Pi.zero_apply, sub_zero]
      have HS : S m = W := by simp [S, c, W]
      change ENNReal.ofReal ((3 : ℝ) ^ (-m) * normalizedL2On W (v ω).toH1Function.toFun) =
        ENNReal.ofReal ((3 : ℝ) ^ (-m) * normalizedL2On (S m) (v ω).toH1Function.toFun)
      rw [HS]
    · apply Finset.sum_congr rfl
      intro i hi
      have hi' : i ∈ s := Finset.mem_insert_of_mem hi
      have hic : c i = x := ite_eq_right (by have := Finset.mem_Ioc.1 hi; omega)
      simp only [R, H', dite_eq_left hi', S, hic]
      rfl
  calc
    _ ≤ (Real.toNNReal Dchain : ℝ≥0∞) * ∑ i ∈ s, (∫⁻ ω, ζ ω * R i ω ^ q ∂M.P.toMeasure) ^ (1 / q) :=
      weighted_lintegral_le_finset_sum_of_le _ ζ (aemeasurable_lowerShell_weight M L hζ) hq s Y R _
        (fun i hi ↦ (hbound i hi).1) hpoint
    _ ≤ ENNReal.ofReal Dchain * ∑ i ∈ s, ENNReal.ofReal (D * e i) :=
      mul_le_mul' le_rfl (Finset.sum_le_sum fun i hi ↦ (hbound i hi).2)
    _ = ENNReal.ofReal (Dchain * (D * (e m + ∑ i ∈ Finset.Ioc j (m - 2), e i))) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg hD.le (he i)),
        ← Finset.mul_sum, ← ENNReal.ofReal_mul hDchain.le, show s = insert m (Finset.Ioc j (m - 2)) from rfl,
        Finset.sum_insert (by simp : m ∉ Finset.Ioc j (m - 2))]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have h := HG (blockLength γ : ℝ) γ q t hh hγ hq ht₁ L j m hLj hjm (by exact_mod_cast hm')
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hD.le) hDchain.le).trans ?_
      calc
        _ = Dchain * D * G * Real.sqrt (t * γ) * (3 : ℝ) ^ (-((j - L : ℤ) : ℝ) / J) +
            Dchain * D * G * (blockLength γ : ℝ) ^ 4 * γ * Real.sqrt (t * q) := by ring
        _ ≤ _ := by gcongr <;> exact le_max_right _ _

include e_local_fresh_comparison e_local_energy_osc in
/-- The uniform oscillation estimate on the completed shell law, including
measurability of the remainder oscillation. -/
theorem weighted_fresh_oscillation_completion_le_of_inputs
    (hd : 2 ≤ d) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hJ : 64 ≤ J) :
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
      (∫⁻ ω, (ENNReal.ofReal (ζ ω)) ^ (2 : ℝ) ∂μ) ≤ ENNReal.ofReal (Cζ ^ t) →
    ∀ (z x : Vec d) (m j : ℤ), 1 ≤ m - L → m - L ≤ 3 * (J : ℤ) * blockLength γ →
      3 * (J : ℝ) * blockLength γ ≤ γ ^ (-(1 / 2 : ℝ)) →
      ((x ∈ cube z (m - 2) ∧ L ≤ j ∧ j < m) ∨ (x = z ∧ j = m)) →
    ∀ (η : (ℤ → ShellField d) → Vec d), AEMeasurable η M.P.toMeasure →
    ∀ ξ : Vec d, vecNorm ξ = 1 →
      (∫⁻ ω, (ENNReal.ofReal (vecNorm (η ω - ξ))) ^ (32 * t) ∂M.P.toMeasure) ^
        (1 / (32 * t)) ≤ ENNReal.ofReal (Cη * Real.sqrt (t * γ * blockLength γ)) →
    let w := fun ω y ↦ harmonicCubeFun M z m ω (η ω) y -
      freshSolutionFun M z m (m - L).toNat ω ξ y - vecDot (η ω - ξ) y
    let Y := fun ω ↦ ENNReal.ofReal (oscillationScaled j (cube x j) (w ω))
    AEMeasurable Y μ ∧
    (∫⁻ ω, ENNReal.ofReal (ζ ω) * (Y ω) ^ q ∂μ) ^ (1 / q) ≤
      ENNReal.ofReal (C * Real.sqrt (t * γ) * (3 : ℝ) ^ (-((j - L : ℤ) : ℝ) / J) +
        C * (blockLength γ : ℝ) ^ 4 * γ * Real.sqrt (t * q)) := by
  obtain ⟨C₀, hC₀, H⟩ := weighted_fresh_oscillation_uniform_le_of_inputs d J cstar
    e_local_fresh_comparison e_local_energy_osc hd hcstar hJ
  refine ⟨C₀, hC₀, ?_⟩
  intro A Cη Cζ hA hCη hCζ
  obtain ⟨C, γ₀, hC, hγ₀, hγ₀', H⟩ := H A Cζ Cη hA hCζ hCη
  refine ⟨C, γ₀, hC, hγ₀, hγ₀', ?_⟩
  intro γ hγ hsmall p hp hpγ M hs hr L q t hq hqt ht μ ζ _ hζ hmass hmoment
    z x m j hm hm' hshort hx η hη ξ hξ hslope w Y
  have hsub : cube x j ⊆ cube z m := by
    rcases hx with h | ⟨rfl, rfl⟩
    · exact cube_subset_of_mem_inner_two h.1 h.2.2
    · exact le_rfl
  have hY : AEMeasurable Y M.P.toMeasure :=
    (aemeasurable_shellComparison_oscillation M z x m j (m - L).toNat hsub η hη ξ).ennreal_ofReal
  refine ⟨hY.comp_quasiMeasurePreserving
    (measurePreserving_shellB_completion M.P.toMeasure).quasiMeasurePreserving, ?_⟩
  have hmass' := (Slopes.remainder_lintegral_completion_eq M.P.toMeasure
    (fun ω ↦ ENNReal.ofReal (ζ ω))).symm.trans hmass
  have hmoment' := (Slopes.remainder_lintegral_completion_eq M.P.toMeasure
    (fun ω ↦ ENNReal.ofReal (ζ ω) ^ (2 : ℝ))).symm.le.trans hmoment
  rw [Slopes.remainder_lintegral_completion_eq M.P.toMeasure (fun ω ↦ ENNReal.ofReal (ζ ω) * Y ω ^ q)]
  let ζ' := fun ω ↦ max 0 (ζ ω)
  have he (ω : ℤ → ShellField d) : ENNReal.ofReal (ζ' ω) = ENNReal.ofReal (ζ ω) := by
    simp [ζ', ENNReal.ofReal_max]
  have hLj : L ≤ j := hx.elim (fun h ↦ h.2.1) (fun h ↦ by omega)
  have hx' : (x ∈ cube z (m - 2) ∧ j < m) ∨ (x = z ∧ j = m) :=
    hx.imp (fun h ↦ ⟨h.1, h.2.2⟩) id
  have h := H γ hγ hsmall p hp hpγ M hs hr z x m L j hm hm' hshort hLj hx' q t hq hqt ht
    ζ' (fun _ ↦ le_max_left _ _) (measurable_const.max hζ)
    (by simpa only [he] using hmass') (by simpa only [he] using hmoment')
    η hη ξ hξ hslope
  simpa only [he] using h

end

end AZCondensed.Local
