module

public import AZCondensed.Defs.Interface.ShellTensor
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import Homogenization.Sobolev.Foundations.EuclideanL2CZ
import AZCondensed.Fresh.Covariance2.LimitComparison
import AZCondensed.Fresh.Covariance2.LimitCentring
import AZCondensed.Fresh.Covariance2.LimitEquations
import AZCondensed.Fresh.Covariance2.StationaryRepresentative
import AZCondensed.Fresh.Covariance.StationaryTrace
import AZCondensed.Fresh.Covariance.Correlation
import AZCondensed.Fresh.Covariance.Square
import AZCondensed.Fresh.StationaryGradient.Translation
import Algsuperdiff.Section5.Support.VecGauge
import Mathlib.MeasureTheory.Function.L2Space
import AZCondensed.Fresh.Covariance.ShellSigma
import Algsuperdiff.Section3.Cutoff.Symmetry
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicGreen

/-! Vanishing trace and transpose divergence of the infinite-volume unit shell. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form Filter Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AZCondensed.Fresh.Covariance
open Book.Ch02
open scoped ENNReal Topology Matrix.Norms.Elementwise RealInnerProductSpace

namespace AZCondensed

variable {d : ℕ} [NeZero d]

section

variable
    (e_g_fm_nested :
      ∃ C : ℝ, 0 < C ∧
      ∀ (γ cstar : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (z : Vec d) (m k : ℤ), k ≤ m →
      ∀ x : cube z m,
      (∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x.1 - a)) →
      ∀ (N : ℤ) (hQ : cube z m ⊆ cube (0 : Vec d) N),
      ∀ q : ℝ, 1 ≤ q →
      AEStronglyMeasurable (fun ω ↦ oneShellTensorAt 0 N (ω k) ⟨x.1, hQ x.2⟩ - oneShellTensorAt z m (ω k) x) M.P.toMeasure ∧
      eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm (oneShellTensorAt 0 N (ω k) ⟨x.1, hQ x.2⟩ - oneShellTensorAt z m (ω k) x))
        (ENNReal.ofReal q) M.P.toMeasure ≤
        ENNReal.ofReal (C * Real.sqrt q * (3 : ℝ) ^ (γ * k) *
          (3 : ℝ) ^ (-(d : ℝ) * ((m : ℝ) - k) / 2)))
    (e_g_fresh_one_shell :
      ∃ C : ℝ, 0 < C ∧
      ∀ (γ cstar : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (z : Vec d) (m k : ℤ), k ≤ m →
      ∀ x : cube z m,
      (∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x.1 - a)) →
      ∀ q : ℝ, 1 ≤ q →
      AEStronglyMeasurable (fun ω ↦ oneShellTensorAt z m (ω k) x) M.P.toMeasure ∧
      eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm (oneShellTensorAt z m (ω k) x))
        (ENNReal.ofReal q) M.P.toMeasure ≤
        ENNReal.ofReal (C * Real.sqrt q * (3 : ℝ) ^ (γ * k)))
    (l_app_shell_centred_measurable :
      ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (z : Vec d) (m k : ℤ), k ≤ m → ∀ x : cube z m,
        Measurable (fun j : ShellField d ↦ oneShellTensorAt z m j x) ∧
        Integrable (fun ω : ℤ → ShellField d ↦ oneShellTensorAt z m (ω k) x) M.P.toMeasure ∧
        (∫ ω : ℤ → ShellField d, oneShellTensorAt z m (ω k) x ∂M.P.toMeasure) = 0)

include e_g_fm_nested e_g_fresh_one_shell l_app_shell_centred_measurable in
private theorem covariance_shell_limit_readout
    (γ cstar : ℝ) (M : ABKModel d) (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M)
    (W : (ℤ → ShellField d) → Vec d → Mat d)
    (hW : ∀ᵐ ω ∂M.P.toMeasure, Continuous (W ω) ∧
      ∀ K : Set (Vec d), IsCompact K → ∀ ε > (0 : ℝ),
        ∀ᶠ n : ℕ in atTop, ∀ x : cube (0 : Vec d) (n : ℤ), x.1 ∈ K →
          dist (oneShellTensorAt 0 n (ω 0) x) (W ω x.1) < ε) :
    ∃ H : ShellField d → Mat d, Measurable H ∧
      MemLp (fun ω : ℤ → ShellField d ↦ H (ω 0)) 2 M.P.toMeasure ∧
      (∫ ω : ℤ → ShellField d, H (ω 0) ∂M.P.toMeasure) = 0 ∧
      ∀ᵐ ω ∂M.P.toMeasure, ∀ x, H (ShellField.translate x (ω 0)) = W ω x := by
  let μ := M.P.toMeasure
  obtain ⟨h₂, h₀, F, hF, hF₀⟩ :=
    one_shell_limit_centered_measurable_of_inputs e_g_fm_nested e_g_fresh_one_shell
      l_app_shell_centred_measurable γ cstar M hM hR W hW 0
  have hS := one_shell_limit_stationary_of_inputs e_g_fm_nested γ cstar M hM hR W hW
  have hpt (x : Vec d) : (fun ω ↦ W ω x) =ᵐ[μ] (fun ω ↦ F (ShellField.translate x (ω 0))) := by
    have mp : MeasurePreserving (ShellField.translateSequence x) μ μ :=
      ⟨ShellField.measurable_translateSequence x, Cutoff.sequenceLaw_stationary M x⟩
    filter_upwards [hS x, mp.quasiMeasurePreserving.ae hF₀] with ω hs hf
    exact hs.trans hf
  obtain ⟨H, hH, hpath⟩ := exists_shell_readout_realizing_continuous_paths M hF
    (hW.mono fun _ h ↦ h.1) hpt
  have hH₀ : (fun ω : ℤ → ShellField d ↦ H (ω 0)) =ᵐ[μ] (fun ω ↦ W ω 0) := by
    filter_upwards [hpath] with ω hω
    have hzero : ShellField.translate 0 (ω 0) = ω 0 := by
      apply ShellField.ext
      intro x
      simp only [ShellField.translate_apply, add_zero]
    simpa only [hzero] using hω 0
  have hH₂ := h₂.ae_eq hH₀.symm
  exact ⟨H, hH, hH₂, (integral_congr_ae hH₀).trans h₀, hpath⟩

include e_g_fm_nested e_g_fresh_one_shell l_app_shell_centred_measurable in
/-- Lemma 4.3 (trace zero). The infinite-volume unit-shell field is traceless and its transpose is
divergence-free, simultaneously in space almost surely. -/
theorem one_shell_limit_trace_zero_of_inputs
    (e_fr_weak : ∀ (z : Vec d) (m : ℤ) (j : ShellField d) (e : Vec d)
      (ψ : ZeroTraceSobolev (cube z m)),
      (∫ x in cube z m, vecDot (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient ψ) x)
        (matVecMul (oneShellTensor z m j x) e)) =
        -(∫ x in cube z m, vecDot (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient ψ) x)
          (matVecMul (j x) e)))
    (γ cstar : ℝ) (M : ABKModel d) (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M)
    (W : (ℤ → ShellField d) → Vec d → Mat d)
    (hW : ∀ᵐ ω ∂M.P.toMeasure, Continuous (W ω) ∧
      ∀ K : Set (Vec d), IsCompact K → ∀ ε > (0 : ℝ),
        ∀ᶠ n : ℕ in atTop, ∀ x : cube (0 : Vec d) (n : ℤ), x.1 ∈ K →
          dist (oneShellTensorAt 0 n (ω 0) x) (W ω x.1) < ε) :
    ∀ᵐ ω ∂M.P.toMeasure,
      (∀ x, (W ω x).trace = 0) ∧
      ∀ (i : Fin d) (ψ : Vec d → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        (∑ a, ∫ x, W ω x i a * euclideanCoordDeriv a ψ x) = 0 := by
  let μ := M.P.toMeasure
  obtain ⟨H, hH, hH₂, hH₀, hpath⟩ :=
    covariance_shell_limit_readout e_g_fm_nested e_g_fresh_one_shell l_app_shell_centred_measurable
      γ cstar M hM hR W hW
  have he (i j : Fin d) : MemLp (fun ω : ℤ → ShellField d ↦ H (ω 0) i j) 2 μ :=
    ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap).comp_memLp' hH₂
  have hm (i j : Fin d) : AEStronglyMeasurable[⨆ y : Vec d,
      MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω 0 y) inferInstance]
      (fun ω ↦ H (ω 0) i j) μ :=
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      (hH.comp (measurable_zeroShell_pointSigma d)))).aestronglyMeasurable
  have hm₀ (i j : Fin d) : (∫ ω : ℤ → ShellField d, H (ω 0) i j ∂μ) = 0 := by
    let L : Mat d →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
    change (∫ ω, L (H (ω 0)) ∂μ) = 0
    exact (L.integral_comp_comm (hH₂.integrable (by norm_num))).trans
      ((congrArg L hH₀).trans (map_zero L))
  have hEq := one_shell_limit_distributional_equations_of_inputs e_fr_weak M W hW
  have hp := ae_trace_eq_zero_and_div_transpose_of_shell_curl_div M hM.2.2 H he hm hm₀
  have ht := hp (by
    filter_upwards [hpath, hEq, hW] with ω hω hEqω hw
    dsimp only
    have h : ∀ x, H (ShellField.translateSequence x ω 0) = W ω x := hω
    simp_rw [h]
    exact ⟨hw.1, hEqω⟩)
  filter_upwards [ht, hpath] with ω hω h
  dsimp only at hω
  have heq : ∀ x, H (ShellField.translateSequence x ω 0) = W ω x := h
  simp_rw [heq] at hω
  exact hω

variable (e_g_fresh_one_shell_increment :
      ∃ C : ℝ, 0 < C ∧
      ∀ (γ cstar : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (z : Vec d) (m k : ℤ), k ≤ m →
      ∀ x y : cube z m,
      (∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x.1 - a)) →
      (∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (y.1 - a)) →
      ∀ q : ℝ, 1 ≤ q →
      AEStronglyMeasurable (fun ω ↦ oneShellTensorAt z m (ω k) x - oneShellTensorAt z m (ω k) y) M.P.toMeasure ∧
      eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm (oneShellTensorAt z m (ω k) x - oneShellTensorAt z m (ω k) y))
        (ENNReal.ofReal q) M.P.toMeasure ≤
        ENNReal.ofReal (C * Real.sqrt q * (3 : ℝ) ^ (γ * k) * (3 : ℝ) ^ (-k) *
          Book.Ch02.vecNorm (x.1 - y.1)))

include e_g_fm_nested e_g_fresh_one_shell l_app_shell_centred_measurable e_g_fresh_one_shell_increment in
/-- Lemma 4.3 (correlation constant). The matrix correlation is constant in space and has zero
distributional derivative in each direction. -/
theorem one_shell_limit_correlation_constant_of_inputs
    (e_fr_weak : ∀ (z : Vec d) (m : ℤ) (j : ShellField d) (e : Vec d)
      (ψ : ZeroTraceSobolev (cube z m)),
      (∫ x in cube z m, vecDot (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient ψ) x)
        (matVecMul (oneShellTensor z m j x) e)) =
        -(∫ x in cube z m, vecDot (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient ψ) x)
          (matVecMul (j x) e)))
    (γ cstar : ℝ) (M : ABKModel d) (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M)
    (W : (ℤ → ShellField d) → Vec d → Mat d)
    (hW : ∀ᵐ ω ∂M.P.toMeasure, Continuous (W ω) ∧
      ∀ K : Set (Vec d), IsCompact K → ∀ ε > (0 : ℝ),
        ∀ᶠ n : ℕ in atTop, ∀ x : cube (0 : Vec d) (n : ℤ), x.1 ∈ K →
          dist (oneShellTensorAt 0 n (ω 0) x) (W ω x.1) < ε) :
    ∀ i j : Fin d, let K (x : Vec d) := ∫ ω, (W ω 0 * W ω x) i j ∂M.P.toMeasure
      (∀ x, K x = K 0) ∧
        ∀ l (φ : Vec d → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          (∫ x, K x * euclideanCoordDeriv l φ x) = 0 := by
  let μ := M.P.toMeasure
  obtain ⟨H, hH, hH₂, _, hpath⟩ :=
    covariance_shell_limit_readout e_g_fm_nested e_g_fresh_one_shell l_app_shell_centred_measurable
      γ cstar M hM hR W hW
  let G (x : Vec d) (ω : ℤ → ShellField d) := H (ShellField.translateSequence x ω 0)
  have he (x : Vec d) : (fun ω ↦ G x ω) =ᵐ[μ] (fun ω ↦ W ω x) :=
    hpath.mono fun ω hω ↦ hω x
  have hmp (x : Vec d) : MeasurePreserving (ShellField.translateSequence x) μ μ :=
    ⟨ShellField.measurable_translateSequence x, Cutoff.sequenceLaw_stationary M x⟩
  have hzero (j : ShellField d) : ShellField.translate 0 j = j := by
    apply ShellField.ext
    intro x
    simp only [ShellField.translate_apply, add_zero]
  have hG₀ (ω : ℤ → ShellField d) : G 0 ω = H (ω 0) := congrArg H (hzero (ω 0))
  have h₂ (x : Vec d) (i j : Fin d) : MemLp (fun ω ↦ G x ω i j) 2 μ :=
    ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap).comp_memLp'
      (hH₂.comp_measurePreserving (hmp x))
  have hb (i j : Fin d) : ∃ B : ℝ, ∀ x, (∫ ω, G x ω i j ^ 2 ∂μ) ≤ B := by
    let f (ω : ℤ → ShellField d) := H (ω 0) i j ^ 2
    have hf : Measurable f := (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      (hH.comp (ShellField.measurable_shellCoordinate 0)))).pow_const _)
    refine ⟨∫ ω, f ω ∂μ, fun x ↦ le_of_eq ?_⟩
    have hm := integral_map (μ := μ) (hmp x).measurable.aemeasurable hf.aestronglyMeasurable
    rw [(hmp x).map_eq] at hm
    exact hm.symm
  have hj (i j : Fin d) :
      AEStronglyMeasurable (fun p : Vec d × (ℤ → ShellField d) ↦ G p.1 p.2 i j)
        (volume.prod μ) := by
    have h : Measurable (fun p : Vec d × (ℤ → ShellField d) ↦
        ShellField.translate p.1 (p.2 0)) := measurable_shell_translate_joint.comp
      (measurable_fst.prodMk ((ShellField.measurable_shellCoordinate 0).comp measurable_snd))
    exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      (hH.comp h))).aestronglyMeasurable
  have hrev (x : Vec d) (i j a b : Fin d) :
      (∫ ω, G 0 ω i j * G x ω a b ∂μ) = ∫ ω, G (-x) ω i j * G 0 ω a b ∂μ := by
    simp only [hG₀]
    exact integral_shell_correlation_reverse M (fun s ↦ H s i j) (fun s ↦ H s a b)
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hH))
      ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp hH)) x
  have hcurl := one_shell_limit_distributional_equations_of_inputs e_fr_weak M W hW
  have htrace := one_shell_limit_trace_zero_of_inputs e_g_fm_nested e_g_fresh_one_shell
    l_app_shell_centred_measurable e_fr_weak γ cstar M hM hR W hW
  obtain ⟨C, hC, hi⟩ := one_shell_limit_increment_of_inputs e_g_fresh_one_shell_increment
  let L (i j : Fin d) (x : Vec d) : Lp ℝ 2 μ := (h₂ x i j).toLp (fun ω ↦ G x ω i j)
  have hL (i j : Fin d) : Continuous (L i j) := by
    apply (show LipschitzWith ⟨C * Real.sqrt d, by positivity⟩ (L i j) from ?_).continuous
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have hbd : eLpNorm (fun ω ↦ G x ω i j - G y ω i j) 2 μ ≤
        ENNReal.ofReal (C * vecNorm (x - y)) := by
      have hh := eLpNorm_mono_ae_real (p := (2 : ℝ≥0∞))
        ((h₂ x i j).aestronglyMeasurable.sub (h₂ y i j).aestronglyMeasurable)
        (g := fun ω ↦ matrixOperatorNorm (W ω x - W ω y)) (by
          filter_upwards [he x, he y] with ω hx hy
          change ‖G x ω i j - G y ω i j‖ ≤ _
          rw [hx, hy, Real.norm_eq_abs]
          exact abs_entry_le_matrixOperatorNorm (W ω x - W ω y) i j)
      exact hh.trans (hi γ cstar M hM hR W hW x y).2
    rw [dist_eq_norm]
    change ‖(h₂ x i j).toLp _ - (h₂ y i j).toLp _‖ ≤ _
    rw [← MemLp.toLp_sub, Lp.norm_toLp]
    calc
      _ ≤ C * vecNorm (x - y) := by
        change (eLpNorm (fun ω ↦ G x ω i j - G y ω i j) 2 μ).toReal ≤ _
        simpa only [ENNReal.toReal_ofReal (mul_nonneg hC.le (vecNorm_nonneg _))] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hbd
      _ ≤ (C * Real.sqrt d) * dist x y := by
        rw [dist_eq_norm, mul_assoc]
        exact mul_le_mul_of_nonneg_left (Algsuperdiff.Section5.Support.vecNorm_le_sqrt_dim_mul_norm _) hC.le
  have hcont (i j : Fin d) : Continuous (fun x ↦ ∫ ω, (G 0 ω * G x ω) i j ∂μ) := by
    have hh (x : Vec d) : (∫ ω, (G 0 ω * G x ω) i j ∂μ) =
        ∑ k, inner ℝ (L i k 0) (L k j x) := by
      simp only [Matrix.mul_apply]
      have hi' (k : Fin d) : Integrable (fun ω ↦ G 0 ω i k * G x ω k j) μ :=
        (h₂ 0 i k).integrable_mul (h₂ x k j)
      rw [integral_finsetSum _ (fun k _ ↦ hi' k)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(h₂ 0 i k).coeFn_toLp, (h₂ x k j).coeFn_toLp] with ω h₁ h₂'
      change _ = inner ℝ (L i k 0 ω) (L k j x ω)
      change _ = L k j x ω * L i k 0 ω
      exact (mul_comm _ _).trans (congrArg₂ (· * ·) h₂'.symm h₁.symm)
    simp_rw [hh]
    exact continuous_finsetSum _ fun k _ ↦ continuous_const.inner (hL k j)
  have hconst := integral_matrix_mul_eq_of_curl_div_transpose G hj h₂ hb hrev
    (by
      filter_upwards [hcurl, hpath] with ω hω heq
      simp_rw [show ∀ x, G x ω = W ω x from heq]
      exact hω.1)
    (by
      filter_upwards [htrace, hpath] with ω hω heq
      simp_rw [show ∀ x, G x ω = W ω x from heq]
      exact hω.2) hcont
  intro i j
  dsimp only
  have hK (x : Vec d) : (∫ ω, (W ω 0 * W ω x) i j ∂μ) = ∫ ω, (W ω 0 * W ω 0) i j ∂μ := by
    have ha (y : Vec d) : (∫ ω, (W ω 0 * W ω y) i j ∂μ) = ∫ ω, (G 0 ω * G y ω) i j ∂μ := by
      apply integral_congr_ae
      filter_upwards [he 0, he y] with ω h₁ h₂'
      rw [h₁, h₂']
    rw [ha x, ha 0]
    exact hconst x i j
  refine ⟨hK, fun l φ hφ hc ↦ ?_⟩
  have hpair : (∫ x, (∫ ω, (W ω 0 * W ω x) i j ∂μ) * euclideanCoordDeriv l φ x) =
      (∫ ω, (W ω 0 * W ω 0) i j ∂μ) * ∫ x, euclideanCoordDeriv l φ x := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ congrArg (· * euclideanCoordDeriv l φ x) (hK x))
  rw [hpair]
  have hh := Algsuperdiff.Section3.Provider.Diffusivity.Corrector.integral_mul_euclideanCoordDeriv_eq_neg_of_contDiff_one
    (u := fun _ ↦ (1 : ℝ)) contDiff_const (hφ.of_le (by simp)) hc l
  have h0 : (∫ x, euclideanCoordDeriv l φ x) = 0 := by
    simpa [euclideanCoordDeriv] using hh
  rw [h0, mul_zero]

include e_g_fm_nested e_g_fresh_one_shell l_app_shell_centred_measurable e_g_fresh_one_shell_increment in
/-- Lemma 4.3 (square zero). The expected square of the infinite-volume unit-shell matrix at the
origin vanishes. -/
theorem one_shell_limit_integral_square_zero_of_inputs
    (e_fr_weak : ∀ (z : Vec d) (m : ℤ) (j : ShellField d) (e : Vec d)
      (ψ : ZeroTraceSobolev (cube z m)),
      (∫ x in cube z m, vecDot (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient ψ) x)
        (matVecMul (oneShellTensor z m j x) e)) =
        -(∫ x in cube z m, vecDot (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient ψ) x)
          (matVecMul (j x) e)))
    (γ cstar : ℝ) (M : ABKModel d) (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M)
    (W : (ℤ → ShellField d) → Vec d → Mat d)
    (hW : ∀ᵐ ω ∂M.P.toMeasure, Continuous (W ω) ∧
      ∀ K : Set (Vec d), IsCompact K → ∀ ε > (0 : ℝ),
        ∀ᶠ n : ℕ in atTop, ∀ x : cube (0 : Vec d) (n : ℤ), x.1 ∈ K →
          dist (oneShellTensorAt 0 n (ω 0) x) (W ω x.1) < ε) :
    (∫ ω, W ω 0 * W ω 0 ∂M.P.toMeasure) = 0 := by
  let μ := M.P.toMeasure
  obtain ⟨H, hH, hH₂, hH₀, hpath⟩ :=
    covariance_shell_limit_readout e_g_fm_nested e_g_fresh_one_shell l_app_shell_centred_measurable
      γ cstar M hM hR W hW
  have hz (s : ShellField d) : ShellField.translate 0 s = s := by
    apply ShellField.ext
    intro x
    simp only [ShellField.translate_apply, add_zero]
  have he (x : Vec d) : (fun ω : ℤ → ShellField d ↦ H (ShellField.translateSequence x ω 0)) =ᵐ[μ]
      (fun ω ↦ W ω x) := hpath.mono fun _ h ↦ h x
  have he₀ : (fun ω : ℤ → ShellField d ↦ H (ω 0)) =ᵐ[μ] (fun ω ↦ W ω 0) := by
    simpa only [ShellField.translateSequence_apply, hz] using he 0
  have hconst := one_shell_limit_correlation_constant_of_inputs e_g_fm_nested e_g_fresh_one_shell
    l_app_shell_centred_measurable e_g_fresh_one_shell_increment e_fr_weak γ cstar M hM hR W hW
  have h₂ (i j : Fin d) : MemLp (fun ω : ℤ → ShellField d ↦ H (ω 0) i j) 2 μ :=
    ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap).comp_memLp' hH₂
  have hm (i j : Fin d) : AEStronglyMeasurable[⨆ y : Vec d,
      MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω 0 y) inferInstance]
      (fun ω ↦ H (ω 0) i j) μ :=
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      (hH.comp (measurable_zeroShell_pointSigma d)))).aestronglyMeasurable
  have hm₀ (i j : Fin d) : (∫ ω : ℤ → ShellField d, H (ω 0) i j ∂μ) = 0 := by
    let L : Mat d →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
    change (∫ ω, L (H (ω 0)) ∂μ) = 0
    exact (L.integral_comp_comm (hH₂.integrable (by norm_num))).trans
      ((congrArg L hH₀).trans (map_zero L))
  have hh (x : Vec d) (i j : Fin d) : (∫ ω : ℤ → ShellField d,
      (H (ω 0) * H (ShellField.translateSequence x ω 0)) i j ∂μ) =
      ∫ ω, (W ω 0 * W ω x) i j ∂μ := by
    apply integral_congr_ae
    filter_upwards [he₀, he x] with ω h₁ h₂'
    rw [h₁, h₂']
  have hP (x : Vec d) (i j : Fin d) :
      (∫ ω : ℤ → ShellField d, (H (ω 0) * H (ShellField.translateSequence x ω 0)) i j ∂μ) =
        ∫ ω : ℤ → ShellField d, (H (ω 0) * H (ω 0)) i j ∂μ := (hh x i j).trans
    ((hconst i j).1 x |>.trans ((hh 0 i j).symm.trans (by
      simp only [ShellField.translateSequence_apply, hz])))
  have hW₂ : MemLp (fun ω ↦ W ω 0) 2 μ := hH₂.ae_eq he₀
  ext i j
  let L : Mat d →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  have hW_entry (i j : Fin d) : MemLp (fun ω ↦ W ω 0 i j) 2 μ :=
    ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap).comp_memLp' hW₂
  have hInt : Integrable (fun ω ↦ W ω 0 * W ω 0) μ := by
    refine Integrable.of_eval fun i ↦ Integrable.of_eval fun j ↦ ?_
    change Integrable (fun ω ↦ ∑ k, W ω 0 i k * W ω 0 k j) μ
    exact integrable_finsetSum _ fun k _ ↦ (hW_entry i k).integrable_mul (hW_entry k j)
  change L (∫ ω, W ω 0 * W ω 0 ∂μ) = 0
  refine (L.integral_comp_comm hInt).symm.trans ((hh 0 i j).symm.trans ?_)
  simpa only [ShellField.translateSequence_apply, hz] using
    integral_shell_matrix_square_eq_zero_of_constant M hM.2.2 H h₂ hm hm₀ hP i j

end

end AZCondensed
