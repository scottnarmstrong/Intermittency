module

public import AZCondensed.Defs.Interface.ShellTensor
public import AZCondensed.Frozen.Defs.IsShellModel
public import Homogenization.Sobolev.Foundations.EuclideanL2CZ
public import Homogenization.Sobolev.WeakDerivatives
import AZCondensed.Fresh.StationaryGradient.Primitive
import AZCondensed.Fresh.Covariance.CubeGeometry
import AZCondensed.Local.Response.GradientDifferentiation
import AZCondensed.Model.Basic.Domains
import AZCondensed.Model.Series.Realization
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The weak curl and divergence equations of the unit-shell limit. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form Filter Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported (shrinkingAverageLimit)
open scoped ENNReal Topology Matrix.Norms.Elementwise

namespace AZCondensed

variable {d : ℕ} [NeZero d]

private theorem covariance_shell_column (m : ℤ) (j : ShellField d) (l : Fin d) :
    ∃ u : H10Function (cube (0 : Vec d) m), ∀ᵐ y ∂volume.restrict (cube (0 : Vec d) m),
      ∀ i, oneShellTensor 0 m j y i l = u.toH1Function.grad y i := by
  let Q := cube (0 : Vec d) m
  have he : ∃ w : ZeroTraceSobolev Q, ∀ y i,
      oneShellTensor 0 m j y i l =
        hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) y i := by
    unfold oneShellTensor
    exact ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨w, hw⟩ := he
  obtain ⟨u, _, hu⟩ := Model.exists_h10Function_of_isOpen (U := Q) (Model.cube_isDomain 0 m).1 w
  refine ⟨u, ?_⟩
  filter_upwards [coeFn_hilbertVectorL2ToVectorL2 u.toH1Function.gradToHilbertVectorL2,
    u.toH1Function.coeFn_gradToHilbertVectorL2] with y hy hy'
  intro i
  rw [hw y i, ← hu, hy, hy']
  rfl

private theorem covariance_shell_entry_memLp (m : ℤ) (j : ShellField d) (i l : Fin d) :
    MemLp (fun y ↦ oneShellTensor 0 m j y i l) 2 (volume.restrict (cube (0 : Vec d) m)) := by
  obtain ⟨u, hu⟩ := covariance_shell_column m j l
  exact (u.toH1Function.grad_memL2 i).ae_eq (hu.mono fun _ hy ↦ (hy i).symm)

omit [NeZero d] in
private theorem covariance_shell_support_eventually {K : Set (Vec d)} (hK : IsCompact K) :
    ∀ᶠ n : ℕ in atTop, K ⊆ cube (0 : Vec d) (n : ℤ) := by
  filter_upwards [Fresh.Covariance.eventually_norm_le_cube_quarter_radius hK.isBounded]
    with n hn y hy
  exact (Fresh.Covariance.mem_cube_and_margin_of_norm_le 0 y n (by
    simpa only [sub_zero] using hn y hy)).1

omit [NeZero d] in
private theorem covariance_integral_restrict_eq {S : Set (Vec d)} (hS : MeasurableSet S)
    {f : Vec d → ℝ} (hf : Function.support f ⊆ S) :
    (∫ y in S, f y) = ∫ y, f y := by
  rw [← integral_indicator hS, Set.indicator_eq_self.2 hf]

private theorem covariance_shell_pairing_tendsto (j : ShellField d) {W : Vec d → Mat d}
    (hW : Continuous W)
    (hlim : ∀ K : Set (Vec d), IsCompact K → ∀ ε > (0 : ℝ),
      ∀ᶠ n : ℕ in atTop, ∀ x : cube (0 : Vec d) (n : ℤ), x.1 ∈ K →
        dist (oneShellTensorAt 0 n j x) (W x.1) < ε)
    (i l : Fin d) {ψ : Vec d → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    Tendsto (fun n : ℕ ↦ ∫ y in cube (0 : Vec d) n, oneShellTensor 0 n j y i l * ψ y)
      atTop (𝓝 (∫ y, W y i l * ψ y)) := by
  let K := tsupport ψ
  let Q (n : ℕ) := cube (0 : Vec d) (n : ℤ)
  let A (n : ℕ) (y : Vec d) := oneShellTensor 0 n j y i l
  let B (y : Vec d) := W y i l
  have hB : Continuous B := (continuous_apply l).comp ((continuous_apply i).comp hW)
  have hQ := covariance_shell_support_eventually hc
  have hA (n : ℕ) := covariance_shell_entry_memLp n j i l
  have hrep (n : ℕ) : ∀ᵐ y ∂volume.restrict K, K ⊆ Q n →
      shrinkingAverageLimit (A n) y = A n y := by
    by_cases hn : K ⊆ Q n
    · have hfin : IsFiniteMeasure (volume.restrict (Q n)) :=
        isFiniteMeasure_restrict.2 (Model.cube_isDomain 0 n).2.1.measure_lt_top.ne
      have ha := Local.Response.shrinkingAverageLimit_ae_eq_on
        (Model.cube_isDomain 0 n).1 ((hA n).integrable (by norm_num))
      exact (ae_restrict_of_ae_restrict_of_subset hn ha).mono fun _ hy _ ↦ hy
    · exact Eventually.of_forall fun _ h ↦ False.elim (hn h)
  have hentry (n : ℕ) (y : Q n) : dist (shrinkingAverageLimit (A n) y.1) (B y.1) ≤
      dist (oneShellTensorAt 0 n j y) (W y.1) := by
    rw [dist_eq_norm, dist_eq_norm]
    exact (norm_le_pi_norm ((oneShellTensorAt 0 n j y - W y.1) i) l).trans
      (norm_le_pi_norm (oneShellTensorAt 0 n j y - W y.1) i)
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hB.continuousOn
  have hdom : Tendsto (fun n ↦ ∫ y in K, A n y * ψ y)
      atTop (𝓝 (∫ y in K, B y * ψ y)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y ↦ (C + 1) * ‖ψ y‖)
    · filter_upwards [hQ] with n hn
      exact ((hA n).aestronglyMeasurable.mono_measure (Measure.restrict_mono hn le_rfl)).mul
        hψ.aestronglyMeasurable
    · filter_upwards [hQ, hlim K hc 1 zero_lt_one] with n hn hn'
      filter_upwards [hrep n, ae_restrict_mem hc.isClosed.measurableSet] with y hy hyK
      have hh := (hentry n ⟨y, hn hyK⟩).trans_lt (hn' _ hyK)
      change dist (shrinkingAverageLimit (A n) y) (B y) < 1 at hh
      rw [hy hn, dist_eq_norm] at hh
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      calc
        ‖A n y‖ ≤ ‖A n y - B y‖ + ‖B y‖ := by
          simpa only [sub_add_cancel] using norm_add_le (A n y - B y) (B y)
        _ ≤ C + 1 := by linarith only [hh, hC y hyK]
    · exact ((hψ.integrable_of_hasCompactSupport hc).norm.restrict).const_mul _
    · filter_upwards [ae_all_iff.2 hrep, ae_restrict_mem hc.isClosed.measurableSet] with y hy hyK
      apply Tendsto.mul_const
      refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
      filter_upwards [hQ, hlim K hc ε hε] with n hn hn'
      have hh := (hentry n ⟨y, hn hyK⟩).trans_lt (hn' _ hyK)
      change dist (shrinkingAverageLimit (A n) y) (B y) < ε at hh
      rwa [hy n hn] at hh
  have hsupport (a : Vec d → ℝ) : Function.support (fun y ↦ a y * ψ y) ⊆ K :=
    fun y hy ↦ subset_closure (fun h ↦ hy (by simp only [h, mul_zero]))
  rw [← covariance_integral_restrict_eq hc.isClosed.measurableSet (hsupport B)]
  exact hdom.congr' (hQ.mono fun n hn ↦
    (covariance_integral_restrict_eq hc.isClosed.measurableSet (hsupport (A n))).trans
      (covariance_integral_restrict_eq (Model.cube_isDomain 0 n).1.measurableSet
        ((hsupport (A n)).trans hn)).symm)

private theorem covariance_shell_curl_test (m : ℤ) (j : ShellField d) (i k l : Fin d)
    {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ cube (0 : Vec d) m) :
    (∫ y in cube (0 : Vec d) m, oneShellTensor 0 m j y i l * euclideanCoordDeriv k φ y) =
      ∫ y in cube (0 : Vec d) m, oneShellTensor 0 m j y k l * euclideanCoordDeriv i φ y := by
  obtain ⟨u, hu⟩ := covariance_shell_column m j l
  have h₁ := u.toH1Function.hasWeakPartialDerivOn i (euclideanCoordDeriv k φ)
    (contDiff_euclideanCoordDeriv hφ k) (hasCompactSupport_euclideanCoordDeriv hc k)
    ((tsupport_euclideanCoordDeriv_subset_tsupport k φ).trans hs)
  have h₂ := u.toH1Function.hasWeakPartialDerivOn k (euclideanCoordDeriv i φ)
    (contDiff_euclideanCoordDeriv hφ i) (hasCompactSupport_euclideanCoordDeriv hc i)
    ((tsupport_euclideanCoordDeriv_subset_tsupport i φ).trans hs)
  change (∫ y in cube (0 : Vec d) m, u.toH1Function y * euclideanCoordSecondDeriv k i φ y) =
    -(∫ y in cube (0 : Vec d) m, u.toH1Function.grad y i * euclideanCoordDeriv k φ y) at h₁
  change (∫ y in cube (0 : Vec d) m, u.toH1Function y * euclideanCoordSecondDeriv i k φ y) =
    -(∫ y in cube (0 : Vec d) m, u.toH1Function.grad y k * euclideanCoordDeriv i φ y) at h₂
  rw [euclideanCoordSecondDeriv_comm_fun hφ k i] at h₁
  calc
    _ = ∫ y in cube (0 : Vec d) m, u.toH1Function.grad y i * euclideanCoordDeriv k φ y :=
      integral_congr_ae (hu.mono fun y hy ↦ by rw [hy i])
    _ = ∫ y in cube (0 : Vec d) m, u.toH1Function.grad y k * euclideanCoordDeriv i φ y :=
      neg_injective (h₁.symm.trans h₂)
    _ = _ := integral_congr_ae (hu.mono fun y hy ↦ by rw [hy k])

/-- Lemma 4.3 (distributional equations). The unit-shell limit has curl-free columns and its sum with the
supplying shell has divergence-free columns, simultaneously for all tests. -/
theorem one_shell_limit_distributional_equations_of_inputs
    (e_fr_weak : ∀ (z : Vec d) (m : ℤ) (j : ShellField d) (e : Vec d)
      (ψ : ZeroTraceSobolev (cube z m)),
      (∫ x in cube z m, vecDot (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient ψ) x)
        (matVecMul (oneShellTensor z m j x) e)) =
        -(∫ x in cube z m, vecDot (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient ψ) x)
          (matVecMul (j x) e)))
    (M : ABKModel d) (W : (ℤ → ShellField d) → Vec d → Mat d)
    (hW : ∀ᵐ ω ∂M.P.toMeasure, Continuous (W ω) ∧
      ∀ K : Set (Vec d), IsCompact K → ∀ ε > (0 : ℝ),
        ∀ᶠ n : ℕ in atTop, ∀ x : cube (0 : Vec d) (n : ℤ), x.1 ∈ K →
          dist (oneShellTensorAt 0 n (ω 0) x) (W ω x.1) < ε) :
    ∀ᵐ ω ∂M.P.toMeasure,
      (∀ (i k l : Fin d) (φ : Vec d → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        (∫ y, W ω y i l * euclideanCoordDeriv k φ y) =
          ∫ y, W ω y k l * euclideanCoordDeriv i φ y) ∧
      (∀ (l : Fin d) (φ : Vec d → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        (∑ k, ∫ y, W ω y k l * euclideanCoordDeriv k φ y) =
          -(∑ k, ∫ y, ω 0 y k l * euclideanCoordDeriv k φ y)) := by
  filter_upwards [hW] with ω hω
  have hp (i k l : Fin d) {φ : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hc : HasCompactSupport φ) :=
    covariance_shell_pairing_tendsto (ω 0) hω.1 hω.2 i l
      (contDiff_euclideanCoordDeriv hf k).continuous (hasCompactSupport_euclideanCoordDeriv hc k)
  constructor
  · intro i k l φ hφ hc
    exact tendsto_nhds_unique_of_eventuallyEq (hp i k l hφ hc) (hp k i l hφ hc)
      ((covariance_shell_support_eventually hc).mono fun n hn ↦
        covariance_shell_curl_test n (ω 0) i k l hφ hc hn)
  · intro l φ hφ hc
    have hsum := tendsto_finsetSum Finset.univ fun k _ ↦ hp k k l hφ hc
    apply tendsto_nhds_unique_of_eventuallyEq hsum tendsto_const_nhds
    filter_upwards [covariance_shell_support_eventually hc] with n hn
    let Q := cube (0 : Vec d) (n : ℤ)
    let u : H10Function Q := H10Function.ofContDiff (Model.cube_isDomain 0 n).1 hφ hc hn
    have hu : (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function u)) :
        Vec d → Vec d) =ᵐ[volume.restrict Q] euclideanGradient φ := by
      rw [ZeroTraceSobolev.gradient_ofH10Function]
      filter_upwards [coeFn_hilbertVectorL2ToVectorL2 u.toH1Function.gradToHilbertVectorL2,
        u.toH1Function.coeFn_gradToHilbertVectorL2] with y hy hy'
      rw [hy, hy']
      rfl
    have h := e_fr_weak 0 n (ω 0) (Pi.single l 1) (ZeroTraceSobolev.ofH10Function u)
    have hpair (J : Vec d → Mat d) :
        (∫ y in Q, vecDot (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient
          (ZeroTraceSobolev.ofH10Function u)) y) (matVecMul (J y) (Pi.single l 1))) =
          ∫ y in Q, ∑ k, J y k l * euclideanCoordDeriv k φ y := by
      apply integral_congr_ae
      filter_upwards [hu] with y hy
      rw [hy, show matVecMul (J y) (Pi.single l 1) = (J y).col l from Matrix.mulVec_single_one _ _]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hpair (oneShellTensor 0 n (ω 0)), hpair (fun y ↦ ω 0 y)] at h
    have htest (k : Fin d) : MemLp (euclideanCoordDeriv k φ) 2 (volume.restrict Q) :=
      ((contDiff_euclideanCoordDeriv hφ k).continuous.memLp_of_hasCompactSupport
        (hasCompactSupport_euclideanCoordDeriv hc k)).restrict Q
    have hleft (k : Fin d) : IntegrableOn
        (fun y ↦ oneShellTensor 0 n (ω 0) y k l * euclideanCoordDeriv k φ y) Q :=
      (covariance_shell_entry_memLp n (ω 0) k l).integrable_mul (htest k)
    have hright (k : Fin d) : IntegrableOn
        (fun y ↦ ω 0 y k l * euclideanCoordDeriv k φ y) Q := by
      have hk : Continuous (fun y ↦ ω 0 y k l) :=
        (continuous_apply l).comp ((continuous_apply k).comp (ω 0).1.1.continuous)
      exact (hk.locallyIntegrable.integrable_smul_right_of_hasCompactSupport
        (contDiff_euclideanCoordDeriv hφ k).continuous
        (hasCompactSupport_euclideanCoordDeriv hc k)).restrict
    rw [integral_finsetSum _ (fun k _ ↦ hleft k), integral_finsetSum _ (fun k _ ↦ hright k)] at h
    rw [h]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦
      covariance_integral_restrict_eq (Model.cube_isDomain 0 n).1.measurableSet ?_
    intro y hy
    apply hn (tsupport_euclideanCoordDeriv_subset_tsupport k φ (subset_closure ?_))
    exact fun h0 : euclideanCoordDeriv k φ y = 0 ↦ hy (mul_eq_zero_of_right _ h0)

/-- Equation (4.24). Every directional column combination of the infinite-volume unit shell is a locally
square-integrable potential gradient with the stated Poisson forcing. -/
theorem one_shell_limit_poisson_of_inputs
    (e_fr_weak : ∀ (z : Vec d) (m : ℤ) (j : ShellField d) (e : Vec d)
      (ψ : ZeroTraceSobolev (cube z m)),
      (∫ x in cube z m, vecDot (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient ψ) x)
        (matVecMul (oneShellTensor z m j x) e)) =
        -(∫ x in cube z m, vecDot (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient ψ) x)
          (matVecMul (j x) e)))
    (M : ABKModel d) (W : (ℤ → ShellField d) → Vec d → Mat d)
    (hW : ∀ᵐ ω ∂M.P.toMeasure, Continuous (W ω) ∧
      ∀ K : Set (Vec d), IsCompact K → ∀ ε > (0 : ℝ),
        ∀ᶠ n : ℕ in atTop, ∀ x : cube (0 : Vec d) (n : ℤ), x.1 ∈ K →
          dist (oneShellTensorAt 0 n (ω 0) x) (W ω x.1) < ε) :
    ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, ∃ w : Vec d → ℝ,
      (∀ K : Set (Vec d), IsCompact K →
        MemLp w 2 (volume.restrict K) ∧
          MemLp (fun x ↦ matVecMul (W ω x) ξ) 2 (volume.restrict K)) ∧
      HasWeakGradientOn univ w (fun x ↦ matVecMul (W ω x) ξ) ∧
      ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        (∫ x, vecDot (euclideanGradient φ x) (matVecMul (W ω x) ξ)) =
          -(∫ x, vecDot (euclideanGradient φ x) (matVecMul (ω 0 x) ξ)) := by
  have he := one_shell_limit_distributional_equations_of_inputs e_fr_weak M W hW
  cases d with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    filter_upwards [he, hW] with ω hω hCW
    intro ξ
    let G (x : Vec (m + 1)) := matVecMul (W ω x) ξ
    have hcJ : Continuous (fun x ↦ ω 0 x) := (ω 0).1.1.continuous
    have hcG : Continuous G := by
      refine continuous_pi fun i ↦ ?_
      change Continuous (fun x ↦ ∑ l, W ω x i l * ξ l)
      exact continuous_finsetSum _ fun l _ ↦
        (((continuous_apply l).comp ((continuous_apply i).comp hCW.1)).mul continuous_const)
    have hentry (A : Vec (m + 1) → Mat (m + 1)) (hA : Continuous A) (i k l : Fin (m + 1))
        {φ : Vec (m + 1) → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
        Integrable (fun x ↦ A x i l * euclideanCoordDeriv k φ x) volume := by
      have h : Continuous (fun x ↦ A x i l) :=
        (continuous_apply l).comp ((continuous_apply i).comp hA)
      exact h.locallyIntegrable.integrable_smul_right_of_hasCompactSupport
        (contDiff_euclideanCoordDeriv hφ k).continuous (hasCompactSupport_euclideanCoordDeriv hc k)
    have hp (A : Vec (m + 1) → Mat (m + 1)) (hA : Continuous A) (i k : Fin (m + 1))
        {φ : Vec (m + 1) → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
        (∫ x, matVecMul (A x) ξ i * euclideanCoordDeriv k φ x) =
          ∑ l, ξ l * ∫ x, A x i l * euclideanCoordDeriv k φ x := by
      change (∫ x, (∑ l, A x i l * ξ l) * euclideanCoordDeriv k φ x) = _
      simp only [Finset.sum_mul]
      simp_rw [show ∀ x l, A x i l * ξ l * euclideanCoordDeriv k φ x =
          ξ l * (A x i l * euclideanCoordDeriv k φ x) from fun _ _ ↦ by ring]
      rw [integral_finsetSum _ (fun l _ ↦ (hentry A hA i k l hφ hc).const_mul (ξ l))]
      simp only [integral_const_mul]
    have hcurl (i k : Fin (m + 1)) (φ : Vec (m + 1) → ℝ)
        (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
        (∫ x, G x i * euclideanCoordDeriv k φ x) =
          ∫ x, G x k * euclideanCoordDeriv i φ x := by
      rw [hp (W ω) hCW.1 i k hφ hc, hp (W ω) hCW.1 k i hφ hc]
      exact Finset.sum_congr rfl fun l _ ↦ congrArg (fun r ↦ ξ l * r) (hω.1 i k l φ hφ hc)
    let w := fun x : Vec (m + 1) ↦ ∫ᶜ y in Path.segment 0 x,
      (ContinuousLinearEquiv.piRing (𝕜 := ℝ) (E := ℝ) (Fin (m + 1))).symm (G y)
    have hw : Continuous w ∧ HasWeakGradientOn univ w G :=
      continuous_weak_curl_segment_primitive hcG hcurl
    have hmem {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
        [SecondCountableTopology E] {u : Vec (m + 1) → E} (hu : Continuous u)
        {K : Set (Vec (m + 1))} (hK : IsCompact K) : MemLp u 2 (volume.restrict K) := by
      let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hu.continuousOn
      exact MemLp.of_bound hu.aestronglyMeasurable C (ae_restrict_of_forall_mem hK.measurableSet hC)
    refine ⟨w, fun K hK ↦ ⟨hmem hw.1 hK, hmem hcG hK⟩, hw.2, ?_⟩
    intro φ hφ hφc
    have hdiv (A : Vec (m + 1) → Mat (m + 1)) (hA : Continuous A) :
        (∫ x, vecDot (euclideanGradient φ x) (matVecMul (A x) ξ)) =
          ∑ l, ξ l * ∑ k, ∫ x, A x k l * euclideanCoordDeriv k φ x := by
      have hh (k : Fin (m + 1)) : Integrable
          (fun x ↦ matVecMul (A x) ξ k * euclideanCoordDeriv k φ x) volume := by
        change Integrable (fun x ↦ (∑ l, A x k l * ξ l) * euclideanCoordDeriv k φ x) volume
        simp only [Finset.sum_mul]
        simp_rw [show ∀ x l, A x k l * ξ l * euclideanCoordDeriv k φ x =
          ξ l * (A x k l * euclideanCoordDeriv k φ x) from fun _ _ ↦ by ring]
        exact integrable_finsetSum _ fun l _ ↦ (hentry A hA k k l hφ hφc).const_mul (ξ l)
      have hd : (fun x ↦ vecDot (euclideanGradient φ x) (matVecMul (A x) ξ)) =
          fun x ↦ ∑ k, matVecMul (A x) ξ k * euclideanCoordDeriv k φ x := by
        funext x
        exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      rw [hd, integral_finsetSum _ (fun k _ ↦ hh k)]
      simp_rw [hp A hA _ _ hφ hφc]
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    rw [hdiv (W ω) hCW.1, hdiv (fun x ↦ ω 0 x) hcJ]
    simp_rw [fun l ↦ hω.2 l φ hφ hφc, mul_neg, Finset.sum_neg_distrib]

end AZCondensed
