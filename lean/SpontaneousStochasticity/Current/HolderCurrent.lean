module

public import SpontaneousStochasticity.Current.HolderExtension
public import SpontaneousStochasticity.Current.Mollification
public import SpontaneousStochasticity.Interfaces.Twoform
import SpontaneousStochasticity.Current.Extension
import SpontaneousStochasticity.Current.StreamTest
import SpontaneousStochasticity.Current.VariableSmoothing

/-! # The finite-form extension and its action on the stream tests -/

public section

namespace SpontaneousStochasticity.Current

open Algsuperdiff.Section4.Provider.Homogenization Cellprob Filter Homogenization
open Interfaces Interfaces.Current Interfaces.Occupation Interfaces.Oplimit Interfaces.Twoform
open MeasureTheory Resolvent TopologicalSpace
open scoped Distributions ENNReal Topology

/-- The stream times a smooth scalar test belongs to the Hölder closure.
Any vanishing positive radii give a sequence of smooth approximants. -/
theorem current_stream_test_approximation {d : ℕ} {gamma beta alpha : ℝ} {U : Set (Vec d)}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (hb : 0 ≤ beta) (hba : beta < alpha) (ha : alpha < gamma)
    (j : OmegaReg d gamma) (i : Fin d) (psi : 𝓓((⊤ : Opens (Vec d)), ℝ))
    (eps : ℕ → ℝ) (heps : ∀ n, 0 < eps n) (heps0 : Tendsto eps atTop (𝓝 0)) :
    let V := fun x : Vec d => fun k : Fin d => anchoredStream hg j x i k * psi x
    CurrentTestApproximation U beta V (fun n => convolutionVec ((current_bump (eps n)).normed volume) V) := by
  intro V
  have ha0 := lt_of_le_of_lt hb hba
  obtain ⟨hV, hVc, K, hK, hHolder⟩ := current_streamTest_holder hg ha0 ha j i psi
  refine ⟨fun n k => current_convolutionVec_component_smooth hV hVc (current_bump (eps n)) k, ?_⟩
  intro e he
  have h₁ := (heps0.rpow_const_nhds_zero ha0).const_mul ((d : ℝ) * K)
  rw [mul_zero] at h₁
  have h₂ := (heps0.rpow_const_nhds_zero (sub_pos.mpr hba)).const_mul ((d : ℝ) * (2 * K))
  rw [mul_zero] at h₂
  filter_upwards [h₁.eventually (gt_mem_nhds he), h₂.eventually (gt_mem_nhds he)] with n hn hm
  obtain ⟨hsup, hosc⟩ := current_smoothed_test_error hV hK hb hba hHolder (heps n)
  exact ⟨fun x _ => (hsup x).trans hn.le, fun x _ y _ =>
    (hosc x y).trans (mul_le_mul_of_nonneg_right hm.le (Real.rpow_nonneg (norm_nonneg _) _))⟩

/-- The gradient of every finite-form potential has a unique bounded linear
extension to the Hölder closure of smooth tests. Evaluating it on the stream
times a test gives the intrinsic mollified distribution. -/
theorem currents_holder_extension {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (cells : ℕ+ → Set (ShellSequence d)) (Aop Astar Adiss : Set (ShellSequence d))
    (j : OmegaReg d gamma) (hj : j.1 ∈ omegaCur gamma cells Aop Astar Adiss)
    (reverse : Bool) (M : ℕ+) (lam : ℝ) (hlam : 0 < lam)
    {beta alpha : ℝ} (hb : 5 * gamma / 8 < beta) (hba : beta < alpha) (ha : alpha < gamma)
    {indices : ℕ → ℕ} (hmono : StrictMono indices) {Kbar : ℝ≥0∞}
    (hKbar : Kbar < ⊤)
    (hindices : ∀ n, cellDyadicFactor hg j (originCube d M.val) (indices n) ≤ Kbar) :
    let sample := if reverse then killedNegateSample j else j
    let Q := SpontaneousStochasticity.triadicCube d M
    let H := ScalarL2 (Q : Set (Vec d))
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Rpos : {r : ℝ // 0 < r} → H →L[ℝ] H) (R S : H →L[ℝ] H),
      (∀ nu, isViscousKilledOperator hg sample M lam hlam.le nu (Rpos nu)) →
      Closed.isStrongKilledResolventLimit hg sample 0 ((3 : ℝ) ^ M.val) ⟨lam, hlam⟩ R →
      Closed.isStrongKilledResolventLimit hg (killedNegateSample sample) 0
        ((3 : ℝ) ^ M.val) ⟨lam, hlam⟩ S →
      ∀ X : LoadPair (Q : Set (Vec d)),
      let q := twoLoadConjugate (twoLoadOperator lam R S) X
      q < ⊤ →
      let u := (WithLp.ofLp X).1
      ∃! T : currentHolderClosure (Q : Set (Vec d)) beta →ₗ[ℝ] ℝ,
        (∀ V F, CurrentTestApproximation (Q : Set (Vec d)) beta V.1 F →
          Tendsto (fun n => currentSmoothTestPairing u (F n)) atTop (𝓝 (T V))) ∧
        (∀ V A L, 0 ≤ A → 0 ≤ L → CurrentTestBounds (Q : Set (Vec d)) beta A L V.1 →
          |T V| ≤ C * Real.sqrt q.toReal * (A + L)) ∧
        ∀ J, isLimitCurrent hg sample u J →
        ∀ (i : Fin d) (psi : 𝓓((⊤ : Opens (Vec d)), ℝ))
          (V : currentHolderClosure (Q : Set (Vec d)) beta),
          V.1 = (fun x k => anchoredStream hg sample x i k * psi x) → T V = J i psi := by
  intro sample Q H
  have hb0 : 0 ≤ beta := by linarith only [hg.1, hb]
  have hb1 : beta ≤ 1 := by linarith only [hba, ha, hg.2]
  obtain ⟨C, hC, hbound⟩ := currents_gradient_extension_bound hg cells Aop Astar Adiss j hj
    reverse M lam hlam hb hb1 hmono hKbar hindices
  refine ⟨C, hC, ?_⟩
  intro Rpos R S hpos hR hS X q hq u
  have hF (F : Vec d → Vec d)
      (hs : ∀ k : Fin d, ContDiff ℝ (⊤ : ℕ∞) (fun x => F x k) ∧ HasCompactSupport (fun x => F x k))
      (A L : ℝ) (hA : 0 ≤ A) (hL : 0 ≤ L) (h : CurrentTestBounds (Q : Set (Vec d)) beta A L F) :
      |currentSmoothTestPairing u F| ≤ (C * Real.sqrt q.toReal) * (A + L) := by
    simpa only [currentSmoothTestPairing, abs_neg] using
      hbound Rpos R S hpos hR hS X hq F
        (continuous_pi fun k => (hs k).1.continuous).continuousOn hs A L hA hL h.1 h.2
  obtain ⟨T, ⟨hT, hboundT⟩, huniq⟩ := current_exists_unique_holder_test_functional
    (mul_nonneg hC (Real.sqrt_nonneg _)) hF
  refine ⟨T, ⟨hT, hboundT, ?_⟩, fun T' hT' => huniq T' ⟨hT'.1, hT'.2.1⟩⟩
  intro J hJ i psi V hV
  let eps (n : ℕ) := (2 : ℝ)⁻¹ ^ n
  have heps (n : ℕ) : 0 < eps n := by dsimp only [eps]; positivity
  have heps0 : Tendsto eps atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have heps' : Tendsto eps atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨heps0, Eventually.of_forall heps⟩
  have happ := current_stream_test_approximation (U := (Q : Set (Vec d))) hg hb0 hba ha sample i psi
    eps heps heps0
  rw [← hV] at happ
  refine tendsto_nhds_unique (hT V _ happ) ?_
  have hconv := (hJ i psi current_bump (fun _ he => current_bump_rOut he)).comp heps'
  simpa only [currentSmoothTestPairing, hV, current_convolutionVec_apply, Function.comp_def] using hconv

end SpontaneousStochasticity.Current
