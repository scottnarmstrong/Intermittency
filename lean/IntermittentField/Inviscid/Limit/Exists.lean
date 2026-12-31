module

public import IntermittentField.Inviscid.Limit.Holder
public import IntermittentField.Inviscid.Limit.Sup
public import IntermittentField.Inviscid.Limit.Scale
import IntermittentField.Inviscid.Bridge.Diffusivity

/-!
# Existence of the inviscid limit for all `m` and `ξ` (07:111, Step 6)

At `m = 0`: almost surely the oscillation tends to `0` for each basis slope (`ivlim_ae_tendsto_osc`), so the limit exists
(`ivlim_exists_of_osc`), is Hölder (`ivlim_ae_holder`), and by linearity the same holds for every slope. For every `m`
by the invariance of the law under the dilations `T_m` and `ivlim_isInviscidLimit_scale`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 DivergenceFormProcess.Form SpontaneousStochasticity
open scoped ENNReal Pointwise

namespace IntermittentField

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
private theorem ivlim_euclideanDist_smul {c : ℝ} (hc : 0 ≤ c) (x y : Vec d) :
    euclideanDist (c • x) (c • y) = c * euclideanDist x y := by
  unfold euclideanDist
  rw [← smul_sub, euclideanNorm_smul, abs_of_nonneg hc]

omit [NeZero d] in
private theorem ivlim_holder_comb (α : ℝ) (U : Set (Vec d)) (c c' : ℝ) {u v : Vec d → ℝ}
    (hu : ∃ K : ℝ, ∀ x ∈ U, ∀ y ∈ U, |u x - u y| ≤ K * euclideanDist x y ^ α)
    (hv : ∃ K : ℝ, ∀ x ∈ U, ∀ y ∈ U, |v x - v y| ≤ K * euclideanDist x y ^ α) :
    ∃ K : ℝ, ∀ x ∈ U, ∀ y ∈ U, |c * u x + c' * v x - (c * u y + c' * v y)| ≤ K * euclideanDist x y ^ α := by
  obtain ⟨K, hK⟩ := hu
  obtain ⟨K', hK'⟩ := hv
  refine ⟨|c| * K + |c'| * K', fun x hx y hy ↦ ?_⟩
  calc |c * u x + c' * v x - (c * u y + c' * v y)|
      = |c * (u x - u y) + c' * (v x - v y)| := by ring_nf
    _ ≤ |c| * |u x - u y| + |c'| * |v x - v y| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
    _ ≤ |c| * (K * euclideanDist x y ^ α) + |c'| * (K' * euclideanDist x y ^ α) :=
        add_le_add (mul_le_mul_of_nonneg_left (hK x hx y hy) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (hK' x hx y hy) (abs_nonneg _))
    _ = _ := by ring

/-- At `m = 0`: almost surely, for every slope the inviscid limit exists and is `C^α` on `□̄_0`. -/
theorem ivlim_ae_exists_zero (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∃ α : ℝ, (3 / 4 ≤ α ∧ α < 1) ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ᵐ ω ∂M.P.toMeasure, ω ∈ ivbridge_regEvent M ∧ ∀ ξ : Vec d, ∃ u : Vec d → ℝ,
        IsInviscidLimit 0 ξ ω u ∧ ∃ K : ℝ, ∀ x ∈ closure (cube (0 : Vec d) 0), ∀ y ∈ closure (cube (0 : Vec d) 0),
          |u x - u y| ≤ K * euclideanDist x y ^ α := by
  obtain ⟨γ1, hγ1, hosc⟩ := ivlim_ae_tendsto_osc d hd cstar hc
  obtain ⟨γ2, hγ2, hhol⟩ := ivlim_ae_holder d hd cstar hc
  obtain ⟨γ3, hγ3, hbd⟩ := ivbridge_sigmaBar_bounds d hd cstar hc
  refine ⟨min (min γ1 γ2) (min γ3 (1 / 32)), lt_min (lt_min hγ1 hγ2) (lt_min hγ3 (by norm_num)),
    fun γ hγ hle ↦ ?_⟩
  have h1 : γ ≤ γ1 := (hle.trans (min_le_left _ _)).trans (min_le_left _ _)
  have h2 : γ ≤ γ2 := (hle.trans (min_le_left _ _)).trans (min_le_right _ _)
  have h3 : γ ≤ γ3 := (hle.trans (min_le_right _ _)).trans (min_le_left _ _)
  have h4 : γ ≤ 1 / 32 := (hle.trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨α, hα, hH⟩ := hhol γ hγ h2
  refine ⟨α, hα, fun M hM hrot ↦ ?_⟩
  obtain ⟨s₀, hs, -⟩ := hbd γ hγ h3 M hM
  have hreg := (ivbridge_regEvent_properties M hM hc)
  have hae : ∀ᵐ ω ∂M.P.toMeasure, ω ∈ ivbridge_regEvent M := by
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff hreg.1).2 hreg.2.1
  have hM' := hM
  obtain ⟨rfl, -, -⟩ := hM'
  have hA1 : ∀ a : Fin d, ∀ᵐ ω ∂M.P.toMeasure, Tendsto (fun ν : {v : ℝ // 0 < v} ↦
      ivlim_osc 0 (Pi.single a 1 : Vec d) ω ν.1) (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := fun a ↦
    hosc M.gamma hγ h1 M hM hrot (s₀ 0) (hs 0).1 (hs 0).2.1 _
  have hA2 : ∀ a : Fin d, ∀ᵐ ω ∂M.P.toMeasure, ∀ u : Vec d → ℝ, IsInviscidLimit 0 (Pi.single a 1 : Vec d) ω u →
      ∃ K : ℝ, ∀ x ∈ closure (cube (0 : Vec d) 0), ∀ y ∈ closure (cube (0 : Vec d) 0),
          |u x - u y| ≤ K * euclideanDist x y ^ α := fun a ↦ hH M hM hrot _
  filter_upwards [hae, ae_all_iff.2 hA1, ae_all_iff.2 hA2] with ω hω hS hHo
  refine ⟨hω, fun ξ ↦ ivlim_exists_of_basis (Q := fun u ↦ ∃ K : ℝ, ∀ x ∈ closure (cube (0 : Vec d) 0), ∀ y ∈ closure (cube (0 : Vec d) 0),
      |u x - u y| ≤ K * euclideanDist x y ^ α)
    ⟨0, fun x _ y _ ↦ by simp⟩ (fun c c' u v hu hv ↦ ivlim_holder_comb α _ c c' hu hv) (fun a ↦ ?_) ξ⟩
  obtain ⟨u, hu⟩ := ivlim_exists_of_osc hd M ⟨hγ, h4⟩ hω (Pi.single a 1) (hS a)
  exact ⟨u, hu, hHo a u hu⟩

/-- For all `m`: almost surely, for every `m` and slope the inviscid limit exists and is `C^α` on `□̄_m`
(Euclidean distance form). -/
theorem ivlim_ae_exists (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∃ α : ℝ, (3 / 4 ≤ α ∧ α < 1) ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (m : ℤ) (ξ : Vec d), ∃ u : Vec d → ℝ, IsInviscidLimit m ξ ω u ∧
        ∃ K : ℝ, ∀ x ∈ closure (cube (0 : Vec d) m), ∀ y ∈ closure (cube (0 : Vec d) m),
          |u x - u y| ≤ K * euclideanDist x y ^ α := by
  obtain ⟨γA, hγA, h⟩ := ivlim_ae_exists_zero d hd cstar hc
  refine ⟨γA, hγA, fun γ hγ hle ↦ ?_⟩
  obtain ⟨α, hα, hM⟩ := h γ hγ hle
  refine ⟨α, hα, fun M hM' hrot ↦ ?_⟩
  have h0 := hM M hM' hrot
  have hP := ivbridge_shellLaw M hM' hc
  have hprop := ivbridge_regEvent_properties M hM' hc
  have hM'' := hM'
  obtain ⟨rfl, -, -⟩ := hM''
  have hdil : ∀ m : ℤ, ∀ᵐ ω ∂M.P.toMeasure, Shell.dilate M.gamma m ω ∈ ivbridge_regEvent M ∧
      ∀ ξ : Vec d, ∃ u : Vec d → ℝ, IsInviscidLimit 0 ξ (Shell.dilate M.gamma m ω) u ∧
        ∃ K : ℝ, ∀ x ∈ closure (cube (0 : Vec d) 0), ∀ y ∈ closure (cube (0 : Vec d) 0),
          |u x - u y| ≤ K * euclideanDist x y ^ α := fun m ↦
    (Shell.measurePreserving_dilate hP m).quasiMeasurePreserving.ae h0
  filter_upwards [ae_all_iff.2 hdil] with ω hω m ξ
  have hreg : ω ∈ ivbridge_regEvent M := (hprop.2.2 m ω).1 (hω m).1
  obtain ⟨u, hu, K, hK⟩ := (hω m).2 ξ
  have hp : (0 : ℝ) < (3 : ℝ) ^ (-m) := zpow_pos (by norm_num) _
  refine ⟨_, ivlim_isInviscidLimit_scale M hγ hreg m hu, (3 : ℝ) ^ m * K * ((3 : ℝ) ^ (-m)) ^ α,
    fun x hx y hy ↦ ?_⟩
  have hmem : ∀ z ∈ closure (cube (0 : Vec d) m), (3 : ℝ) ^ (-m) • z ∈ closure (cube (0 : Vec d) 0) := fun z hz ↦ by
    have := image_closure_subset_closure_image (continuous_const_smul ((3 : ℝ) ^ (-m)) : Continuous
      fun z : Vec d ↦ (3 : ℝ) ^ (-m) • z) ⟨z, hz, rfl⟩
    rwa [Set.image_smul, ivlim_cube_smul m] at this
  have h1 := hK _ (hmem x hx) _ (hmem y hy)
  rw [ivlim_euclideanDist_smul hp.le, Real.mul_rpow hp.le (show 0 ≤ euclideanDist x y from euclideanNorm_nonneg _)] at h1
  have hm3 : (0 : ℝ) < (3 : ℝ) ^ m := zpow_pos (by norm_num) m
  calc |(3 : ℝ) ^ m * u ((3 : ℝ) ^ (-m) • x) - (3 : ℝ) ^ m * u ((3 : ℝ) ^ (-m) • y)|
      = (3 : ℝ) ^ m * |u ((3 : ℝ) ^ (-m) • x) - u ((3 : ℝ) ^ (-m) • y)| := by
        rw [← mul_sub, abs_mul, abs_of_pos hm3]
    _ ≤ (3 : ℝ) ^ m * (K * (((3 : ℝ) ^ (-m)) ^ α * euclideanDist x y ^ α)) :=
        mul_le_mul_of_nonneg_left h1 hm3.le
    _ = _ := by ring

end IntermittentField
