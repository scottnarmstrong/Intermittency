module

public import QuenchedIntermittency.Flat.Analytic.Main.Finite
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Inviscid.PreA.Parameters
import QuenchedIntermittency.Flat.Analytic.Main.Response
import QuenchedIntermittency.Flat.Analytic.Setup.Limit
import QuenchedIntermittency.Flat.Analytic.Step3.Main

/-! # The common subsequence of the analytic responses

The subsequence in Proposition 9.2 is selected by strong convergence of the
unperturbed solution operators, before choosing a perturbation or a direction.
The same subsequence gives convergence of all finite-viscosity Fredholm responses.
-/

public section

open MeasureTheory Homogenization AnomalousScaling IntermittentField Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace QuenchedIntermittency.Flat

/-- The responses to affine data along the common viscosity subsequence converge
in the little Hölder norm. This is the operator part of Proposition 9.2(b)(i):
the finite-viscosity profiles in the conclusion are expressed by the inverses.
The limiting solution operator is taken along that same subsequence. -/
theorem qiflatC_exists_analytic_response_with_inverse (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ (M : ABKModel d), IsShellModel M γ cstar →
      ∀ (ω : ℤ → ShellField d) (ν : ℕ → {v : ℝ // 0 < v}) (lam C θ : ℝ),
      (∀ k, ivpre_R M (ν k) ω ≤ lam) → 0 ≤ C → 1 / 2 < θ →
      let a := fun k ↦ coeffField (ν k).1 0 ω
      let ha := fun k ↦ coeffField_isUniformlyElliptic (ν k).2 0 ω (cube_isDomain 0 0).2.1
      ∀ (R : ℕ → (Fin d → qiLittleHolder d) →L[ℝ] qiLittleHolder d),
        (∀ k g, ∃ v, QIS1Rep (a k) (ha k) C θ g v ∧ ∀ x : qiholder_Dbar d, R k g x = v x) →
        (∀ k g x, |R k g x| ≤ C * ‖g‖) →
        (∀ k g x y, |R k g x - R k g y| ≤ C * ‖g‖ * dist x y ^ θ) →
        ∀ {u : ℕ → Fin d → qiLittleHolder d} {u₀ : Fin d → qiLittleHolder d},
        (∀ i, Tendsto (fun k ↦ u k i) atTop (𝓝 (u₀ i))) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Φ : SkewC2 d → Fin d → qiLittleHolder d,
          IsRealAnalytic Φ ∧
          (∀ k h, IsUnit (1 - qiflatA_T (R (φ k)) h)) ∧
          (∀ h i, Tendsto (fun k ↦ Ring.inverse (1 - qiflatA_T (R (φ k)) h) (u (φ k) i))
            atTop (𝓝 (Φ h i))) ∧
          ∃ R₀ : (Fin d → qiLittleHolder d) →L[ℝ] qiLittleHolder d,
            (∀ g, Tendsto (fun k ↦ R (φ k) g) atTop (𝓝 (R₀ g))) ∧
            (∀ h, IsUnit (1 - qiflatA_T R₀ h)) ∧
            ∀ h i, Φ h i = Ring.inverse (1 - qiflatA_T R₀ h) (u₀ i) := by
  obtain ⟨γA, hγA, H⟩ := qiflatS3_no_fixed_point d hd cstar hcstar
  refine ⟨γA, hγA, ?_⟩
  intro γ hγ hsmall M hM ω ν lam C θ hRν hC hθ a ha R hrep hsup hhol u u₀ hu
  obtain ⟨φ, hφ, R₀, hlim, _, hhol₀⟩ := qiflatA_exists_subseq_limit hθ hC R hsup hhol
  have hfixed := H γ hγ hsmall M hM ω (ν ∘ φ) lam C θ
    (fun k ↦ hRν (φ k)) (fun k ↦ R (φ k)) R₀ (fun k ↦ hrep (φ k)) hlim
  have hfin (k : ℕ) (h : SkewC2 d) : IsUnit (1 - qiflatA_T (R (φ k)) h) :=
    qiflatC_isUnit_one_sub_finite hd hC hθ (hhol (φ k)) (hrep (φ k)) h
  have hunit (h : SkewC2 d) : IsUnit (1 - qiflatA_T R₀ h) :=
    qiflatB_isUnit_one_sub_T hθ R₀ hC hhol₀ h (hfixed h)
  refine ⟨φ, hφ, (fun h i ↦ Ring.inverse (1 - qiflatA_T R₀ h) (u₀ i)),
    qiflatC_isRealAnalytic_response hθ hC R₀ hhol₀ hfixed u₀, hfin, ?_, R₀, hlim, hunit, fun _ _ ↦ rfl⟩
  intro h i
  exact qiflatC_tendsto_response hθ hC (fun k ↦ hsup (φ k)) (fun k ↦ hhol (φ k))
    hlim h (hfixed h) (hunit h)
    ((hu i).comp hφ.tendsto_atTop) (fun k ↦ qiflatB_inverse_sub_apply (hfin k h) (u (φ k) i))

/-- The common subsequence of responses in Proposition 9.2(b)(i). -/
theorem qiflatC_exists_analytic_response (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ (M : ABKModel d), IsShellModel M γ cstar →
      ∀ (ω : ℤ → ShellField d) (ν : ℕ → {v : ℝ // 0 < v}) (lam C θ : ℝ),
      (∀ k, ivpre_R M (ν k) ω ≤ lam) → 0 ≤ C → 1 / 2 < θ →
      let a := fun k ↦ coeffField (ν k).1 0 ω
      let ha := fun k ↦ coeffField_isUniformlyElliptic (ν k).2 0 ω (cube_isDomain 0 0).2.1
      ∀ (R : ℕ → (Fin d → qiLittleHolder d) →L[ℝ] qiLittleHolder d),
        (∀ k g, ∃ v, QIS1Rep (a k) (ha k) C θ g v ∧ ∀ x : qiholder_Dbar d, R k g x = v x) →
        (∀ k g x, |R k g x| ≤ C * ‖g‖) →
        (∀ k g x y, |R k g x - R k g y| ≤ C * ‖g‖ * dist x y ^ θ) →
        ∀ {u : ℕ → Fin d → qiLittleHolder d} {u₀ : Fin d → qiLittleHolder d},
        (∀ i, Tendsto (fun k ↦ u k i) atTop (𝓝 (u₀ i))) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Φ : SkewC2 d → Fin d → qiLittleHolder d,
          IsRealAnalytic Φ ∧
          (∀ k h, IsUnit (1 - qiflatA_T (R (φ k)) h)) ∧
          ∀ h i, Tendsto (fun k ↦ Ring.inverse (1 - qiflatA_T (R (φ k)) h) (u (φ k) i))
            atTop (𝓝 (Φ h i)) := by
  obtain ⟨γA, hγA, H⟩ := qiflatC_exists_analytic_response_with_inverse d hd cstar hcstar
  refine ⟨γA, hγA, ?_⟩
  intro γ hγ hsmall M hM ω ν lam C θ hRν hC hθ a ha R hrep hsup hhol u u₀ hu
  obtain ⟨φ, hφ, Φ, hΦ, hfin, hconv, _⟩ := H γ hγ hsmall M hM ω ν lam C θ hRν hC hθ R hrep hsup hhol hu
  exact ⟨φ, hφ, Φ, hΦ, hfin, hconv⟩

end QuenchedIntermittency.Flat
