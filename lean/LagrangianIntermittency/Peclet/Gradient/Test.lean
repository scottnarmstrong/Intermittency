module

public import AnomalousScaling.Exports.LagrangianP2Reg

/-!
# Test functions `φ² u` for the Caccioppoli inequality of Lemma 5.1

If `φ` is smooth with compact support in a bounded open convex `U` and `u ∈ H¹(U)`, then `φ² u` is
(a representative of) an `H¹₀(U)` function with the expected gradient `φ² ∇u + u ∇(φ²)`.
-/

public section

open MeasureTheory Homogenization

namespace LagrangianIntermittency

variable {d : ℕ}

/-- `φ² u ∈ H¹₀(U)` for `φ ∈ C_c^∞(U)`, with the product-rule gradient (a.e.). -/
theorem ligrad_exists_test {U : Set (Vec d)} (hU : IsOpenBoundedConvexDomain U) (u : H1Function U)
    {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ U) :
    ∃ ψ : H10Function U, (∀ x, ψ.toH1Function.toFun x = φ x ^ 2 * u x) ∧
      ∀ᵐ x ∂volume.restrict U, ψ.toH1Function.grad x =
        fun i ↦ φ x ^ 2 * u.grad x i + u x * fderiv ℝ (fun y ↦ φ y ^ 2) x (basisVec i) := by
  have hφ2 : ContDiff ℝ (⊤ : ℕ∞) fun y ↦ φ y ^ 2 := contDiff_sq hφ
  have hc2 : HasCompactSupport fun y ↦ φ y ^ 2 := hasCompactSupport_sq hc
  obtain ⟨ψ, hψ⟩ := memH10_mul_of_contDiff_hasCompactSupport hU hφ2 hc2
    ((tsupport_sq_subset φ).trans hs) u.memH1
  let Y : H1Function U := u.mulContDiffHasCompactSupport hφ2 hc2
  have hY : ψ.toH1Function.toFun = Y.toFun := by
    rw [hψ]; simp [Y]
  refine ⟨ψ, fun x ↦ by rw [hψ], ?_⟩
  have hcoord : ∀ j : Fin d, (fun x ↦ ψ.toH1Function.grad x j) =ᵐ[volume.restrict U]
      fun x ↦ Y.grad x j := by
    intro j
    refine HasWeakPartialDerivOn.ae_eq hU.isOpen ?_ ?_ (ψ.toH1Function.hasWeakPartialDerivOn j)
      (hY ▸ Y.hasWeakPartialDerivOn j)
    · exact locallyIntegrableOn_of_locallyIntegrable_restrict
        ((ψ.toH1Function.gradMemL2 j).locallyIntegrable (by norm_num))
    · exact locallyIntegrableOn_of_locallyIntegrable_restrict
        ((Y.gradMemL2 j).locallyIntegrable (by norm_num))
  filter_upwards [ae_all_iff.2 hcoord] with x hx
  funext j
  rw [hx j]
  simp [Y]

end LagrangianIntermittency
