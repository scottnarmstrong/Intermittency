module

public import LagrangianIntermittency.ABK5.Translation.Regularity

/-!
# The translation rule for the event `Q`

`ω ∈ Q(z + w, ε) ⇔ τ_z ω ∈ Q(w, ε)` (ABK26 (5.17); `07:84–90`, `07:106`), from the translation
identities of the localized error (Superdiffusion's public
`localizedError_eq_translateCutoffSample`) and of the localized regularity
(`liabkloc_localizedRegularity_translate`); the large-scale half is by definition.
-/

public section

open Algsuperdiff.Section3 Algsuperdiff.Section5.Support Algsuperdiff.Frozen.Assumptions Homogenization

namespace LagrangianIntermittency.ABK5

variable {d : ℕ}

/-- **Translation rule for the good cube event**: `ω ∈ 𝒢(z + w, ε) ⇔ τ_z ω ∈ 𝒢(w, ε)`. -/
theorem liabkloc_goodCubeEvent_translate (M : ABKModel d) (Creg : ℝ) (n : ℤ) (z w : Vec d)
    (ep : ℝ) (omega : Cutoff.CutoffSample d) :
    omega ∈ goodCubeEvent M Creg n (z + w) ep ↔
      Cutoff.translateCutoffSample z omega ∈ goodCubeEvent M Creg n w ep := by
  simp only [goodCubeEvent, Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [localizedError_eq_translateCutoffSample M n (z + w) omega,
    localizedError_eq_translateCutoffSample M n w (Cutoff.translateCutoffSample z omega),
    liabkloc_localizedRegularity_translate M n (z + w) omega,
    liabkloc_localizedRegularity_translate M n w (Cutoff.translateCutoffSample z omega),
    liabkloc_translateCutoffSample_add, add_comm w z]

/-- **Translation rule for `Q`**: `ω ∈ Q(z + w, ε) ⇔ τ_z ω ∈ Q(w, ε)`. -/
theorem liabkloc_qEvent_translate (M : ABKModel d) (Creg Cinj : ℝ) (n : ℤ) (z w : Vec d)
    (ep : ℝ) (omega : Cutoff.CutoffSample d) :
    omega ∈ qEvent M Creg Cinj n (z + w) ep ↔
      Cutoff.translateCutoffSample z omega ∈ qEvent M Creg Cinj n w ep := by
  simp only [qEvent, Set.mem_inter_iff, largeScaleEvent, Set.mem_preimage]
  rw [liabkloc_goodCubeEvent_translate, liabkloc_translateCutoffSample_add, add_comm w z]

end LagrangianIntermittency.ABK5
