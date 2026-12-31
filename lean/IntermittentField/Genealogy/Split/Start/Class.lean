module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.CubePair
public import IntermittentField.Frozen.Defs.cubeMatrix
import IntermittentField.Limits.Convergence.MatSpace
import IntermittentField.Genealogy.Descent.Stationary

/-! # Stationarity for one class (Step 4 of Lemma 9.2, `06:86`)

The tuple of cube matrices `(𝔹_{z+□_t, z+Q_a})_a` of the cells of one class has the law of the tuple `(𝔹_{□_t,Q_a})_a`
(`gndesc_identDistrib_translate`): this is `π^𝔠_{Y_𝔠}` of (e.gen.product). -/

public section

open MeasureTheory ProbabilityTheory Homogenization AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped BoundedContinuousFunction

namespace IntermittentField

variable {d : ℕ}

/-- Stationarity of a finite tuple of cube matrices: `E H((𝔹_{z+□_t, z+Q_a})_a) = E H((𝔹_{□_t,Q_a})_a)`. -/
theorem gnsplit_integral_translate [NeZero d] (hd : 2 ≤ d) (cstar γ : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (M : ABKModel d)
    (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M) {j : ℕ} (H : (Fin j → Mat d) →ᵇ ℝ) (z : Vec d)
    (t : ℤ) (q : Fin j → Vec d) (l : Fin j → ℤ) (hq : ∀ a, cube (q a) (l a) ⊆ cube 0 t) :
    ∫ ω, H (fun a ↦ cubeMatrix M.nu_pos t (z + 0) (cube (z + q a) (l a)) ω) ∂M.P.toMeasure =
      ∫ ω, H (fun a ↦ cubeMatrix M.nu_pos t 0 (cube (q a) (l a)) ω) ∂M.P.toMeasure := by
  have hΨ : Measurable fun Fam : CubePair d → Mat d ↦
      H (fun a ↦ Fam ⟨(((0 : Vec d), t), (q a, l a)), hq a⟩) :=
    H.continuous.measurable.comp (measurable_pi_iff.2 fun a ↦ measurable_pi_apply _)
  exact ((gndesc_identDistrib_translate d hd cstar γ hcstar M hM hRot z).comp hΨ).integral_eq

end IntermittentField
