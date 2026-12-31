module

public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidSolution
public import SpontaneousStochasticity.Frozen.Defs.MemLocalSobolev
public import Mathlib.MeasureTheory.Measure.Support
public import QuenchedIntermittency.Frozen.Defs.HasGaussianComponent
public import QuenchedIntermittency.Frozen.Defs.HasPropertyAN
public import QuenchedIntermittency.Frozen.Defs.centralNinthLimit
import QuenchedIntermittency.Ext.Flat.AllScales
import QuenchedIntermittency.NinthLimit.Main

/-! # No flat zones and the central-ninth endpoint

Theorem 3.7, `sections/01-statements.tex:187–195`. The all-scale and central-ninth conclusions hold
together under either law hypothesis. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

/-- Theorem 3.7 (no flat zones, `01-statements.tex:187–195`), parts (a)–(c) with the "in particular"
of (c) and the final sentence, for a law with (AN) or with a Gaussian component of some strength
`c_G > 0`. One threshold `γ_A` and one event of probability one carry (a)–(c) for every scale `m`,
every unit `ξ` and every nonempty open `V ⊆ □_{m−2}`, and the statement `T_{A_*}ξ ∉ H^{−γ/2}` for
every unit `ξ` ("on the same event", `01-statements.tex:194`), for a representative `T` of the
central-ninth limit. This is `no_flat_zones` and `centralNinthLimit_not_mem` in one statement. -/
theorem no_flat_zones_and_centralNinthLimit_v2_lib (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        (HasPropertyAN M ∨ ∃ cG : ℝ, 0 < cG ∧ HasGaussianComponent M γ cG) →
      ∃ (h : ∃! G : Germ (ae M.P.toMeasure) (CnTest d → ℝ),
          ∃ T, IsCentralNinthLimit M γ T ∧ (T : Germ (ae M.P.toMeasure) (CnTest d → ℝ)) = G)
        (T : (ℤ → ShellField d) → CnTest d → ℝ),
      IsCentralNinthLimit M γ T ∧
      (T : Germ (ae M.P.toMeasure) (CnTest d → ℝ)) = centralNinthLimit M γ h ∧
      (∀ m : ℤ, ∃ μ, IsEnergyMeasure M m μ) ∧
      ∀ μ : ℤ → (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d),
        (∀ m, IsEnergyMeasure M m (μ m)) →
      ∀ᵐ ω ∂M.P.toMeasure,
        (∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
          MatrixChaos.sobolevNegNorm (γ / 2)
            (fun Φ ↦ T ω (fun i j ↦ ξ j • ∑ k, ξ k • Φ i k)) = ⊤) ∧
        (∀ (m : ℤ) (ξ : Vec d), Book.Ch02.vecNorm ξ = 1 →
          (∃ η : Measure (Vec d), IsFiniteMeasure η ∧
            (∀ E : Set (Vec d), MeasurableSet E →
              η.real E = vecDot ξ (matVecMul (μ m ω (E ∩ cube 0 (m - 2))) ξ)) ∧
            η.support = closure (cube 0 (m - 2))) ∧
          ∀ V : TopologicalSpace.Opens (Vec d), (V : Set (Vec d)).Nonempty →
            (V : Set (Vec d)) ⊆ cube 0 (m - 2) →
            (¬ ∃ a : ℝ, ∀ x ∈ (V : Set (Vec d)), inviscidSolution m ξ ω x = a) ∧
            ¬ SpontaneousStochasticity.MemLocalSobolev (1 - γ / 2) V (inviscidSolution m ξ ω) ∧
            0 < vecDot ξ (matVecMul (μ m ω V) ξ) ∧ (μ m ω V).PosDef) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨γN, hγN, hN⟩ := qininthW_not_mem_of_an_or_gaussian d hd cstar hcstar
  obtain ⟨γS, hγS, hS⟩ := Flat.qinoflat_ae_all_scales_energy_support d hd cstar hcstar
  refine ⟨min γN γS, lt_min hγN hγS, ?_⟩
  intro γ hγ hsmall M hM hrot hlaw
  obtain ⟨h, hend⟩ := hN γ hγ (hsmall.trans (min_le_left _ _)) M hM hrot hlaw
  obtain ⟨hex, hscales⟩ := hS γ hγ (hsmall.trans (min_le_right _ _)) M hM hrot hlaw
  obtain ⟨T, hT, hcoe⟩ := (centralNinthLimit_spec M γ h (centralNinthLimit M γ h)).2 rfl
  rw [← hcoe, Germ.liftPred_coe] at hend
  refine ⟨h, T, hT, hcoe, hex, fun μ hμ ↦ ?_⟩
  filter_upwards [hend, hscales μ hμ] with ω hendω hscalesω
  refine ⟨hendω, fun m ξ hξ ↦ hscalesω m ξ ?_⟩
  rintro rfl
  simp [Book.Ch02.vecNorm] at hξ

end QuenchedIntermittency
