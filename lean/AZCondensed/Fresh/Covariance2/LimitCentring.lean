module

public import AZCondensed.Defs.Interface.ShellTensor
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import AZCondensed.Fresh.Covariance2.LimitComparison
import AZCondensed.Fresh.Covariance.CubeGeometry
import AZCondensed.Fresh.Covariance.L2Limit
import Algsuperdiff.Section5.Support.ShellPerturbation
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! Centring and dependence of the unit-shell limit on its supplying shell. -/

public section

open MeasureTheory Homogenization Book.Ch02 Filter Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AZCondensed.Fresh.Covariance
open Algsuperdiff.Section5.Support (norm_le_matrixOperatorNorm)
open scoped ENNReal Topology Matrix.Norms.Elementwise

namespace AZCondensed

variable {d : ℕ} [NeZero d]

/-- Lemma 4.3 (limit centred measurable). The infinite-volume unit-shell field is centred, square-integrable
and a measurable function of the unit shell, at each spatial point. -/
theorem one_shell_limit_centered_measurable_of_inputs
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
        (∫ ω : ℤ → ShellField d, oneShellTensorAt z m (ω k) x ∂M.P.toMeasure) = 0) :
    ∀ (γ cstar : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (W : (ℤ → ShellField d) → Vec d → Mat d),
    (∀ᵐ ω ∂M.P.toMeasure, Continuous (W ω) ∧
      ∀ K : Set (Vec d), IsCompact K → ∀ ε > (0 : ℝ),
        ∀ᶠ n : ℕ in atTop, ∀ x : cube (0 : Vec d) (n : ℤ), x.1 ∈ K →
          dist (oneShellTensorAt 0 n (ω 0) x) (W ω x.1) < ε) →
    ∀ x : Vec d,
      MemLp (fun ω ↦ W ω x) 2 M.P.toMeasure ∧
      (∫ ω, W ω x ∂M.P.toMeasure) = 0 ∧
      ∃ F : ShellField d → Mat d, Measurable F ∧ (fun ω ↦ W ω x) =ᵐ[M.P.toMeasure]
        (fun ω ↦ F (ω 0)) := by
  obtain ⟨C, _, hfinite⟩ := e_g_fresh_one_shell
  intro γ cstar M hM hR W hW x
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (eventually_norm_le_cube_quarter_radius (K := {x}) (isCompact_singleton.isBounded))
  have hmargin (n : ℕ) := mem_cube_and_margin_of_norm_le 0 x (n + N : ℕ)
    (by simpa only [sub_zero] using hN (n + N) (Nat.le_add_left N n) x (mem_singleton x))
  let p (n : ℕ) : cube (0 : Vec d) (n + N : ℕ) := ⟨x, (hmargin n).1⟩
  let V (n : ℕ) (j : ShellField d) := oneShellTensorAt 0 (n + N : ℕ) j (p n)
  let A (n : ℕ) (ω : ℤ → ShellField d) := V n (ω 0)
  let B (ω : ℤ → ShellField d) := W ω x
  let μ := M.P.toMeasure
  let : TopologicalSpace.IsCompletelyMetrizableSpace (Mat d) := by
    change TopologicalSpace.IsCompletelyMetrizableSpace (Fin d → Fin d → ℝ)
    infer_instance
  let : TopologicalSpace.PseudoMetrizableSpace (Mat d) := by
    change TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ)
    infer_instance
  let : SecondCountableTopology (Mat d) := by
    change SecondCountableTopology (Fin d → Fin d → ℝ)
    infer_instance
  have hc (n : ℕ) := l_app_shell_centred_measurable M γ cstar hM 0 (n + N : ℕ) 0
    (Int.natCast_nonneg _) (p n)
  have hA (n : ℕ) : Measurable (A n) := (hc n).1.comp (ShellField.measurable_shellCoordinate 0)
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ A n ω) atTop (𝓝 (B ω)) := by
    filter_upwards [hW] with ω hω
    refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
    obtain ⟨T, hT⟩ := eventually_atTop.1 (hω.2 {x} isCompact_singleton ε hε)
    exact ⟨T, fun n hn ↦ hT (n + N) (hn.trans (Nat.le_add_right n N)) _ (mem_singleton x)⟩
  have hB := aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hA n).aestronglyMeasurable) hlim
  have hA_bound (n : ℕ) : eLpNorm (A n) 2 μ ≤ ENNReal.ofReal (C * Real.sqrt 2) := by
    have hh := hfinite γ cstar M hM hR 0 (n + N : ℕ) 0 (Int.natCast_nonneg _) (p n)
      (hmargin n).2 2 (by norm_num)
    refine (eLpNorm_mono_ae_real (hA n).aestronglyMeasurable
      (ae_of_all μ fun ω ↦ norm_le_matrixOperatorNorm (A n ω))).trans ?_
    simpa only [ENNReal.ofReal_ofNat, Int.cast_zero, mul_zero, Real.rpow_zero, mul_one] using hh.2
  have hA₂ (n : ℕ) : MemLp (A n) 2 μ := (hA_bound n).trans_lt ENNReal.ofReal_lt_top
  have hB_bound := Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hA_bound)
    (fun n ↦ (hA n).aestronglyMeasurable) hB hlim
  have hB₂ : MemLp B 2 μ := hB_bound.trans_lt ENNReal.ofReal_lt_top
  have hdiff : Tendsto (fun n ↦ eLpNorm (A n - B) 2 μ) atTop (𝓝 0) := by
    have hh := one_shell_tendsto_l2_uniformly_on_compact_of_inputs e_g_fm_nested γ cstar
      M hM hR W hW {x} isCompact_singleton
    refine (ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_)
    obtain ⟨T, hT⟩ := eventually_atTop.1 (hh ε hε)
    refine eventually_atTop.2 ⟨T, fun n hn ↦ ?_⟩
    have hg := (hT (n + N) (hn.trans (Nat.le_add_right n N)) (p n) (mem_singleton x)).2
    refine (eLpNorm_sub_comm (A n) B 2 μ).trans_le ?_
    exact (eLpNorm_mono_ae_real (p := (2 : ℝ≥0∞)) (hB.sub (hA n).aestronglyMeasurable)
      (ae_of_all μ fun ω ↦ norm_le_matrixOperatorNorm (B ω - A n ω))).trans hg.le
  have hI := tendsto_integral_of_tendsto_eLpNorm_two_sub
    (Eventually.of_forall hA₂) hdiff
  have hc' (n : ℕ) : (∫ ω, A n ω ∂μ) = 0 := (hc n).2.2
  have hIc : (∫ ω, B ω ∂μ) = 0 :=
    tendsto_nhds_unique_of_eventuallyEq hI tendsto_const_nhds (Eventually.of_forall hc')
  let F (j : ShellField d) := limUnder atTop (fun n ↦ V n j)
  have hF : Measurable F :=
    (StronglyMeasurable.limUnder (l := atTop) fun n ↦ (hc n).1.stronglyMeasurable).measurable
  exact ⟨hB₂, hIc, F, hF, hlim.mono fun _ h ↦ h.limUnder_eq.symm⟩

end AZCondensed
