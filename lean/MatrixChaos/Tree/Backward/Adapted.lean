module

public import MatrixChaos.Common.Euler.Defs.Driver
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Tree.Backward.Reverse
import MatrixChaos.Common.Euler.L2.Limit
import MatrixChaos.Common.Euler.Moments.Limit
import MatrixChaos.Common.Euler.Moments.Martingale
import MatrixChaos.Common.Law.Convergence
import MatrixChaos.Common.Law.NullSets

/-! # Adaptedness of the Euler limits and the backward filtration

`sections/06-pf-brownian.tex:64,71`. The backward filtration `𝓑 τ = σ(B_ρ - B_τ : τ ≤ ρ ≤ Λ)` augmented by the
null sets is the augmented filtration of the reversed driver `B̌` at time `Λ - τ`. An `L²` limit of Euler
products of a driver which is adapted to a filtration `𝓕` containing the null sets and independent of the
future increments is `𝓕`-measurable.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Λ : ℝ≥0} {C₀ : ℝ}
  {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}

/-- The σ-algebra `𝓑 τ` of the backward equation (the `let 𝓑` of `backwardEquation_eulerLimit`). -/
abbrev backSigma (P : Measure Ω) (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (Λ τ : ℝ≥0) :
    MeasurableSpace Ω :=
  (⨆ ρ ∈ Set.Icc τ Λ, MeasurableSpace.comap (fun ω => B ρ ω - B τ ω) inferInstance) ⊔
    MeasurableSpace.generateFrom {A | MeasurableSet A ∧ P A = 0}

/-- Differences of measurable random matrices are measurable, for any σ-algebra. -/
theorem measurable_matrix_sub {m : MeasurableSpace Ω} {f g : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hf : Measurable[m] f) (hg : Measurable[m] g) : Measurable[m] (fun ω => f ω - g ω) := by
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  exact hf.sub hg

/-- A random matrix is measurable (for any σ-algebra) iff its entries are. -/
theorem measurable_matrix_of_entries {m : MeasurableSpace Ω} {f : Ω → Matrix (Fin d) (Fin d) ℝ}
    (h : ∀ i j, Measurable[m] fun ω => f ω i j) : Measurable[m] f :=
  Measurable.of_eval fun i => Measurable.of_eval fun j => h i j

theorem measurable_backRev (hB : ∀ τ, Measurable (B τ)) (s : ℝ≥0) :
    Measurable (backRev B Λ s) :=
  measurable_matrix_sub (hB Λ) (hB _)

/-- `𝓑 τ` is the augmented filtration of the reversed driver at time `Λ - τ`. -/
theorem backSigma_eq (hB : ∀ τ, Measurable (B τ)) {τ : ℝ≥0} (hτ : τ ≤ Λ) :
    backSigma P B Λ τ = augmentedFiltration P (backRev B Λ) (measurable_backRev hB) (Λ - τ) := by
  refine le_antisymm (sup_le_sup_right (iSup₂_le fun ρ hρ => ?_) _)
    (sup_le_sup_right (iSup₂_le fun u hu => ?_) _)
  · have h1 : ∀ v ≤ Λ - τ, Measurable[⨆ u ≤ Λ - τ, MeasurableSpace.comap (backRev B Λ u) inferInstance]
        (backRev B Λ v) := fun v hv => Measurable.of_comap_le (le_iSup₂ (f := fun u (_ : u ≤ Λ - τ) =>
          MeasurableSpace.comap (backRev B Λ u) inferInstance) v hv)
    have e : (fun ω => B ρ ω - B τ ω) = fun ω =>
        backRev B Λ (Λ - τ) ω - backRev B Λ (Λ - ρ) ω := by
      funext ω
      simp only [backRev, tsub_tsub_cancel_of_le hτ, tsub_tsub_cancel_of_le hρ.2]
      abel
    rw [e]
    exact (measurable_matrix_sub (h1 _ le_rfl) (h1 _ (tsub_le_tsub_left hρ.1 Λ))).comap_le
  · have h1 : ∀ v ∈ Set.Icc τ Λ, Measurable[⨆ ρ ∈ Set.Icc τ Λ,
        MeasurableSpace.comap (fun ω => B ρ ω - B τ ω) inferInstance] (fun ω => B v ω - B τ ω) :=
      fun v hv => Measurable.of_comap_le (le_iSup₂ (f := fun ρ (_ : ρ ∈ Set.Icc τ Λ) =>
        MeasurableSpace.comap (fun ω => B ρ ω - B τ ω) inferInstance) v hv)
    have e : backRev B Λ u = fun ω => (B Λ ω - B τ ω) - (B (Λ - u) ω - B τ ω) := by
      funext ω
      simp only [backRev]
      abel
    have hmem : Λ - u ∈ Set.Icc τ Λ :=
      ⟨le_tsub_of_add_le_left ((le_tsub_iff_right hτ).1 hu), tsub_le_self⟩
    rw [e]
    exact (measurable_matrix_sub (h1 Λ ⟨hτ, le_rfl⟩) (h1 _ hmem)).comap_le

/-- **Adaptedness of the Euler limits.** An `L²` limit `Z` of the dyadic Euler products over `[0, s]`
of a driver adapted to `𝓕`, independent of its future increments, with `𝓕` containing the null sets,
is `𝓕 s`-measurable. -/
theorem measurable_limit_eulerProd (h : IsEulerDriver P Λ C₀ B Sig) (𝓕 : Filtration ℝ≥0 mΩ)
    (hadp : ∀ u ≤ Λ, Measurable[𝓕 u] (B u))
    (hind : ∀ s ≤ Λ, Indep (MeasurableSpace.comap
      (fun ω (v : Set.Icc s Λ) => B v ω - B s ω) inferInstance) (𝓕 s) P)
    (hnull : ∀ s, MeasurableSpace.generateFrom {N | MeasurableSet N ∧ P N = 0} ≤ 𝓕 s)
    {s : ℝ≥0} (hs : s ≤ Λ) {Z : Ω → Matrix (Fin d) (Fin d) ℝ} (hZm : Measurable Z)
    (hZ : TendstoInL2 P (fun n : ℕ => eulerProd B (uniformPartition s (2 ^ n))) atTop Z) :
    Measurable[𝓕 s] Z := by
  have := h.isProbabilityMeasure
  have key : ∀ g : Ω → Matrix (Fin d) (Fin d) ℝ, Measurable[𝓕 s] g → Z =ᵐ[P] g →
      Measurable[𝓕 s] Z := fun g hg he =>
    (measurable_sup_nullSets_of_ae_eq (𝓕.le s) hZm hg he).mono (sup_le le_rfl (hnull _)) le_rfl
  rcases eq_zero_or_pos s with rfl | hs0
  · exact key (fun _ => 1) measurable_const
      (hZ.ae_eq ⟨fun i j => memLp_const _, fun i j => by simp⟩)
  obtain ⟨L, hLm, hL⟩ := (h.mono hs).exists_limit
  have hM := h.martingale_limit 𝓕 hadp hind hnull (κ := Unit) (τ := fun _ => s)
    (fun _ _ _ => le_rfl) (fun _ => hs) (L := fun _ => L) (fun _ => hLm)
    (fun _ π hπ hm => hL atTop π (Eventually.of_forall hπ) hm)
  refine key L ?_ (hZ.ae_eq (hL atTop (fun n : ℕ => uniformPartition s (2 ^ n))
    (Eventually.of_forall fun n => isPartition_uniformPartition hs0 (by positivity))
    (EulerL2.tendsto_mesh_uniformPartition (tendsto_pow_atTop_atTop_of_one_lt (by decide)) s)))
  exact measurable_matrix_of_entries fun i j => ((hM i j).stronglyMeasurable ()).measurable

end MatrixChaos
