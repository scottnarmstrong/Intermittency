module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import IntermittentField.Frozen.Defs.Design_HasMarginalConstant
public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.profile
public import MatrixChaos.Frozen.Defs.brownianSL
public import IntermittentField.Frozen.Defs.designLaw
import IntermittentField.Propagation.Law.Step
import IntermittentField.Propagation.Law.One
import IntermittentField.Propagation.Law.Conv
import IntermittentField.Propagation.Law.Lim
import IntermittentField.Propagation.Law.Moment
import IntermittentField.Propagation.Law.BlockLen
import IntermittentField.Propagation.Law.Blocks

/-! Proof of the theorem `IntermittentField.tendsto_designLaw`
(`sections/01-statements.tex:548-558`): the block-sum proof of `04:164`–`04:185`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction ContDiff

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ}

/-- Theorem 4.4(2), one copy of the shells: propagation in law at bounded height. A sequence of
models is indexed by `N : ℕ` (`γ N → 0`; `ν = (M N).nu > 0`). `m₀` is the smallest integer
`≥ n_* + 2 + (j₁ − 1)h` with `m − m₀ ∈ hℤ` if it is at most `m`, and `m` otherwise. The limit is
the law of `𝐀·F_t`, `𝐀 ∼ π₀` independent of `F` (any Brownian motion `G₀` on `sl(d)`). -/
theorem tendsto_designLaw (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j₀ j₁ : ℕ, J₁ ≤ J → 1 ≤ J → 2 * J + 2 ≤ j₀ → j₁ = j₀ + J + 1 →
    ∀ (r : ℕ) (K R B : ℝ) (γ : ℕ → ℝ), (∀ N, 0 < γ N) → Tendsto γ atTop (𝓝 0) →
    ∀ M : ℕ → ABKModel d, (∀ N, IsShellModel (M N) (γ N) cstar) →
      (∀ N, IsRotationInvariant (M N)) →
    ∀ nflat : ℕ → ℤ, (∀ N, molecularRatio (M N).nu (γ N) cstar (nflat N + 2) ≤ R) →
    ∀ D : ℕ → Design d r, (∀ N, (D N).HasMarginalConstant K) →
      (∀ N j, nflat N ≤ (D N).slot j) →
    ∀ m : ℕ → ℤ, ∀ hm : ∀ N, (D N).ambient + 2 ≤ m N,
      (∀ N j, height (M N).nu (γ N) cstar (m N) ((D N).slot j) ≤ B) →
    let m₀ : ℕ → ℤ := fun N ↦
      if (D N).ambient + 2 + ((j₁ : ℤ) - 1) * blockLength κ (γ N) ≤ m N then
        m N - blockLength κ (γ N) *
          ((m N - ((D N).ambient + 2 + ((j₁ : ℤ) - 1) * blockLength κ (γ N))) /
            blockLength κ (γ N))
      else m N
    ∀ hm₀ : ∀ N, (D N).ambient + 2 ≤ m₀ N,
    ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun N ↦ Real.log (profile (M N).nu (γ N) cstar (m N) /
        profile (M N).nu (γ N) cstar (m₀ N))) atTop (𝓝 t) →
    ∀ (π₀ : Measure (Fin r → Mat d)), IsProbabilityMeasure π₀ →
      (∀ g : (Fin r → Mat d) →ᵇ ℝ,
        Tendsto (fun N ↦ ∫ U, g U ∂designLaw (M N) (D N) (m₀ N) (hm₀ N)) atTop (𝓝 (∫ U, g U ∂π₀))) →
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)),
      (∀ g : (Fin r → Mat d) →ᵇ ℝ,
        Tendsto (fun N ↦ ∫ U, g U ∂designLaw (M N) (D N) (m N) (hm N)) atTop
          (𝓝 (∫ A, ∫ ω₀, g (fun j ↦ A j * MatrixChaos.brownianSL hG₀ t.toNNReal ω₀) ∂P₀ ∂π₀))) ∧
      (∀ g : (Fin r → Mat d) → ℝ, Continuous g →
        (∃ Cg q : ℝ, ∀ U, |g U| ≤ Cg * (1 + ‖U‖ ^ q)) →
        (∀ᶠ N in atTop, Integrable g (designLaw (M N) (D N) (m N) (hm N))) ∧
        Integrable (fun p : (Fin r → Mat d) × Ω₀ ↦
          g (fun j ↦ p.1 j * MatrixChaos.brownianSL hG₀ t.toNNReal p.2)) (π₀.prod P₀) ∧
        Tendsto (fun N ↦ ∫ U, g U ∂designLaw (M N) (D N) (m N) (hm N)) atTop
          (𝓝 (∫ A, ∫ ω₀, g (fun j ↦ A j * MatrixChaos.brownianSL hG₀ t.toNNReal ω₀) ∂P₀ ∂π₀))) := by
  obtain ⟨J₁, hJ₁⟩ := pglaw_step d hd cstar hcstar κ hκ
  refine ⟨J₁, fun J j₀ j₁ hJ hJ1 hj₀ hj₁ r K R B γ hγ hγ0 M hM hRot nflat hR D hD hslot m hm hB ↦ ?_⟩
  intro m₀ hm₀ t ht hτ π₀ hπ₀ hπ Ω₀ _ P₀ _ G₀ hG₀
  obtain ⟨Hstar, e, γ₀, hH, he, hγ₀, H⟩ := hJ₁ J j₀ j₁ hJ hJ1 hj₀ hj₁ r K R B
  have := hπ₀
  have hprob (N : ℕ) : IsProbabilityMeasure (designLaw (M N) (D N) (m N) (hm N)) :=
    pglaw_designLaw_prob _ _ _ _
  let ν : Measure (Fin r → Mat d) := (π₀.prod P₀).map fun q ↦
    fun j ↦ q.1 j * MatrixChaos.brownianSL hG₀ t.toNNReal q.2
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff (pglaw_aem_one hG₀ _ π₀)).2 inferInstance
  have hid (g : (Fin r → Mat d) → ℝ) (hg : Integrable g ν) : ∫ x, g x ∂ν =
      ∫ A, ∫ ω₀, g (fun j ↦ A j * MatrixChaos.brownianSL hG₀ t.toNNReal ω₀) ∂P₀ ∂π₀ := by
    rw [integral_map (pglaw_aem_one hG₀ _ π₀) hg.aestronglyMeasurable]
    exact integral_prod _ ((integrable_map_measure hg.aestronglyMeasurable (pglaw_aem_one hG₀ _ π₀)).1 hg)
  have hf : ∀ f : (Fin r → Mat d) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      Tendsto (fun N ↦ ∫ x, f x ∂designLaw (M N) (D N) (m N) (hm N)) atTop (𝓝 (∫ x, f x ∂ν)) := by
    intro f hf hfc
    rw [hid f (pglaw_integrable_cs (pglaw_borel d r) ν hf.continuous hfc)]
    by_cases hr0 : r = 0
    · subst hr0
      have h1 (N : ℕ) : ∫ U, f U ∂designLaw (M N) (D N) (m N) (hm N) = f 0 := by
        have : f = fun _ ↦ f 0 := funext fun U ↦ congrArg f (Subsingleton.elim _ _)
        rw [this, integral_const]
        simp
      have h2 : ∫ A, ∫ ω₀, f (fun j ↦ A j * MatrixChaos.brownianSL hG₀ t.toNNReal ω₀) ∂P₀ ∂π₀ = f 0 := by
        have : ∀ (A : Fin 0 → Mat d) (ω₀ : Ω₀), f (fun j ↦ A j * MatrixChaos.brownianSL hG₀ t.toNNReal ω₀) = f 0 := fun A ω₀ ↦
          congrArg f (Subsingleton.elim _ _)
        simp [this]
      simp only [h1, h2]
      exact tendsto_const_nhds
    · refine pglaw_one_weak hd hcstar hκ.1 hr0 hG₀ hγ hγ0 hslot hR (fun N ↦ rfl) hm hm₀ he ?_ hτ hπ hf hfc
      filter_upwards [hγ0.eventually (ge_mem_nhds hγ₀),
        (pglaw_blockLength_atTop (by linarith : (0 : ℝ) < κ) hγ hγ0).eventually_ge_atTop
          (Hstar * (1 + R))] with N h1 h2 s hs hs'
      exact (H (γ N) (hγ N) h1 h2 (M N) (hM N) (hRot N) (nflat N) (hR N) (D N) hr0 (hD N) (hslot N)
        (m N) s hs hs' (hB N)).1
  have hmom : ∀ p : ℝ, 2 ≤ p → ∃ C : ℝ, ∀ᶠ N in atTop,
      ∫⁻ x, ENNReal.ofReal (‖x‖ ^ p) ∂designLaw (M N) (D N) (m N) (hm N) ≤ ENNReal.ofReal C := by
    intro p hp
    by_cases hr0 : r = 0
    · subst hr0
      refine ⟨0, Eventually.of_forall fun N ↦ ?_⟩
      have : ∀ x : Fin 0 → Mat d, ENNReal.ofReal (‖x‖ ^ p) = 0 := fun x ↦ by
        rw [Subsingleton.elim x 0, norm_zero, Real.zero_rpow (by linarith)]
        simp
      simp [this]
    · obtain ⟨Cm, Hm, γm, hHm, hγm, Hmf⟩ :=
        pglaw_moment d hd cstar hcstar κ hκ r K (max R 0) B p (le_max_right _ _) hp
      refine ⟨Cm, ?_⟩
      filter_upwards [hγ0.eventually (ge_mem_nhds hγm),
        (pglaw_blockLength_atTop (by linarith : (0 : ℝ) < κ) hγ hγ0).eventually_ge_atTop
          (Hm * (1 + max R 0))] with N h1 h2
      exact Hmf (γ N) (hγ N) h1 h2 (M N) (hM N) (hRot N) (nflat N) ((hR N).trans (le_max_left _ _))
        (D N) (hD N) (hslot N) (m N) (hm N) (hB N)
  obtain ⟨ha, hb⟩ := @pglaw_conv (Fin r → Mat d) _ _ _ _ (pglaw_borel d r)
    (fun N ↦ designLaw (M N) (D N) (m N) (hm N)) ν _ _ hf hmom
  refine ⟨fun g ↦ ?_, fun g hg hgq ↦ ?_⟩
  · rw [← hid g (pglaw_integrable_bcf (pglaw_borel d r) ν g)]
    exact ha g
  · obtain ⟨hev, hint, hlim⟩ := hb g hg hgq
    refine ⟨hev, (integrable_map_measure (pglaw_aesm (pglaw_borel d r) _ hg) (pglaw_aem_one hG₀ _ π₀)).1 hint, ?_⟩
    rwa [hid g hint] at hlim

end

end IntermittentField.Provider
