module

public import ScalarMultifractal.Thin.Trees.Infinite
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Corollaries.DissPair.Nest
import IntermittentField.Inviscid.Balance.LpLim.Cauchy
import Mathlib.Order.Filter.Ultrafilter.Basic
import ScalarMultifractal.Cells.Family
import ScalarMultifractal.Thin.Trees.SeedTests
import ScalarMultifractal.Thin.Trees.Select

/-! # The passage to viscosity zero (Lemma 9.9, Step 5)

Source: `sections/09-thin.tex:112`. Three facts for sequences: events which contain all but finitely many
events of probability at most `ε` have probability at most `ε`; finite trees of heights tending to
infinity in converging arrays, for infinitely many terms, give an infinite tree for the limit; and the
smallness of the energy of exceptional leaves passes from the limit to the sequence. -/

public section

open MeasureTheory Filter Topology Homogenization
open AnomalousScaling IntermittentField ScalarMultifractal.Thin.Block
open scoped ENNReal

namespace ScalarMultifractal.Thin.Trees

variable {d : ℕ}

/-- Events which contain all but finitely many events of probability at most `ε`. -/
theorem measure_le_of_eventually_mem {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ε : ℝ≥0∞}
    {A : Set Ω} {G : ℕ → Set Ω} (hG : ∀ᶠ i in atTop, P (G i) ≤ ε)
    (hA : ∀ᵐ ω ∂P, ω ∈ A → ∀ᶠ i in atTop, ω ∈ G i) : P A ≤ ε := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hG
  refine (measure_mono_ae (hA.mono fun ω hω hωA ↦ ?_)).trans (ivbal_measure_liminf_le (S := G) hn₀)
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hω hωA)
  exact Set.mem_iUnion.2 ⟨n, Set.mem_iInter₂.2 hn⟩

/-- The limit of the finite trees for one realization. -/
theorem exists_trees_of_frequently {F : ℕ → ℤ → (Fin d → ℤ) → ℝ}
    {F₀ : ℤ → (Fin d → ℤ) → ℝ}
    (hF : ∀ (n : ℤ) (y : Fin d → ℤ), cube (latticePt n y) n ⊆ cube 0 0 →
      Tendsto (fun i ↦ F i n y) atTop (𝓝 (F₀ n y)))
    {k N B b : ℕ} {K C c₁ γ : ℝ} {J : ℕ → ℕ} (hJ : Tendsto J atTop atTop) {E : Set ℝ} (hc₁ : 0 < c₁)
    (hpos : 0 < F₀ (-2) 0)
    (h : ∃ᶠ i in atTop, ∃ r ∈ Finset.Icc (-((k : ℤ) + 2) - b - 4) (-2 - b - 4), ∃ zR : Fin d → ℤ,
      closure (cube (latticePt r zR) r) ⊆ cube 0 (-2) ∧ c₁ * F i (-2) 0 ≤ F i r zR ∧
      ∀ e ∈ E, ∃ Tr, IsCellTree (F i) N B b K C (γ * e) r zR (J i) Tr) :
    ∃ r ≤ -2 - (b : ℤ) - 4, ∃ zR : Fin d → ℤ, closure (cube (latticePt r zR) r) ⊆ cube 0 (-2) ∧
      0 < F₀ r zR ∧ ∀ e ∈ E, ∃ Tr, ∀ J, IsCellTree F₀ N B b K C (γ * e) r zR J Tr := by
  obtain ⟨U, hU'⟩ := exists_ultrafilter_iff.2 (frequently_iff_neBot.1 h)
  have hU : (U : Filter ℕ) ≤ atTop := hU'.trans inf_le_left
  have hUat := le_principal_iff.1 (hU'.trans inf_le_right)
  have h0 : cube (0 : Vec d) (-2) ⊆ cube 0 0 := TwoLevel.chainA_cube_subset 0 (by norm_num)
  obtain ⟨r, hr, hUat⟩ := (Ultrafilter.eventually_exists_mem_iff
    (Finset.Icc (-((k : ℤ) + 2) - b - 4) (-2 - b - 4)).finite_toSet).1 hUat
  have hr := (Finset.mem_Icc.1 (Finset.mem_coe.1 hr)).2
  have h1 : ∀ᶠ i in U, ∃ zR ∈ (cellFin d r (-2) : Set (Fin d → ℤ)),
      closure (cube (latticePt r zR) r) ⊆ cube 0 (-2) ∧ c₁ * F i (-2) 0 ≤ F i r zR ∧
      ∀ e ∈ E, ∃ Tr, IsCellTree (F i) N B b K C (γ * e) r zR (J i) Tr :=
    hUat.mono fun i ⟨zR, hz⟩ ↦
      ⟨zR, Finset.mem_coe.2 (mem_cellFin_of_subset (subset_closure.trans hz.1)), hz⟩
  obtain ⟨zR, -, hz⟩ := (Ultrafilter.eventually_exists_mem_iff (cellFin d r (-2)).finite_toSet).1 h1
  have hR : closure (cube (latticePt r zR) r) ⊆ cube 0 (-2) := hz.exists.choose_spec.1
  have hR0 := (subset_closure.trans hR).trans h0
  refine ⟨r, hr, zR, hR, ?_, fun e he ↦ ?_⟩
  · have h2 := (hF (-2) 0 (by rwa [dpair_latticePt_zero])).mono_left hU
    have h3 := (hF r zR hR0).mono_left hU
    exact (mul_pos hc₁ hpos).trans_le
      (le_of_tendsto_of_tendsto (h2.const_mul c₁) h3 (hz.mono fun i hi ↦ hi.2.1))
  · refine exists_infinite_tree (U := U) (hJ.mono_left hU) (fun n y hy ↦ (hF n y hy).mono_left hU)
      (fun g y hy ↦ ?_) (hz.mono fun i hi ↦ hi.2.2 e he)
    have h2 : (0 : ℤ) ≤ g * N := by positivity
    exact cube_subset_zero (subset_closure (hR (subset_closure (hy (Cells.latticePt_mem_cube _ y)))))
      (subset_closure (Cells.latticePt_mem_cube _ y)) (by lia) (by lia)

open Classical in
/-- If the exceptional leaves carry little energy for the limit, they do along the sequence. -/
theorem eventually_bad_small {F : ℕ → ℤ → (Fin d → ℤ) → ℝ}
    {F₀ : ℤ → (Fin d → ℤ) → ℝ}
    (hF : ∀ (n : ℤ) (y : Fin d → ℤ), cube (latticePt n y) n ⊆ cube 0 0 →
      Tendsto (fun i ↦ F i n y) atTop (𝓝 (F₀ n y)))
    (hpos : 0 < F₀ (-2) 0) (k : ℕ) (Z : ℕ → (Fin d → ℤ) → Prop) :
    ∀ᶠ i in atTop, 0 < F i (-2) 0 ∧
      (∑ y ∈ (cellFin d (-((k : ℤ) + 2)) (-2)).filter (Z i), F₀ (-((k : ℤ) + 2)) y ≤
        (cellFin d (-((k : ℤ) + 2)) (-2)).card * F₀ (-2) 0 / 8 →
      ∑ y ∈ (cellFin d (-((k : ℤ) + 2)) (-2)).filter (Z i), F i (-((k : ℤ) + 2)) y ≤
        (cellFin d (-((k : ℤ) + 2)) (-2)).card * F i (-2) 0 / 4) := by
  set S := cellFin d (-((k : ℤ) + 2)) (-2) with hS
  have h0 : cube (0 : Vec d) (-2) ⊆ cube 0 0 := TwoLevel.chainA_cube_subset 0 (by norm_num)
  have hc : (0 : ℝ) < S.card := Nat.cast_pos.2 (card_cellFin_pos d (by lia))
  have h1 := hF (-2) 0 (by rwa [dpair_latticePt_zero])
  have h2 : Tendsto (fun i ↦ ∑ y ∈ S, |F i (-((k : ℤ) + 2)) y - F₀ (-((k : ℤ) + 2)) y|) atTop (𝓝 0) := by
    have := tendsto_finsetSum S fun y hy ↦ ((hF (-((k : ℤ) + 2)) y
      ((cube_subset_of_mem_cellFin (by lia) hy).trans h0)).sub_const (F₀ (-((k : ℤ) + 2)) y)).abs
    simpa using this
  filter_upwards [h1.eventually_const_lt (show 3 / 4 * F₀ (-2) 0 < F₀ (-2) 0 by linarith),
    h2.eventually_le_const (show 0 < S.card * F₀ (-2) 0 / 16 by positivity)] with i hi₁ hi₂
  refine ⟨by linarith, fun h ↦ ?_⟩
  have h3 : ∑ y ∈ S.filter (Z i), F i (-((k : ℤ) + 2)) y ≤
      ∑ y ∈ S.filter (Z i), F₀ (-((k : ℤ) + 2)) y +
        ∑ y ∈ S, |F i (-((k : ℤ) + 2)) y - F₀ (-((k : ℤ) + 2)) y| := by
    refine le_trans ?_ (add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (Z i) S) fun _ _ _ ↦ abs_nonneg _) _)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun y _ ↦ by linarith [le_abs_self (F i (-((k : ℤ) + 2)) y - F₀ (-((k : ℤ) + 2)) y)]
  have h4 := mul_lt_mul_of_pos_left hi₁ hc
  linarith only [h, h3, hi₂, h4]

end ScalarMultifractal.Thin.Trees
