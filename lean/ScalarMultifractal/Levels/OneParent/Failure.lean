module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import ScalarMultifractal.Levels.OneParent.Good
public import ScalarMultifractal.Levels.OneParent.LowerChoice
public import ScalarMultifractal.Levels.OneParent.TestFacts
import AnomalousScaling.Model.Core.Facts
import ScalarMultifractal.Levels.OneParent.CellTail
import ScalarMultifractal.Levels.OneParent.Decouple

/-!
# The probability that the relaxed statement fails

Source: `sections/07-levels.tex:101-103, 118, 135` (proof of Proposition 7.5). The list of the window tests, and the
sum of the probabilities of the exceptional events: the relaxed statement fails only if a global test fails or all
`m + 1` surfaces fail.
-/

public section

open MeasureTheory Filter Homogenization AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted IntermittentField QuenchedIntermittency
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open ScalarMultifractal.Levels.Parent ScalarMultifractal.Levels.Surfaces
open scoped ENNReal

namespace ScalarMultifractal.Levels.OneParent

variable {d : ℕ}

/-- The tests: the orders `p₁`, `p₂` below the scale `n` and the order `4` below the scale `n'`, for `N` scales and all coordinates. -/
@[expose] noncomputable def testList (d : ℕ) (p₁ p₂ : ℝ) (n n' : ℤ) (N : ℕ) : Finset (Fin d × ℝ × ℤ) :=
  open scoped Classical in
  (Finset.univ ×ˢ Finset.range N).image (fun x ↦ (x.1, p₁, n - x.2)) ∪ (Finset.univ ×ˢ Finset.range N).image (fun x ↦ (x.1, p₂, n - x.2)) ∪
    (Finset.univ ×ˢ Finset.range N).image fun x ↦ (x.1, (4 : ℝ), n' - x.2)

theorem mem_testList {p₁ p₂ : ℝ} {n n' : ℤ} {N : ℕ} {τ : Fin d × ℝ × ℤ} : τ ∈ testList d p₁ p₂ n n' N ↔
    ∃ (a : Fin d) (r : ℕ), r < N ∧ (τ = (a, p₁, n - r) ∨ τ = (a, p₂, n - r) ∨ τ = (a, 4, n' - r)) := by
  classical
  simp only [testList, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range, Prod.exists]
  constructor
  · rintro ((⟨a, r, hr, rfl⟩ | ⟨a, r, hr, rfl⟩) | ⟨a, r, hr, rfl⟩)
    · exact ⟨a, r, hr, Or.inl rfl⟩
    · exact ⟨a, r, hr, Or.inr (Or.inl rfl)⟩
    · exact ⟨a, r, hr, Or.inr (Or.inr rfl)⟩
  · rintro ⟨a, r, hr, rfl | rfl | rfl⟩
    · exact Or.inl (Or.inl ⟨a, r, hr, rfl⟩)
    · exact Or.inl (Or.inr ⟨a, r, hr, rfl⟩)
    · exact Or.inr ⟨a, r, hr, rfl⟩

theorem card_testList_le (d : ℕ) (p₁ p₂ : ℝ) (n n' : ℤ) (N : ℕ) : (testList d p₁ p₂ n n' N).card ≤ 3 * (d * N) := by
  classical
  have h (f : Fin d × ℕ → Fin d × ℝ × ℤ) : (((Finset.univ : Finset (Fin d)) ×ˢ Finset.range N).image f).card ≤ d * N :=
    Finset.card_image_le.trans_eq (by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_range])
  unfold testList
  refine (Finset.card_union_le _ _).trans ?_
  have := Finset.card_union_le ((Finset.univ ×ˢ Finset.range N).image fun x : Fin d × ℕ ↦ (x.1, p₁, n - (x.2 : ℤ)))
    ((Finset.univ ×ˢ Finset.range N).image fun x : Fin d × ℕ ↦ (x.1, p₂, n - (x.2 : ℤ)))
  have h1 := h fun x ↦ (x.1, p₁, n - (x.2 : ℤ))
  have h2 := h fun x ↦ (x.1, p₂, n - (x.2 : ℤ))
  have h3 := h fun x ↦ (x.1, (4 : ℝ), n' - (x.2 : ℤ))
  omega

/-- A surface which passes the window tests. -/
theorem flat_le_of_notMem {M : ABKModel d} {Cδ W θ : ℝ} {ξ : ℝ → ℝ} {c : Vec d} {m j N : ℕ} {𝒯 : Finset (Fin d × ℝ × ℤ)}
    {ω : ℤ → ShellField d} (h : ω ∉ flatFail M Cδ c m 𝒯 (fun p n ↦ ENNReal.ofReal (W * (3 : ℝ) ^ ((ξ p + θ) * ((boxScale d m + 2 - n : ℤ) : ℝ)))) j)
    {p : ℝ} {n : ℤ} (hτ : ∀ r < N, ∀ a : Fin d, (a, p, n - (r : ℤ)) ∈ 𝒯) : ∀ z ∈ nearCells c m j, ∀ r < N, ∀ a : Fin d,
      flatObservable (sigmaBar M) Cδ M.nu (n - r) (Pi.single a 1) p 0 (boxWindow (boxScale d m) z) ω ≤
        ENNReal.ofReal (W * (3 : ℝ) ^ ((ξ p + θ) * ((boxScale d m + 2 - n : ℤ) + r))) := by
  intro z hz r hr a
  by_contra! hcon
  refine h ⟨z, hz, (a, p, n - r), hτ r hr a, ?_⟩
  have e : ((boxScale d m + 2 - (n - r) : ℤ) : ℝ) = (boxScale d m + 2 - n : ℤ) + r := by push_cast; ring
  simp only [e]
  exact hcon

/-- **The sum of the exceptional probabilities.** -/
theorem measure_not_le_of_events {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {R T S N G : Set Ω} {F F' : ℕ → Set Ω} {m : ℕ} {A B : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hT : μ Tᶜ ≤ ENNReal.ofReal (B * Real.exp (-(2 * A * m)))) (hS : μ Sᶜ ≤ ENNReal.ofReal (Real.exp (-(A * m))))
    (hN : μ Nᶜ ≤ ENNReal.ofReal (Real.exp (-(A * m)))) (hG : μ Gᶜ = 0)
    (hF : μ (⋂ j ∈ Finset.range (m + 1), (F j ∪ F' j)) ≤ ENNReal.ofReal (Real.exp (-(A * m))))
    (h : ∀ ω ∈ T, ω ∈ S → ω ∈ N → ω ∈ G → ∀ j ≤ m, ω ∉ F j → ω ∉ F' j → ω ∈ R) : μ Rᶜ ≤ ENNReal.ofReal ((B + 3) * Real.exp (-(A * m))) := by
  have hsub : Rᶜ ⊆ Tᶜ ∪ (Sᶜ ∪ (Nᶜ ∪ (Gᶜ ∪ ⋂ j ∈ Finset.range (m + 1), (F j ∪ F' j)))) := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_union, not_or, Set.mem_compl_iff, not_not, Set.mem_iInter, not_forall] at hcon
    obtain ⟨h1, h2, h3, h4, j, hj, h5, h6⟩ := hcon
    exact hω (h ω h1 h2 h3 h4 j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) h5 h6)
  have hT' : μ Tᶜ ≤ ENNReal.ofReal (B * Real.exp (-(A * m))) := by
    refine hT.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hB))
    have : 0 ≤ A * m := by positivity
    linarith
  have h0 := (Real.exp_pos (-(A * m))).le
  calc μ Rᶜ ≤ μ Tᶜ + (μ Sᶜ + (μ Nᶜ + (μ Gᶜ + μ (⋂ j ∈ Finset.range (m + 1), (F j ∪ F' j))))) := by
        refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
        refine (measure_union_le _ _).trans (add_le_add le_rfl ?_)
        exact (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
    _ ≤ ENNReal.ofReal (B * Real.exp (-(A * m))) + (ENNReal.ofReal (Real.exp (-(A * m))) + (ENNReal.ofReal (Real.exp (-(A * m))) +
          (0 + ENNReal.ofReal (Real.exp (-(A * m)))))) := by rw [hG]; gcongr
    _ = _ := by
        rw [zero_add, ← ENNReal.ofReal_add h0 h0, ← ENNReal.ofReal_add h0 (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

end ScalarMultifractal.Levels.OneParent
