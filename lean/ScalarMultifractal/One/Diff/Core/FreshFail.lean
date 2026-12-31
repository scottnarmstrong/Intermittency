module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import ScalarMultifractal.One.Blocks.Tests
public import ScalarMultifractal.One.Diff.Core.CoreFail
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Exponents.Maximal.Sigma
import IntermittentField.Inviscid.Balance.Rigid.Avg
import ScalarMultifractal.One.Blocks.Pattern
import ScalarMultifractal.One.Blocks.Scales
import ScalarMultifractal.One.Blocks.Sums

/-! # The failures of Test 1 as core events

Source: `sections/14b-one.tex:480`, `:505`. The failure of Test 1 in the block `j` reads the shells of scale at most
`r_j - s₀` on the closed windows, which lie in `Q_j ∖ R_j`. So it has the properties of a core event of the super-block
of `j`, and its count follows from that of independent blocks. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root IntermittentField ScalarMultifractal.One.Blocks
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Core

variable {d : ℕ}

/-- The union of the closed windows of the block `j` at the point `x`. -/
@[expose] noncomputable def windowRegion (G : BlockGrid) [NeZero d] (J s₀ : ℕ) (j : ℕ) (x : Vec d) : Set (Vec d) :=
  ⋃ i : Fin J, closure (cube (windowCentre s₀ (G.test j) (cellCentre (G.test j) x) (cellCentre (G.test j - 1) x) i)
    (G.test j - s₀))

variable [NeZero d] {G : BlockGrid} {J s₀ t j : ℕ}

theorem windowRegion_subset_test (hs : 45 * Real.sqrt d * J ≤ (3 : ℝ) ^ s₀) (x : Vec d) :
    windowRegion G J s₀ j x ⊆ cube (cellCentre (G.test j) x) (G.test j) :=
  Set.iUnion_subset fun i ↦ closure_window_subset hs (G.test j) _ _ i.2

/-- The windows do not meet the buffer cell. -/
theorem windowRegion_subset_compl (hs : 45 * Real.sqrt d * J ≤ (3 : ℝ) ^ s₀) (hj : j ∈ G.blocks t) (x : Vec d) :
    windowRegion G J s₀ j x ⊆ (cube (cellCentre (G.buf t) x) (G.buf t))ᶜ := by
  refine Set.iUnion_subset fun i z hz hz' ↦ ?_
  have h1 : z ∈ closure (cube (cellCentre (G.test j - 1) x) (G.test j - 1)) :=
    subset_closure (cube_cellOf_subset (by have := G.buf_le_test hj; have : (0 : ℤ) ≤ G.s₁ * G.H := by positivity
                                           lia) x hz')
  have h2 := le_vecNorm_window_child hs (G.test j) (cellCentre (G.test j) x) (cellCentre (G.test j - 1) x) i.2 hz h1
  rw [sub_self] at h2
  have h3 : (0 : ℝ) < 2 * Real.sqrt d * (3 : ℝ) ^ (G.test j - s₀) := by
    have : 0 < Real.sqrt d := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos d))
    positivity
  exact absurd h2 (not_le.2 (by simpa [vecNorm] using h3))

/-- The shells of a block are exterior shells of its super-block. -/
theorem sigmaLE_windowRegion_le_exterior (M : ABKModel d) (hs : 45 * Real.sqrt d * J ≤ (3 : ℝ) ^ s₀)
    (hj : j ∈ G.blocks t) (x : Vec d) :
    sigmaLE M (G.test j - s₀) (windowRegion G J s₀ j x) ≤ sigmaGT M (G.buf t) ⊔
      sigmaLE M (G.buf t) (cube (cellCentre (G.buf t) x) (G.buf t))ᶜ := by
  have hsub := windowRegion_subset_compl hs hj x
  rcases le_total (G.buf t) (G.test j - s₀) with h | h
  · exact (le_sup_right : _ ≤ sigmaGT M _ ⊔ sigmaLE M (G.test j - s₀) (windowRegion G J s₀ j x)).trans
      (exmax_sigma_le M h hsub)
  · exact (Weighted.wtSigmaLE_mono M h hsub).trans le_sup_right

/-- The shells of a block are read near the cell of scale `ℓ_t - 2`. -/
theorem sigmaLE_windowRegion_le_interior (M : ABKModel d) (hs : 45 * Real.sqrt d * J ≤ (3 : ℝ) ^ s₀)
    (hj : j ∈ G.blocks t) (x : Vec d) :
    sigmaLE M (G.test j - s₀) (windowRegion G J s₀ j x) ≤
      sigmaLE M (G.top t) (cube (cellCentre (G.top t - 2) x) (G.top t - 1)) := by
  have h1 := G.test_le_top hj
  have h2 : (0 : ℤ) ≤ G.s₁ * G.H := by positivity
  exact Weighted.wtSigmaLE_mono M (by lia) ((windowRegion_subset_test hs x).trans
    ((cube_cellOf_subset (n := G.top t - 2) (by lia) x).trans (TwoLevel.chainA_cube_subset _ (by lia))))

omit [NeZero d] in
/-- `x` and `y` in one buffer cell have the same block cells. -/
theorem cellCentre_eq_of_buf (hj : j ∈ G.blocks t) {x y : Vec d} (h : cellOf (G.buf t) x = cellOf (G.buf t) y)
    {n : ℤ} (hn : G.test j - 1 ≤ n) : cellCentre n x = cellCentre n y := by
  have h1 := G.buf_le_test hj
  have h2 : (0 : ℤ) ≤ G.s₁ * G.H := by positivity
  rw [cellCentre, cellCentre, ivbal_cellOf_mono (by lia) h]

omit [NeZero d] in
open Classical in
/-- **The count of Test 1**: more than `M'/8` failures have the probability at most `e^{-M/2}`, if `n` failures among
`k` nested blocks have the probability at most `2^k e^{-16 n}`. -/
theorem measure_countFail_le (P : Measure (ℤ → ShellField d)) (hs : 10 * G.s₁ ≤ G.M)
    {E : ℤ → Vec d → Vec d → Set (ℤ → ShellField d)}
    (hE : ∀ (k : ℕ) (r : Fin k → ℤ) (q ρ : Fin k → Vec d),
      (∀ j j', j < j' → r j' ≤ r j ∧ cube (q j') (r j') ⊆ cube (ρ j) (r j - 1)) → ∀ n : ℕ,
      P {ω | n ≤ (Finset.univ.filter fun j ↦ ω ∈ E (r j) (q j) (ρ j)).card} ≤
        2 ^ k * ENNReal.ofReal (Real.exp (-16)) ^ n) (t : ℕ) (x : Vec d) :
    P (countFail G (fun j x ↦ E (G.test j) (cellCentre (G.test j) x) (cellCentre (G.test j - 1) x)) t x) ≤
      ENNReal.ofReal (Real.exp (-(G.M / 2))) := by
  set k := G.M - 3 * G.s₁ with hk
  set a := t * G.M + G.s₁ with ha
  have hblocks : G.blocks t = Finset.Ico a (a + k) := by
    rw [BlockGrid.blocks, add_one_mul]; congr 1; lia
  have h := hE k (fun i ↦ G.test (a + i)) (fun i ↦ cellCentre (G.test (a + i)) x)
    (fun i ↦ cellCentre (G.test (a + i) - 1) x) (fun i i' hi ↦ by
      have h1 := G.test_add_le (show a + (i : ℕ) < a + i' by simpa using hi)
      exact ⟨by lia, cube_cellOf_subset (by lia) x⟩) (k / 8 + 1)
  refine (measure_mono fun ω hω ↦ ?_).trans (h.trans ?_)
  · replace hω : ((G.blocks t).card : ℝ) / 8 < ((G.blocks t).filter fun j ↦
      ω ∈ E (G.test j) (cellCentre (G.test j) x) (cellCentre (G.test j - 1) x)).card := hω
    rw [G.card_blocks, div_lt_iff₀ (by norm_num)] at hω
    have h1 : k < ((G.blocks t).filter fun j ↦
      ω ∈ E (G.test j) (cellCentre (G.test j) x) (cellCentre (G.test j - 1) x)).card * 8 := by exact_mod_cast hω
    have h2 : ((G.blocks t).filter fun j ↦
        ω ∈ E (G.test j) (cellCentre (G.test j) x) (cellCentre (G.test j - 1) x)).card ≤
        (Finset.univ.filter fun i : Fin k ↦ ω ∈ E (G.test (a + i)) (cellCentre (G.test (a + i)) x)
          (cellCentre (G.test (a + i) - 1) x)).card := by
      refine Finset.card_le_card_of_surjOn (fun i : Fin k ↦ a + (i : ℕ)) fun j hj ↦ ?_
      obtain ⟨hj, hω'⟩ := Finset.mem_filter.1 hj
      rw [hblocks, Finset.mem_Ico] at hj
      have hja : a + (j - a) = j := by lia
      exact ⟨⟨j - a, by lia⟩, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        simp only [hja]; exact hω'⟩), hja⟩
    change k / 8 + 1 ≤ _
    lia
  · have h1 : (k : ℝ) ≤ 8 * ((k / 8 + 1 : ℕ) : ℝ) := by exact_mod_cast (by lia)
    have h2 : (7 : ℝ) * G.M ≤ 10 * k := by exact_mod_cast (by lia : 7 * G.M ≤ 10 * k)
    exact two_pow_mul_exp_pow_le (by linarith [Nat.cast_nonneg (α := ℝ) G.M])

end ScalarMultifractal.One.Diff.Core
