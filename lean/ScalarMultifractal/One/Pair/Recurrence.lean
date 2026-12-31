module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import ScalarMultifractal.One.Blocks.Compact
public import ScalarMultifractal.One.Pair.CellLaw
public import ScalarMultifractal.One.Pair.Common
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Inviscid.Cells.Mean
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_traceMeasure
import ScalarMultifractal.One.Blocks.Count
import ScalarMultifractal.One.Blocks.Success
import ScalarMultifractal.One.Pair.Constants
import ScalarMultifractal.One.Pair.FailCount
import ScalarMultifractal.One.Pair.Failure
import ScalarMultifractal.One.Pair.Partition
import ScalarMultifractal.One.Pair.Windows
import ScalarMultifractal.Thin.Trees.Limit

/-! # Recurrence on `A_*` (Section 14.1, the claim of Step 2)

Source: `sections/14b-one.tex:100-139`. The constants do not depend on the law nor on the set `S`. If `S`
carries at least half of the mean energy of `A_*`, then almost surely, at almost every point of `A_*`, at
least half of the first `k` normalized measures of the chain are in the closed set `F_S`, for large `k`. -/

public section

open MeasureTheory Filter Topology Set Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField MatrixChaos
open scoped ENNReal Matrix.Norms.Elementwise

namespace ScalarMultifractal.One.Pair

open Blocks

open Classical in
/-- The bound of Step 2c for the failures at zero viscosity. -/
private theorem measure_failure_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Set (Measure (Vec d))} {τ : Ω → Measure (Vec d)} {b g k : ℕ} {x : Vec d} {ε : ℝ≥0∞}
    {G : ℕ → ℕ → Ω → Prop}
    (hG : ∀ n, P {ω | 3 * k < 16 * (Finset.univ.filter fun j : Fin k ↦ ¬ G n j ω).card} ≤ ε)
    (h : ∀ᵐ ω ∂P, ∀ j, IsFailure F (τ ω) b g j x → ∀ᶠ n in atTop, ¬ G n j ω) :
    P {ω | 3 * k < 16 * {j ∈ Finset.range k | IsFailure F (τ ω) b g j x}.card} ≤ ε := by
  refine Thin.Trees.measure_le_of_eventually_mem (.of_forall hG) (h.mono fun ω h hω ↦ ?_)
  have h' : ∀ᶠ n in atTop, ∀ j ∈ Finset.range k, IsFailure F (τ ω) b g j x → ¬ G n j ω :=
    (eventually_all_finset _).2 fun j _ ↦ eventually_imp_distrib_left.2 (h j)
  filter_upwards [h'] with n hn
  refine lt_of_lt_of_le hω (Nat.mul_le_mul_left _ ?_)
  refine Finset.card_le_card_of_surjOn (fun j : Fin k ↦ (j : ℕ)) fun j hj ↦ ?_
  obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hj)
  exact ⟨⟨j, Finset.mem_range.1 hj1⟩, by simpa using hn j hj1 hj2, rfl⟩

open Classical in
/-- The three counts give the recurrence, for a random measure. -/
private theorem ae_eventually_le_card {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Set (Measure (Vec d))} {τ : Ω → Measure (Vec d)} {b g : ℕ}
    (hτ : ∀ ω, IsFiniteMeasure (τ ω))
    (hface : ∀ᵐ ω ∂P, ∀ (n : ℤ) (z : Fin d → ℤ), τ ω (frontier (cube (latticePt n z) n)) = 0)
    (hdim : ∀ᵐ ω ∂P, ∀ᵐ x ∂τ ω,
      (((d : ℝ) - 1 / (2 * (b + g + 3 : ℕ) * Real.log 3) : ℝ) : EReal) < lowerLocalDim (τ ω) x)
    (hgeo : ∀ k : ℕ, (cellAvg (cellIndex d (blockTop b g k) (-2)) fun y ↦
      if k < 16 * (Finset.univ.filter fun j : Fin k ↦
        ¬ IsInner b g j (latticePt (blockTop b g k) y.1)).card then (1 : ℝ) else 0) ≤ Real.exp (-(3 * k)))
    (hfail : ∀ k : ℕ, ∀ x ∈ cube (0 : Vec d) (-2),
      P {ω | 3 * k < 16 * {j ∈ Finset.range k | IsFailure F (τ ω) b g j x}.card} ≤
        ENNReal.ofReal (4 * Real.exp (-k))) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂(τ ω).restrict (cube 0 (-2)), ∀ᶠ k : ℕ in atTop, k ≤ 2 * {j ∈ Finset.range k |
      cellLaw (τ ω) (-2 - ((j * (b + g + 3) + (b + g + 2) : ℕ) : ℤ))
        (cellOf (-2 - ((j * (b + g + 3) + (b + g + 2) : ℕ) : ℤ)) x) ∈ F}.card := by
  filter_upwards [hface, ae_eventually_card_failure_le hdim hgeo hfail] with ω h1 h2
  have := hτ ω
  refine (ae_restrict_iff' (measurableSet_cube 0 (-2))).2 ?_
  filter_upwards [h2, ae_card_isLight_le (τ ω) (blockScale_le_blockTop b g)
    (fun j ↦ (blockTop_succ b g j).trans_le (sub_le_self _ zero_le_one)), ae_measure_cube_ne_zero h1]
    with x h3 h4 h5 hx
  filter_upwards [h3 hx, h4] with k h6 h7
  simp only [← blockScale_eq]
  exact le_two_mul_card (fun j ↦ h5 _) h6.1 h6.2 h7

/-- The set `F_S` is closed and sees `S`, for a set `Z` of restricted energy measures. -/
private theorem commonSet_properties {d : ℕ} [NeZero d] {Ω : Type*}
    {μ : Ω → VectorMeasure (Vec d) (Mat d)} (hμ : ∀ ω E, MeasurableSet E → (μ ω E).PosSemidef)
    {S : Set (EReal × EReal)} (hS : MeasurableSet S) {Z : Set (VectorMeasure (Vec d) (Mat d))}
    (hZr : Z ⊆ range (fun ω ↦ dimRestrict S (μ ω) (hμ ω))) (hZc : IsWeakSeqCompact Z) (s₀ J : ℕ)
    {K a : ℝ} (hK : 1 ≤ K) (ha : 0 < a) :
    IsClosed {p : ProbabilityMeasure (Vec d) | (p : Measure (Vec d)) ∈ commonSet Z s₀ J K a} ∧
      ∀ p ∈ commonSet Z s₀ J K a, IsProbabilityMeasure p →
        ENNReal.ofReal (a / (2 * K)) ≤ p {x | localDims p x ∈ S} := by
  have hA : ∀ A ∈ Z, ∃ (B : VectorMeasure (Vec d) (Mat d))
      (hB : ∀ E, MeasurableSet E → (B E).PosSemidef), A = dimRestrict S B hB := fun A hA ↦ by
    obtain ⟨ω, rfl⟩ := hZr hA
    exact ⟨_, hμ ω, rfl⟩
  refine ⟨isClosed_commonSet hZc (fun A hAZ ↦ ?_) (fun A hAZ E hE ↦ ?_) s₀ J K a,
    fun p hp _ ↦ le_measure_of_mem_commonSet hS hA hK ha hp⟩
  · obtain ⟨B, hB, rfl⟩ := hA A hAZ
    exact posSemidef_dimRestrict hB hS
  · obtain ⟨B, hB, rfl⟩ := hA A hAZ
    exact dimRestrict_inter hB hS hE isClosed_closure.measurableSet (ivcells_cube_two_subset.trans subset_closure)

open Classical in
/-- **The claim of Step 2.** The constants `s₀, J, K, a`, the length `H` of the blocks and the position `B`
of the cells in the blocks depend only on `d` and `c_*`. For every set `S` of pairs which carries half of the
mean energy of `A_*` there is a set `Z` of restricted energy measures such that `F_S = commonSet Z s₀ J K a`
is closed, its probability measures give mass at least `a / (2K)` to the points with local dimensions in
`S`, and the normalized measures of the cells of the scales `-2 - (jH + B)` recur in `F_S`. -/
theorem exists_recurrence (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ (s₀ J H B : ℕ) (K a γ₀ : ℝ), B < H ∧ 1 ≤ K ∧ 0 < a ∧ 0 < γ₀ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ (hμ : ∀ ω E, MeasurableSet E → (μ ω E).PosSemidef) (S : Set (EReal × EReal)), MeasurableSet S →
      (∫⁻ ω, traceMeasure (μ ω) (hμ ω) (cube 0 (-2)) ∂M.P.toMeasure) / 2 ≤
        ∫⁻ ω, traceMeasure (μ ω) (hμ ω) (dimSet S (μ ω) (hμ ω)) ∂M.P.toMeasure →
      ∃ Z : Set (VectorMeasure (Vec d) (Mat d)), Z ⊆ Set.range (fun ω ↦ dimRestrict S (μ ω) (hμ ω)) ∧
        IsWeakSeqCompact Z ∧
        IsClosed {p : ProbabilityMeasure (Vec d) | (p : Measure (Vec d)) ∈ commonSet Z s₀ J K a} ∧
        (∀ p ∈ commonSet Z s₀ J K a, IsProbabilityMeasure p →
          ENNReal.ofReal (a / (2 * K)) ≤ p {x | localDims p x ∈ S}) ∧
        ∀ᵐ ω ∂M.P.toMeasure, ∀ᵐ x ∂(traceMeasure (μ ω) (hμ ω)).restrict (cube 0 (-2)),
          ∀ᶠ k : ℕ in atTop, k ≤ 2 * {j ∈ Finset.range k |
            cellLaw (traceMeasure (μ ω) (hμ ω)) (-2 - ((j * H + B : ℕ) : ℤ))
              (cellOf (-2 - ((j * H + B : ℕ) : ℤ)) x) ∈ commonSet Z s₀ J K a}.card := by
  have : NeZero d := ⟨by omega⟩
  -- the constants, in the order of the source
  obtain ⟨β, J, s₀, hβ, hJ, hs, Hcount⟩ := exists_success_count d hd cstar hcstar
  obtain ⟨g, hgeo⟩ := exists_geometry_count d
  obtain ⟨_, cz, γ₁, -, hcz, hγ₁, Hcmp⟩ := exists_successful_comparison d hd cstar hcstar
  obtain ⟨η, b, ε₂, hη, hb, hε₂, Hcmp⟩ := Hcmp β (2 ^ 32) g s₀ s₀ hβ (by positivity)
  obtain ⟨γ₂, hγ₂, Hcount⟩ := Hcount g b hb η ε₂ hη.1 hε₂.1
  obtain ⟨γ₃, hγ₃, Hσ⟩ := exists_sigmaBar_window_le d hcstar.1
  obtain ⟨γ₄, hγ₄, Hdim⟩ := exists_lt_lowerLocalDim d hd cstar hcstar
    (θ := 1 / (2 * (b + g + 3 : ℕ) * Real.log 3)) (by have := Real.log_pos (by norm_num : (1 : ℝ) < 3); positivity)
  obtain ⟨γ₅, hγ₅, Hface⟩ := Cells.exists_ae_energyMeasureOf_faces d hd cstar hcstar
  set Kσ : ℝ := 2 * 3 ^ (s₀ + 2) with hKσ
  set K : ℝ := max 1 (2 * Kσ * (3 ^ s₀) ^ d / cz ^ 2) with hK
  have hJβ : 0 < J * β := mul_pos (Nat.cast_pos.2 hJ) hβ
  refine ⟨s₀, J, b + g + 3, b + g + 2, K, J * β, min (min γ₁ γ₂) (min γ₃ (min γ₄ γ₅)), by omega,
    le_max_left _ _, hJβ, lt_min (lt_min hγ₁.1 hγ₂) (lt_min hγ₃ (lt_min hγ₄ hγ₅)), ?_⟩
  intro γ hγ hle M hM hrot μ hμE hμ S hS hhalf
  simp only [le_min_iff] at hle
  obtain ⟨⟨hle1, hle2⟩, hle3, hle4, hle5⟩ := hle
  obtain ⟨Z, hZr, hZc, hcount⟩ := Hcount γ hγ hle2 M hM hrot μ hμE hμ S hS hhalf
  obtain ⟨hcl, hmass⟩ := commonSet_properties hμ hS hZr hZc s₀ J (le_max_left _ _ : 1 ≤ K) hJβ
  refine ⟨Z, hZr, hZc, hcl, hmass, ?_⟩
  -- the chains
  obtain ⟨ν, -, hν⟩ := exists_seq_windowCentre M hM hcstar.1 hrot hμE s₀
  have hface : ∀ᵐ ω ∂M.P.toMeasure, ∀ (n : ℤ) (z : Fin d → ℤ),
      traceMeasure (μ ω) (hμ ω) (frontier (cube (latticePt n z) n)) = 0 :=
    (Hface γ hγ hle5 M hM hrot μ hμE).mono fun ω ⟨_, h⟩ ↦ (h none).2.1
  have hbad : ∀ᵐ ω ∂M.P.toMeasure, ∀ x ∈ cube (0 : Vec d) (-2), ∀ j,
      IsFailure (commonSet Z s₀ J K (J * β)) (traceMeasure (μ ω) (hμ ω)) b g j x →
      ∀ᶠ n in atTop, ¬ IsSuccessful { M with nu := (ν n).1, nu_pos := (ν n).2 } S μ hμ Z β η ε₂ J s₀ b
        (blockScale b g j) (latticePt (blockScale b g j) (cellOf (blockScale b g j) x))
        (latticePt (blockScale b g j - 1) (cellOf (blockScale b g j - 1) x)) ω := by
    obtain rfl := hM.1
    filter_upwards [hν, hface] with ω h1 h2 x hx j hj
    refine eventually_not_isSuccessful (g := g) (u := blockTop b g j) M hμ hμE.1 hS hJ hs h1.1 h1.2 h2 hcz hβ
      (fun v r ↦ Hσ _ { M with nu := v.1, nu_pos := v.2 } hM hle3 s₀ r)
      (fun v r hr q ρ z hVU hU hsucc h0 hdens ↦ ?_) (le_max_right _ _) hx
      (by simp only [blockScale]; push_cast; ring) (by rw [blockTop_eq]; omega) hj.1 hj.2.1 hj.2.2.1 hj.2.2.2
    obtain ⟨a, ζ, -, h3⟩ := Hcmp _ { M with nu := v.1, nu_pos := v.2 } hM hle1 S μ hμ Z J hs r hr q ρ z ω
      hVU hU hsucc h0 hdens
    exact ⟨a, ζ, h3⟩
  let τ (ω : ℤ → ShellField d) : Measure (Vec d) := traceMeasure (μ ω) (hμ ω)
  let G (x : Vec d) (n j : ℕ) (ω : ℤ → ShellField d) : Prop :=
    IsSuccessful { M with nu := (ν n).1, nu_pos := (ν n).2 } S μ hμ Z β η ε₂ J s₀ b
      (blockScale b g j) (latticePt (blockScale b g j) (cellOf (blockScale b g j) x))
      (latticePt (blockScale b g j - 1) (cellOf (blockScale b g j - 1) x)) ω
  have hG (k : ℕ) (x : Vec d) (n : ℕ) :
      M.P.toMeasure {ω | 3 * k < 16 * (Finset.univ.filter fun j : Fin k ↦ ¬ G x n j ω).card} ≤
        ENNReal.ofReal (4 * Real.exp (-k)) := hcount (ν n) k x
  have hfail (k : ℕ) (x) (hx : x ∈ cube (0 : Vec d) (-2)) :
      M.P.toMeasure {ω | 3 * k < 16 * {j ∈ Finset.range k |
        IsFailure (commonSet Z s₀ J K (J * β)) (τ ω) b g j x}.card} ≤ ENNReal.ofReal (4 * Real.exp (-k)) :=
    measure_failure_le (hG k x) (hbad.mono fun ω h ↦ h x hx)
  exact ae_eventually_le_card (τ := τ) (fun ω ↦ isFiniteMeasure_traceMeasure _ (hμ ω))
    hface (Hdim γ hγ hle4 M hM hrot μ hμE hμ) (hgeo b) hfail

end ScalarMultifractal.One.Pair
