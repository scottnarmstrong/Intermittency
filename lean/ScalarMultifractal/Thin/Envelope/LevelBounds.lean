module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.cube_isDomain
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import MatrixChaos.Frozen.Defs.exactLevelSet
public import MatrixChaos.Frozen.Defs.hausdorffDim
public import MatrixChaos.Frozen.Defs.packingDim
public import ScalarMultifractal.Frozen.Defs.energyMeasureOf
import AnomalousScaling.Frozen.Defs.growthExponent
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Exponents.Conventions.Real
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_energyMeasureOf
import ScalarMultifractal.Frozen.pressure_fixed_intensity
import ScalarMultifractal.Levels.Upper.Covering
import ScalarMultifractal.Thin.Envelope.PartitionBounds
import ScalarMultifractal.Thin.Envelope.TreeBounds
import ScalarMultifractal.Thin.Trees.Covering

/-! # The dimensions of the level sets on the parabola (Theorem 3.11)

Source: `sections/09-thin.tex:173-186`. With `q_α = (d + a - α)/(2a)`, the identity
`q α - T₀(q) = F₀(α) + a (q - q_α)²` turns a lower bound of the partition exponents near `q_α` into the upper
bound of the dimensions: for `q_α ≥ 1/2 + δ` the order is `q_α` and the bound is Theorem 3.6 with
Lemma 7.2; for `q_α ≤ 1/2 + δ` the order is the nearest point of `[δ, 1/2]` and the bound is the envelope
with Lemma 9.10. The lower bound is that of the trees. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal

namespace ScalarMultifractal.Thin.Envelope

/-- `q α - T₀(q) = F₀(α) + a (q - q_α)²`. -/
private theorem mul_sub_parabola {a : ℝ} (ha : a ≠ 0) (d α q : ℝ) :
    q * α - (d * (q - 1) - a * q * (q - 1)) =
      d - (d + a - α) ^ 2 / (4 * a) + a * (q - (d + a - α) / (2 * a)) ^ 2 := by
  field_simp
  ring

/-- The upper bounds, almost surely for all the measures and all `t ∈ [d - a - K a, d]` at once. -/
theorem exists_upper_right_end (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) {K ε : ℝ} (hK : 0 ≤ K)
    (hε : 0 < ε) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 → ∀ a : ℝ, a = 2 * γ / ((d : ℝ) + 2) →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
        ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
        ∀ V : Set (Vec d), IsOpen V → V ⊆ cube 0 0 → ∀ t ∈ Set.Icc ((d : ℝ) - a - K * a) d,
          hausdorffDim {x | x ∈ V ∧ lowerLocalDim (energyMeasureOf s (μ ω) hA) x ≤ t} ≤
            ((d - (d + a - t) ^ 2 / (4 * a) + ε * γ : ℝ) : EReal) ∧
          packingDim {x | x ∈ V ∧ upperLocalDim (energyMeasureOf s (μ ω) hA) x ≤ t} ≤
            ((d - (d + a - t) ^ 2 / (4 * a) + ε * γ : ℝ) : EReal) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨δ, hδ, hδ4, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ δ ≤ ε :=
    ⟨min (1 / 4) ε, by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨γ₁, h₁, H₁⟩ := covering_levels d hd cstar hcstar κ hκ (1 + 2 * δ) (3 + K) (by linarith)
    (by linarith) (by linarith)
  obtain ⟨γ₂, C, h₂, hC, H₂⟩ := pressure_fixed_intensity d hd cstar hcstar κ hκ (1 + 2 * δ) (3 + K)
    (by linarith) (by linarith) (by linarith)
  obtain ⟨γ₃, h₃, -, H₃⟩ := exconv_blockLength_threshold hκ.1 (2 * C / ε) one_pos
  refine ⟨min γ₁ (min γ₂ γ₃), by positivity, fun γ hγ hle a ha M hM hrot μ hμ ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨ξe, hval, H₁⟩ := H₁ γ hγ hle.1 M hM hrot
  obtain ⟨ξe', hval', -, -, -, hnear, -⟩ := H₂ γ hγ hle.2.1 M hM hrot
  have ha0 : 0 < a := ha ▸ by positivity
  have haγ : a ≤ γ := by
    rw [ha, div_le_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hh : C * γ / (blockLength κ γ : ℝ) ≤ ε / 2 * γ := by
    have h1 := (H₃ γ hγ hle.2.2).1
    have h2 : 0 < 2 * C / ε := by positivity
    rw [div_le_iff₀ (h2.trans_le h1)]
    rw [div_le_iff₀ hε] at h1
    nlinarith
  filter_upwards [H₁ μ hμ] with ω ⟨_, hω, _⟩ hA s V hV hVD t ht
  set q : ℝ := (d + a - t) / (2 * a) with hq
  have hq1 : 1 / 2 ≤ q := by rw [hq, le_div_iff₀ (by positivity)]; linarith [ht.2]
  have hq2 : q ≤ 1 + K / 2 := by rw [hq, div_le_iff₀ (by positivity)]; linarith [ht.1]
  obtain ⟨b, hb0, hb1, hb2, hbq⟩ : ∃ b : ℝ, 1 / 2 + δ ≤ b ∧ b ≤ (3 + K) / 2 ∧ q ≤ b ∧ b - q ≤ δ :=
    ⟨max q (1 / 2 + δ), le_max_right _ _, max_le (by linarith) (by linarith), le_max_left _ _,
      by rw [sub_le_iff_le_add]; exact max_le (by linarith) (by linarith)⟩
  have hb2' : 2 * b ∈ Set.Icc (1 + 2 * δ) (3 + K) := ⟨by linarith, by linarith⟩
  have h1 := (abs_le.1 (hnear (2 * b) hb2')).2
  rw [← (hval' _ hb2').2 _ (hval _ hb2').1] at h1
  have h2 : b * t - (d * (b - 1) - (ξe (2 * b) - γ * b)) =
      d - (d + a - t) ^ 2 / (4 * a) + a * (b - q) ^ 2 + (ξe (2 * b) - γ * growthExponent d (2 * b)) := by
    rw [hq, growthExponent, ha]
    field_simp
    ring
  have h3 : a * (b - q) ^ 2 ≤ ε / 2 * γ := by
    have h4 : (b - q) ^ 2 ≤ ε / 2 := by nlinarith
    calc a * (b - q) ^ 2 ≤ γ * (ε / 2) := by gcongr
      _ = ε / 2 * γ := mul_comm _ _
  have h4 : ((b * t - (d * (b - 1) - (ξe (2 * b) - γ * b)) : ℝ) : EReal) ≤
      ((d - (d + a - t) ^ 2 / (4 * a) + ε * γ : ℝ) : EReal) := EReal.coe_le_coe_iff.2 (by linarith)
  have h5 := hω s V hV hVD t b ⟨by linarith, by linarith⟩
  exact ⟨h5.1.trans h4, h5.2.trans h4⟩

/-- The upper bounds at the orders `q_α ≤ 1/2 + δ`. -/
private theorem exists_upper_of_small_order (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) {δ ε : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hδε : δ ≤ ε) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 → ∀ a : ℝ, a = 2 * γ / ((d : ℝ) + 2) →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
      ∀ᵐ ω ∂M.P.toMeasure, ∀ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef, ∀ α : ℝ,
          (d + a - α) / (2 * a) ∈ Set.Icc 0 (1 / 2 + δ) →
          hausdorffDim {x | x ∈ cube (0 : Vec d) (-2) ∧ lowerLocalDim (energyMeasureOf s (μ ω) hA) x ≤ α} ≤
              ((d - (d + a - α) ^ 2 / (4 * a) + ε * γ : ℝ) : EReal) ∧
          packingDim {x | x ∈ cube (0 : Vec d) (-2) ∧ upperLocalDim (energyMeasureOf s (μ ω) hA) x ≤ α} ≤
              ((d - (d + a - α) ^ 2 / (4 * a) + ε * γ : ℝ) : EReal) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, h₁, H₁⟩ := exists_le_liminf_partitionExponent d hd cstar hcstar κ hκ
    (half_pos (hδ.trans_le hδε))
  obtain ⟨γ₂, h₂, H₂⟩ := Cells.exists_ae_energyMeasureOf_faces d hd cstar hcstar
  refine ⟨min γ₁ γ₂, lt_min h₁ h₂, fun γ hγ hle a ha M hM hrot μ hμ s ↦ ?_⟩
  filter_upwards [H₁ γ hγ (hle.trans (min_le_left _ _)) M hM hrot μ hμ s,
    H₂ γ hγ (hle.trans (min_le_right _ _)) M hM hrot μ hμ] with ω hω ⟨_, hF⟩ hA α hα
  have ha0 : 0 < a := ha ▸ by positivity
  have haγ : a ≤ γ / 2 := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    rw [ha, div_le_iff₀ (by positivity)]
    nlinarith
  set q' : ℝ := (d + a - α) / (2 * a) with hq'
  obtain ⟨q, hq0, hq1, hqq⟩ : ∃ q : ℝ, 0 < q ∧ q ≤ 1 / 2 ∧ |q - q'| ≤ δ := by
    refine ⟨max δ (min q' (1 / 2)), lt_max_of_lt_left hδ, max_le hδ1 (min_le_right _ _), ?_⟩
    rw [abs_le]
    rcases le_total q' (1 / 2) with h | h
    · rw [min_eq_left h]
      rcases le_total δ q' with h' | h'
      · rw [max_eq_right h']
        constructor <;> linarith
      · rw [max_eq_left h']
        constructor <;> linarith [hα.1]
    · rw [min_eq_right h, max_eq_right hδ1]
      constructor <;> linarith [hα.2]
  have hb := covering_partition d hd (energyMeasureOf s (μ ω) hA) (hF s).1 (hF s).2.1 q hq0
    (by linarith) α
  have hl := hω hA q hq0 hq1
  rw [← ha] at hl
  have h1 : a * (q - q') ^ 2 ≤ ε / 2 * γ := by
    have h2 : (q - q') ^ 2 ≤ δ := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (q - q')]
    calc a * (q - q') ^ 2 ≤ γ / 2 * ε := by gcongr; exact h2.trans hδε
      _ = ε / 2 * γ := by ring
  have h2 := mul_sub_parabola ha0.ne' d α q
  have h3 : q * α - (d * (q - 1) - a * q * (q - 1) - ε / 2 * γ) ≤
      d - (d + a - α) ^ 2 / (4 * a) + ε * γ := by
    linarith
  have h4 := (EReal.sub_le_sub (le_refl ((q * α : ℝ) : EReal)) hl).trans
    (EReal.coe_le_coe_iff.2 h3)
  exact ⟨hb.1.trans h4, hb.2.trans h4⟩

/-- **(e.thin.levels)**: the lower bound for the exact level set, and the upper bounds for the sets
`{dim_loc ≤ α}` and `{Dim_loc ≤ α}`, almost surely for all `α ∈ [d - (1 + K)a, d + a]` at once. -/
theorem exists_level_bounds (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) {K ε : ℝ} (hK : 0 ≤ K)
    (hε : 0 < ε) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 → ∀ a : ℝ, a = 2 * γ / ((d : ℝ) + 2) →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
      ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
        0 < energyMeasureOf s (μ ω) hA (cube 0 (-2)) →
        ∀ α ∈ Set.Icc ((d : ℝ) - (1 + K) * a) (d + a),
          ((d - (d + a - α) ^ 2 / (4 * a) - ε * γ : ℝ) : EReal) ≤
              hausdorffDim (exactLevelSet (energyMeasureOf s (μ ω) hA) α (cube 0 (-2))
                (cube_isDomain 0 (-2)).1) ∧
          hausdorffDim {x | x ∈ cube (0 : Vec d) (-2) ∧ lowerLocalDim (energyMeasureOf s (μ ω) hA) x ≤ α} ≤
              ((d - (d + a - α) ^ 2 / (4 * a) + ε * γ : ℝ) : EReal) ∧
          packingDim {x | x ∈ cube (0 : Vec d) (-2) ∧ upperLocalDim (energyMeasureOf s (μ ω) hA) x ≤ α} ≤
              ((d - (d + a - α) ^ 2 / (4 * a) + ε * γ : ℝ) : EReal) := by
  have : NeZero d := ⟨by omega⟩
  have hδ : 0 < min (1 / 4) ε := by positivity
  have hδ4 : min (1 / 4) ε ≤ 1 / 4 := min_le_left _ _
  obtain ⟨γ₁, h₁, H₁⟩ := exists_upper_right_end d hd cstar hcstar κ hκ hK hε
  obtain ⟨γ₂, h₂, H₂⟩ := exists_upper_of_small_order d hd cstar hcstar κ hκ hδ (by linarith)
    (min_le_right _ _)
  obtain ⟨γ₃, h₃, H₃⟩ := exists_tree_bounds d hd cstar hcstar κ hκ
    (isCompact_Icc (a := -(2 / ((d : ℝ) + 2))) (b := 2 * (1 + K) / ((d : ℝ) + 2)))
    Set.Icc_subset_Ici_self hε
  obtain ⟨γ₄, h₄, H₄⟩ := Cells.exists_ae_energyMeasureOf_faces d hd cstar hcstar
  refine ⟨min (min γ₁ γ₂) (min γ₃ γ₄), by positivity, fun γ hγ hle a ha M hM hrot μ hμ s ↦ ?_⟩
  simp only [le_min_iff] at hle
  filter_upwards [H₁ γ hγ hle.1.1 a ha M hM hrot μ hμ, H₂ γ hγ hle.1.2 a ha M hM hrot μ hμ s,
    H₃ γ hγ hle.2.1 M hM hrot μ hμ s, H₄ γ hγ hle.2.2 M hM hrot μ hμ] with ω h₁ h₂ h₃ ⟨hA, _⟩
  refine ⟨hA, fun hpos α hα ↦ ⟨?_, ?_⟩⟩
  · have hx : (d - α) / γ ∈ Set.Icc (-(2 / ((d : ℝ) + 2))) (2 * (1 + K) / ((d : ℝ) + 2)) := by
      rw [Set.mem_Icc, le_div_iff₀ hγ, div_le_iff₀ hγ]
      have e1 : -(2 / ((d : ℝ) + 2)) * γ = -a := by rw [ha]; ring
      have e2 : 2 * (1 + K) / ((d : ℝ) + 2) * γ = (1 + K) * a := by rw [ha]; ring
      rw [e1, e2]
      constructor <;> linarith [hα.1, hα.2]
    have h := (h₃ hA hpos _ hx).1
    have e : (d : ℝ) - γ * ((d - α) / γ) = α := by field_simp; ring
    simp only [e] at h
    refine le_trans (le_of_eq (congrArg _ ?_)) h
    rw [ha]
    field_simp
    ring
  · have ha0 : 0 < a := ha ▸ by positivity
    have hq0 : 0 ≤ (d + a - α) / (2 * a) := div_nonneg (by linarith [hα.2]) (by positivity)
    have hq1 : (d + a - α) / (2 * a) ≤ 1 + K / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [hα.1]
    rcases le_total ((d + a - α) / (2 * a)) (1 / 2 + min (1 / 4) ε) with h | h
    · exact h₂ hA α ⟨hq0, h⟩
    · have hsub : cube (0 : Vec d) (-2) ⊆ cube 0 0 := cube_sub_two_subset 0 0
      refine h₁ hA s (cube 0 (-2)) (cube_isDomain 0 (-2)).1 hsub α ⟨by linarith [hα.1], ?_⟩
      rw [le_div_iff₀ (by positivity)] at h
      nlinarith [mul_pos hδ ha0]

end ScalarMultifractal.Thin.Envelope
