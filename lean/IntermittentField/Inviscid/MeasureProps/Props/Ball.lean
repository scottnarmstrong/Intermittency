module

public import IntermittentField.Inviscid.MeasureProps.Props.Cut
public import IntermittentField.Inviscid.MeasureProps.Props.Approx
import IntermittentField.Inviscid.Measure.Assembly.Polar
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Geometry of the cutoffs of a sup-ball, and the viscous matrix over a ball

For `Q = B(c, r)`: `φ_m - φ_n` (`m ≥ n`, `1/n ≤ δ`) is bounded by the indicator of `N_δ(∂Q)`
(`ivprop_phi_sub_le`), and `A^ν(φ_m) → (ν/σ̄) ∫_Q JᵗJ` (`ivprop_tendsto_A_ball`) as `m → ∞`, for balls
`Q ⊆ D̄`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology Metric Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ} [NeZero d]

theorem ivprop_ball_ne_univ (c : Vec d) (r : ℝ) : ball c r ≠ univ := fun h ↦
  (isCompact_closedBall c r).ne_univ (eq_univ_of_univ_subset (h ▸ ball_subset_closedBall))

theorem ivprop_frontier_nonempty {c : Vec d} {r : ℝ} (hr : 0 < r) : (frontier (ball c r)).Nonempty :=
  nonempty_frontier_iff.2 ⟨⟨c, mem_ball_self hr⟩, ivprop_ball_ne_univ c r⟩

/-- `φ_m - φ_n ≤ 1_{N_δ(∂Q)}` for `m ≥ n ≥ 1/δ`. -/
theorem ivprop_phi_sub_le {c : Vec d} {r : ℝ} {δ : ℝ} {n m : ℕ} (hn : 0 < n) (hδ : 1 / (n : ℝ) ≤ δ)
    (x : Vec d) : ivprop_phi (ball c r) m x - ivprop_phi (ball c r) n x ≤
      (ivmeasA_nbhd c r δ).indicator (fun _ ↦ (1 : ℝ)) x := by
  by_cases hx : x ∈ ivmeasA_nbhd c r δ
  · rw [indicator_of_mem hx]
    linarith [ivprop_phi_le_one (ball c r) m x, ivprop_phi_nonneg (ball c r) n x]
  · rw [indicator_of_notMem hx]
    by_cases hxQ : x ∈ ball c r
    · obtain ⟨y, hy, hyd⟩ := exists_mem_frontier_infDist_compl_eq_dist hxQ (ivprop_ball_ne_univ c r)
      have h1 : δ ≤ infDist x (ball c r)ᶜ := by
        by_contra h
        exact hx (mem_thickening_iff.2 ⟨y, hy, hyd ▸ not_le.1 h⟩)
      have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
      have : 1 ≤ (n : ℝ) * infDist x (ball c r)ᶜ := by
        rw [div_le_iff₀ hn'] at hδ
        nlinarith
      have h2 : ivprop_phi (ball c r) n x = 1 := by simp [ivprop_phi, this]
      linarith [ivprop_phi_le_one (ball c r) m x]
    · have h0 : infDist x (ball c r)ᶜ = 0 := infDist_zero_of_mem (by simpa using hxQ)
      have := ivprop_phi_nonneg (ball c r) n x
      simp [ivprop_phi, h0]

/-- `(ν/σ̄_0(ν)) ∫_Q JᵗJ` over a set `Q`, as in the second convergence of (e.A.measure). -/
@[expose] noncomputable def ivprop_AQ (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (Q : Set (Vec d))
    (ω : ℤ → ShellField d) : Mat d :=
  (ν.1 / sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0) • Matrix.of fun a b ↦
    ∫ x in Q, ((gradMatrix ν.2 0 ω x).transpose * gradMatrix ν.2 0 ω x) a b

/-- The entries of `JᵗJ` are integrable on `D`. -/
theorem ivprop_integrableOn_entry (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    (a b : Fin d) : IntegrableOn (fun x ↦ ((gradMatrix ν.2 0 ω x).transpose * gradMatrix ν.2 0 ω x) a b)
      (cube (0 : Vec d) 0) := by
  have hσ : 0 < sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 := (Annealed.sigmaBar _ _).2
  have := (ivmeasB_integrable_entry M ν ω a b (g := fun _ ↦ 1) continuous_const).const_mul
    (ν.1 / sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0)⁻¹
  rw [← ivmeasA_cube_zero] at this
  refine this.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  have : (ν.1 / sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0) ≠ 0 := (div_pos ν.2 hσ).ne'
  have hν : (ν.1 : ℝ) ≠ 0 := ν.2.ne'
  simp only [one_mul]
  field_simp

/-- A ball inside `D̄` meets `D` in a set of full measure. -/
theorem ivprop_ball_ae_eq {c : Vec d} {r : ℝ} (hQ : ball c r ⊆ closure (cube (0 : Vec d) 0)) :
    ball c r ∩ cube (0 : Vec d) 0 =ᵐ[volume] ball c r := by
  have ho : IsOpen (cube (0 : Vec d) 0) := (cube_isDomain 0 0).1
  refine ae_eq_set.2 ⟨measure_mono_null (fun x hx ↦ (hx.2 hx.1.1).elim) measure_empty, ?_⟩
  refine measure_mono_null (t := sphere (0 : Vec d) (1 / 2)) (fun x hx ↦ ?_) (Measure.addHaar_sphere _ _ _)
  refine frontier_ball_subset_sphere ?_
  rw [← ivmeasA_cube_zero]
  exact ⟨hQ hx.1, by rw [ho.interior_eq]; exact fun h ↦ hx.2 ⟨hx.1, h⟩⟩

/-- **The viscous matrix over a ball** is the limit of `A^ν(φ_m)`. -/
theorem ivprop_tendsto_A_ball (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    {c : Vec d} {r : ℝ} (hQ : ball c r ⊆ closure (cube (0 : Vec d) 0)) :
    Tendsto (fun m ↦ ivmeasC_A M ν ω (ivprop_phi (ball c r) m)) atTop (𝓝 (ivprop_AQ M ν (ball c r) ω)) := by
  refine tendsto_pi_nhds.2 fun a ↦ tendsto_pi_nhds.2 fun b ↦ ?_
  simp only [ivmeasC_A_apply, ivprop_AQ, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  refine Tendsto.const_mul _ ?_
  have hint := ivprop_integrableOn_entry M ν ω a b
  have h1 : Tendsto (fun m ↦ ∫ x in cube (0 : Vec d) 0, ivprop_phi (ball c r) m x *
      ((gradMatrix ν.2 0 ω x).transpose * gradMatrix ν.2 0 ω x) a b) atTop
      (𝓝 (∫ x in cube (0 : Vec d) 0, (ball c r).indicator (fun _ ↦ (1 : ℝ)) x *
        ((gradMatrix ν.2 0 ω x).transpose * gradMatrix ν.2 0 ω x) a b)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖((gradMatrix ν.2 0 ω x).transpose *
      gradMatrix ν.2 0 ω x) a b‖) (fun m ↦ ((ivprop_continuous_phi _ m).aestronglyMeasurable.mul
        hint.aestronglyMeasurable)) hint.norm (fun m ↦ Filter.Eventually.of_forall fun x ↦ ?_)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    · rw [norm_mul, Real.norm_of_nonneg (ivprop_phi_nonneg _ m x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (ivprop_phi_le_one _ m x)
    · exact (ivprop_tendsto_phi isOpen_ball (nonempty_compl.2 (ivprop_ball_ne_univ c r)) x).mul_const _
  suffices e : ∫ x in cube (0 : Vec d) 0, (ball c r).indicator (fun _ ↦ (1 : ℝ)) x *
      ((gradMatrix ν.2 0 ω x).transpose * gradMatrix ν.2 0 ω x) a b =
      ∫ x in ball c r, ((gradMatrix ν.2 0 ω x).transpose * gradMatrix ν.2 0 ω x) a b by rwa [e] at h1
  have e1 : ∫ x in cube (0 : Vec d) 0, (ball c r).indicator (fun _ ↦ (1 : ℝ)) x *
      ((gradMatrix ν.2 0 ω x).transpose * gradMatrix ν.2 0 ω x) a b =
      ∫ x in cube (0 : Vec d) 0, (ball c r).indicator (fun x ↦
        ((gradMatrix ν.2 0 ω x).transpose * gradMatrix ν.2 0 ω x) a b) x := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ ball c r <;> simp [hx]
  rw [e1, integral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball]
  exact setIntegral_congr_set (ivprop_ball_ae_eq hQ)

end IntermittentField
