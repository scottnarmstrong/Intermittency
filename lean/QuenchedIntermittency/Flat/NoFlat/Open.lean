module

public import QuenchedIntermittency.Flat.NoFlat.Cube
import QuenchedIntermittency.Flat.Gram.Zero
import QuenchedIntermittency.Flat.Gram.Quad
import IntermittentField.Inviscid.Limit.Solution
import IntermittentField.Second.Local.Spectral
import IntermittentField.Second.Pathwise.Norms

/-! # A single event of nonconstancy on every open subset of the unit cube -/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace Metric Homogenization
open AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace QuenchedIntermittency.Flat

variable {d : ℕ}

private theorem qinoflat_basis_sum (ξ : Vec d) : ∑ i, ξ i • basisVec i = ξ := by
  ext j
  simp [basisVec, Finset.sum_apply, Pi.single_apply]

private theorem qinoflat_nc_of_det [NeZero d] {ω : ℤ → ShellField d}
    (T : Vec d →ₗ[ℝ] (Vec d → ℝ)) (hT : ∀ ξ, T ξ = inviscidSolution 0 ξ ω)
    {c : Vec d} {r : ℝ} (hr : 0 < r)
    (hcont : ∀ i : Fin d, Continuous (inviscidSolution 0 (basisVec i) ω))
    (hdet : (qigramMatrix (ball c r) (fun i ↦ inviscidSolution 0 (basisVec i) ω)).det ≠ 0)
    {ξ : Vec d} (hξ : ξ ≠ 0) :
    ¬ ∃ a : ℝ, ∀ x ∈ ball c r, inviscidSolution 0 ξ ω x = a := by
  let Q := ball c r
  let U := fun i : Fin d ↦ inviscidSolution 0 (basisVec i) ω
  have hQ : volume Q < ∞ := measure_ball_lt_top
  let : IsFiniteMeasure (volume.restrict Q) := qigram_isFinite hQ.ne
  have hLp (i : Fin d) : MemLp (U i) 2 (volume.restrict Q) := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn (hcont i).continuousOn
    exact MemLp.of_bound (hcont i).aestronglyMeasurable C
      ((ae_restrict_mem isOpen_ball.measurableSet).mono fun x hx ↦ hC x (ball_subset_closedBall hx))
  let t := Book.Ch02.vecNorm ξ
  have ht : 0 < t := soloc_vecNorm_pos hξ
  let e : Vec d := t⁻¹ • ξ
  have he : Book.Ch02.vecNorm e = 1 := by
    rw [sopath_vecNorm_smul, abs_of_pos (inv_pos.2 ht), inv_mul_cancel₀ ht.ne']
  have he2 := soloc_vecNorm_sq e
  have hsq : ∑ i, e i ^ 2 = 1 := by
    rw [he, one_pow, dotProduct] at he2
    simpa only [pow_two] using he2.symm
  have hcomb (x : Vec d) : ∑ i, e i * U i x = t⁻¹ * inviscidSolution 0 ξ ω x := by
    have hu := congrArg (fun f : Vec d → ℝ ↦ f x) (map_sum T (fun i ↦ e i • basisVec i) Finset.univ)
    rw [qinoflat_basis_sum, map_smul] at hu
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hu
    simpa only [hT] using hu.symm
  rintro ⟨a, ha⟩
  apply hdet
  refine (qigram_det_eq_zero_iff_of_continuousOn isOpen_ball (measure_ball_pos _ _ hr).ne'
    hQ.ne hLp (fun i ↦ (hcont i).continuousOn)).2 ⟨e, hsq, t⁻¹ * a, fun x hx ↦ ?_⟩
  rw [hcomb, ha x hx]

/-- With one event of probability one, every nonzero slope is nonconstant on
every nonempty open subset of the unit cube. -/
theorem qinoflat_ae_unit_open_of_an_or_gaussian (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        (HasPropertyAN M ∨ ∃ cG : ℝ, 0 < cG ∧ HasGaussianComponent M γ cG) →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (ξ : Vec d), ξ ≠ 0 → ∀ V : Set (Vec d),
        IsOpen V → V.Nonempty → V ⊆ cube (0 : Vec d) 0 →
          ¬ ∃ a : ℝ, ∀ x ∈ V, inviscidSolution 0 ξ ω x = a := by
  classical
  obtain ⟨γD, hγD, HD⟩ := qinoflat_ae_det_ne_zero_of_an_or_gaussian d hd cstar hc
  obtain ⟨γI, hγI, HI⟩ := ivlim_ae_inviscidSolution d hd cstar hc.1
  refine ⟨min γD γI, lt_min hγD hγI, fun γ hγ hsmall M hM hrot hlaw ↦ ?_⟩
  obtain ⟨_, _, hi⟩ := HI γ hγ (hsmall.trans (min_le_right _ _))
  obtain ⟨hInv, hLinear⟩ := hi M hM hrot
  let D := cube (0 : Vec d) 0
  let B := {O : countableBasis (Vec d) // (O : Set (Vec d)) ⊆ D}
  have balls (O : B) : ∃ (c : Vec d) (r : ℝ), 0 < r ∧ ball c (r / 2) ⊆ O.1.1 := by
    obtain ⟨x, hx⟩ := nonempty_of_mem_countableBasis O.1.2
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (isOpen_of_mem_countableBasis O.1.2) x hx
    refine ⟨x, 2 * r, by positivity, ?_⟩
    rwa [mul_comm, mul_div_cancel_right₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  choose c r hr hsub using balls
  have hdet := ae_all_iff.2 fun O : B ↦
    HD γ hγ (hsmall.trans (min_le_left _ _)) M hM hrot hlaw (c O) (r O) (hr O) ((hsub O).trans O.2)
  filter_upwards [hdet, hInv, hLinear] with ω hω hInvω hLinω
  let T : Vec d →ₗ[ℝ] (Vec d → ℝ) :=
    { toFun := fun ξ ↦ inviscidSolution 0 ξ ω
      map_add' := fun ξ η ↦ by simpa only [one_smul] using hLinω 0 1 1 ξ η
      map_smul' := fun a ξ ↦ by
        simpa only [zero_smul, add_zero, RingHom.id_apply] using hLinω 0 a 0 ξ 0 }
  have hT (ξ : Vec d) : T ξ = inviscidSolution 0 ξ ω := rfl
  have hcont (i : Fin d) : Continuous (inviscidSolution 0 (basisVec i) ω) :=
    (ivlim_isInviscidLimit_iff.1 (hInvω 0 (basisVec i)).1).1
  intro ξ hξ V hV ⟨x, hx⟩ hVD
  have hBasis : IsTopologicalBasis (countableBasis (Vec d)) := isBasis_countableBasis (Vec d)
  obtain ⟨O, hO, _, hOV⟩ := hBasis.exists_subset_of_mem_open hx hV
  let i : B := ⟨⟨O, hO⟩, hOV.trans hVD⟩
  rintro ⟨a, ha⟩
  exact qinoflat_nc_of_det T hT (half_pos (hr i)) hcont (hω i) hξ
    ⟨a, fun z hz ↦ ha z (hOV (hsub i hz))⟩

/-- Nonconstancy on every nonempty open subset of the unit cube under (AN). -/
theorem qinoflat_ae_unit_open (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → HasPropertyAN M →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (ξ : Vec d), ξ ≠ 0 → ∀ V : Set (Vec d),
        IsOpen V → V.Nonempty → V ⊆ cube (0 : Vec d) 0 →
          ¬ ∃ a : ℝ, ∀ x ∈ V, inviscidSolution 0 ξ ω x = a := by
  obtain ⟨γA, hγA, H⟩ := qinoflat_ae_unit_open_of_an_or_gaussian d hd cstar hc
  exact ⟨γA, hγA, fun γ hγ hsmall M hM hrot hAN ↦ H γ hγ hsmall M hM hrot (Or.inl hAN)⟩

end QuenchedIntermittency.Flat
