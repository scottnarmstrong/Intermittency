module

public import AnomalousScaling.Model.Core.Rotation
public import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Normed.Lp.PiLp

/-! # Cut-offs adapted to `vecNorm` balls

06:89 and Step 1 of 06:91: a ball whose closure lies in an open `G` has a slightly larger concentric
ball with the same property (`lrinc_exists_radius`), and there is a smooth compactly supported
`ζ`, equal to one on that ball, with `tsupport ζ ⊆ G` (`lrinc_cutoff`), packaged as an element of
`𝓓(⊤, ℝ)` as in the statement of SS `generatorDomainRegularity`.
-/

public section

open Homogenization Metric Set TopologicalSpace
open scoped Distributions

namespace LagrangianIntermittency

variable {d : ℕ}

private lemma lrinc_vecNorm_eq (x : Vec d) :
    Book.Ch02.vecNorm x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ := rfl

private lemma lrinc_ball_eq (c : Vec d) (ρ : ℝ) :
    {x : Vec d | Book.Ch02.vecNorm (x - c) < ρ} =
      (WithLp.toLp 2 : Vec d → EuclideanSpace ℝ (Fin d)) ⁻¹' ball (WithLp.toLp 2 c) ρ := by
  ext x
  simp [lrinc_vecNorm_eq, dist_eq_norm, ← WithLp.toLp_sub]

private lemma lrinc_closedBall_eq (c : Vec d) (ρ : ℝ) :
    {x : Vec d | Book.Ch02.vecNorm (x - c) ≤ ρ} =
      (WithLp.toLp 2 : Vec d → EuclideanSpace ℝ (Fin d)) ⁻¹' closedBall (WithLp.toLp 2 c) ρ := by
  ext x
  simp [lrinc_vecNorm_eq, dist_eq_norm, ← WithLp.toLp_sub]

private lemma lrinc_closure_le (c : Vec d) (ρ : ℝ) :
    closure {x : Vec d | Book.Ch02.vecNorm (x - c) < ρ} ⊆ {x | Book.Ch02.vecNorm (x - c) ≤ ρ} :=
  closure_minimal (fun _ (hx : Book.Ch02.vecNorm (_ - c) < ρ) => le_of_lt hx) (by
    rw [lrinc_closedBall_eq]; exact isClosed_closedBall.preimage (PiLp.continuous_toLp 2 _))

/-- A slightly larger Euclidean closed ball still lies in `G`. -/
private lemma lrinc_thicken {G : Set (Vec d)} (hG : IsOpen G) {c : Vec d} {ρ : ℝ} (hρ : 0 < ρ)
    (hcl : closure {x : Vec d | Book.Ch02.vecNorm (x - c) < ρ} ⊆ G) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : Vec d, Book.Ch02.vecNorm (x - c) ≤ ρ + ε → x ∈ G := by
  let H := PiLp.homeomorph 2 (fun _ : Fin d => ℝ)
  have hK : closedBall (WithLp.toLp 2 c : EuclideanSpace ℝ (Fin d)) ρ ⊆ H ⁻¹' G := by
    intro y hy
    rw [← closure_ball _ hρ.ne'] at hy
    refine hcl ?_
    have : H y ∈ H '' closure (ball (WithLp.toLp 2 c : EuclideanSpace ℝ (Fin d)) ρ) :=
      ⟨y, hy, rfl⟩
    rw [H.image_closure] at this
    convert this using 2
    rw [lrinc_ball_eq]
    ext x
    refine ⟨fun hx => ⟨WithLp.toLp 2 x, hx, rfl⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    have : WithLp.toLp 2 (H y) = y := rfl
    simpa [this] using hy
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (WithLp.toLp 2 c : EuclideanSpace ℝ (Fin d)) ρ)
    |>.exists_cthickening_subset_open (hG.preimage H.continuous) hK
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have : (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) ∈ cthickening δ
      (closedBall (WithLp.toLp 2 c : EuclideanSpace ℝ (Fin d)) ρ) := by
    rw [cthickening_closedBall hδ.le hρ.le, mem_closedBall, dist_eq_norm, ← WithLp.toLp_sub]
    have h : ‖(WithLp.toLp 2 (x - c) : EuclideanSpace ℝ (Fin d))‖ ≤ ρ + δ := hx
    linarith
  exact hsub this

/-- **Ball geometry** (06:89): if the closure of a `vecNorm` ball lies in an open `G`, so does the
closure of a larger concentric ball. -/
theorem lrinc_exists_radius {G : Set (Vec d)} (hG : IsOpen G) {c : Vec d} {ρ : ℝ} (hρ : 0 < ρ)
    (hcl : closure {x : Vec d | Book.Ch02.vecNorm (x - c) < ρ} ⊆ G) :
    ∃ ρ' : ℝ, ρ < ρ' ∧ closure {x : Vec d | Book.Ch02.vecNorm (x - c) < ρ'} ⊆ G := by
  obtain ⟨ε, hε, hsub⟩ := lrinc_thicken hG hρ hcl
  refine ⟨ρ + ε, by linarith, (lrinc_closure_le c (ρ + ε)).trans fun x hx => hsub x hx⟩

/-- **Cut-off** (06:91): a test function `ζ ∈ 𝓓(⊤, ℝ)` with `tsupport ζ ⊆ G` and `ζ = 1` on the
`vecNorm` ball of radius `ρ'`, whenever the closure of that ball lies in the open set `G`. -/
theorem lrinc_cutoff (G : Opens (Vec d)) {c : Vec d} {ρ' : ℝ} (hρ' : 0 < ρ')
    (hcl : closure {x : Vec d | Book.Ch02.vecNorm (x - c) < ρ'} ⊆ (G : Set (Vec d))) :
    ∃ ζ : 𝓓((⊤ : Opens (Vec d)), ℝ), tsupport (⇑ζ) ⊆ (G : Set (Vec d)) ∧
      ∀ x : Vec d, Book.Ch02.vecNorm (x - c) < ρ' → ζ x = 1 := by
  obtain ⟨ε, hε, hsub⟩ := lrinc_thicken G.isOpen hρ' hcl
  let f : ContDiffBump (WithLp.toLp 2 c : EuclideanSpace ℝ (Fin d)) :=
    ⟨ρ', ρ' + ε, hρ', by linarith⟩
  have hcont : Continuous (WithLp.toLp 2 : Vec d → EuclideanSpace ℝ (Fin d)) :=
    PiLp.continuous_toLp 2 _
  have hsupp : tsupport (fun x : Vec d => f (WithLp.toLp 2 x)) ⊆ (G : Set (Vec d)) := by
    refine (closure_minimal (s := Function.support fun x : Vec d => f (WithLp.toLp 2 x))
      (t := {x | Book.Ch02.vecNorm (x - c) ≤ ρ' + ε}) ?_ ?_).trans fun x hx => hsub x hx
    · intro x hx
      have : (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) ∈ ball (WithLp.toLp 2 c) (ρ' + ε) := by
        rw [← f.support_eq]; exact hx
      exact le_of_lt (by simpa [lrinc_vecNorm_eq, dist_eq_norm, ← WithLp.toLp_sub] using this)
    · rw [lrinc_closedBall_eq]; exact isClosed_closedBall.preimage hcont
  refine ⟨⟨fun x => f (WithLp.toLp 2 x), f.contDiff.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.contDiff,
    f.hasCompactSupport.comp_isClosedEmbedding
      (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).symm.isClosedEmbedding,
    Set.subset_univ _⟩, hsupp, fun x hx => ?_⟩
  exact f.one_of_mem_closedBall (by
    rw [mem_closedBall, dist_eq_norm, ← WithLp.toLp_sub]
    exact le_of_lt hx)

end LagrangianIntermittency
