module

public import SpontaneousStochasticity.LimitSelection.ZeroIterate
import SpontaneousStochasticity.LimitSelection.ResolventStep

/-! # Sup-norm convergence of the killed iterates -/

public section

namespace SpontaneousStochasticity.LimitSelection

open DivergenceFormProcess.Form Filter Homogenization MeasureTheory Resolvent Set
open ZeroTraceSobolev
open scoped BoundedContinuousFunction Topology ZeroAtInfty

variable {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
  (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
  (h : Interfaces.Gridselect.killedResolventsConverge hd hg j) (M : ℕ+)

private theorem selection_product_load_error
    (f : C₀(openCube (0 : Vec d) (3 ^ M.val), ℝ))
    (v w : C(closure (openCube (0 : Vec d) (3 ^ M.val)), ℝ))
    (hw : ∀ x : closure (openCube (0 : Vec d) (3 ^ M.val)), (x : Vec d) ∉ openCube (0 : Vec d) (3 ^ M.val) → w x = 0)
    (a : KilledBoundedLoad (openCube (0 : Vec d) (3 ^ M.val)))
    (ha : ∀ᵐ x ∂volume.restrict (openCube (0 : Vec d) (3 ^ M.val)),
      ∀ hx : x ∈ closure (openCube (0 : Vec d) (3 ^ M.val)), a.1 x = v ⟨x, hx⟩) :
    let Q := openCube (0 : Vec d) (3 ^ M.val)
    letI : CompactSpace (closure Q) := isCompact_iff_compactSpace.mp
      (killed_openCube_domain 0 (3 ^ M.val)).isBoundedDomain.isBounded.isCompact_closure
    let g : C₀(openCube (0 : Vec d) (3 ^ M.val), ℝ) := f *
      (show C₀(openCube (0 : Vec d) (3 ^ M.val), ℝ) from selectionRestrictZero 0 (3 ^ M.val) w hw)
    ∀ᵐ x ∂volume.restrict Q,
      |(killedLoadProduct (selectionCubeLoad 0 (3 ^ M.val) f.toBCF) a).1 x -
        (selectionCubeLoad 0 (3 ^ M.val) g.toBCF).1 x| ≤ ‖f.toBCF‖ * dist (α := C(closure Q, ℝ)) v w := by
  intro Q g
  let : CompactSpace (closure Q) := isCompact_iff_compactSpace.mp
    (killed_openCube_domain (0 : Vec d) (3 ^ M.val)).isBoundedDomain.isBounded.isCompact_closure
  let fL := selectionCubeLoad (0 : Vec d) (3 ^ M.val) f.toBCF
  let gL := selectionCubeLoad (0 : Vec d) (3 ^ M.val) g.toBCF
  change ∀ᵐ x ∂volume.restrict Q, |(killedLoadProduct fL a).1 x - gL.1 x| ≤ _
  filter_upwards [selectionCubeLoad_ae 0 (3 ^ M.val) f.toBCF,
    selectionCubeLoad_ae 0 (3 ^ M.val) g.toBCF, killedLoadMultiplier_ae fL a.1,
    ha, ae_restrict_mem (μ := volume) (killed_openCube_domain (0 : Vec d) (3 ^ M.val)).isOpen.measurableSet]
    with x hfx hgx hmul hav hx
  have hxQ : x ∈ Q := hx
  let y : closure Q := ⟨x, subset_closure hxQ⟩
  have hfval : fL.1 x = f ⟨x, hx⟩ := by
    exact hfx.trans (Viscous.extendCubeDatum_apply _ _ _ |>.trans (dite_eq_left hxQ))
  have hgval : gL.1 x = f ⟨x, hx⟩ * w y := by
    exact hgx.trans (Viscous.extendCubeDatum_apply _ _ _ |>.trans (dite_eq_left hxQ))
  change |killedLoadMultiplier fL a.1 x - gL.1 x| ≤ _
  rw [hmul, hfval, hgval, hav y.2, ← mul_sub, abs_mul, dist_eq_norm]
  exact mul_le_mul (by
    change |f.toBCF ⟨x, hx⟩| ≤ _
    simpa only [Real.norm_eq_abs] using f.toBCF.norm_coe_le_norm ⟨x, hx⟩)
    (by simpa only [ContinuousMap.sub_apply, Real.norm_eq_abs] using
      (v - w).norm_coe_le_norm y) (abs_nonneg _) (norm_nonneg _)

/-- The positive-viscosity iterate converges on the closed cube to the nested
zero-viscosity iterate, as in `sections/08-limit.tex:44–48`. -/
theorem selectionZeroIterate_isClosedCubeIterateLimit
    (lam : Ioi (0 : ℝ)) (f : C₀(triadicCube d M, ℝ))
    (tail : List (Ioi (0 : ℝ) × C₀(triadicCube d M, ℝ))) :
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    Interfaces.Closed.isClosedCubeIterateLimit hd hg j false 0 (pow_pos zero_lt_three M.val)
      lam (selectionCubeLoad 0 (3 ^ M.val) f.toBCF)
      (tail.map fun p => (p.1, selectionCubeLoad 0 (3 ^ M.val) p.2.toBCF))
      (selectionZeroIterate hd hg j h M lam f tail).1 := by
  let : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
  let r : ℝ := 3 ^ M.val
  let hr : 0 < r := pow_pos zero_lt_three _
  let Q := openCube (0 : Vec d) r
  let : CompactSpace (closure Q) := isCompact_iff_compactSpace.mp
    (killed_openCube_domain 0 r).isBoundedDomain.isBounded.isCompact_closure
  let F := comap (Subtype.val : Ioi (0 : ℝ) → ℝ) (𝓝[>] (0 : ℝ))
  induction tail generalizing lam f with
  | nil => exact selectionZeroStep_spec hd hg j h M lam f
  | cons p tail ih =>
    let w := selectionZeroIterate hd hg j h M p.1 p.2 tail
    let load := selectionCubeLoad 0 r p.2.toBCF
    let loads := tail.map fun q => (q.1, selectionCubeLoad 0 r q.2.toBCF)
    let v (nu : Ioi (0 : ℝ)) := killedIteratedResolventRep hd hg j 0 hr nu p.1 load loads
    have hv : Tendsto v F (𝓝 w.1) := (ih p.1 p.2).1
    let g : C₀(triadicCube d M, ℝ) := f *
      (show C₀(triadicCube d M, ℝ) from selectionRestrictZero 0 r w.1 w.2)
    let G := selectionCubeLoad 0 r g.toBCF
    let a (nu : Ioi (0 : ℝ)) :=
      killedBoundedResolvent hg j 0 r nu p.1 (killedIteratedLoad hg j 0 r nu load loads)
    let fL := selectionCubeLoad 0 r f.toBCF
    let R (nu : Ioi (0 : ℝ)) (b : KilledBoundedLoad Q) :=
      killedResolventRep hd hg j 0 hr nu.property lam.property.le b.1 b.2
    let u := selectionZeroStep hd hg j h M lam g
    have hu : Tendsto (fun nu => R nu G) F (𝓝 u.1) :=
      (selectionZeroStep_spec hd hg j h M lam g).1
    have hdist (nu : Ioi (0 : ℝ)) :
        dist (R nu (killedLoadProduct fL (a nu))) (R nu G) ≤
          (lam : ℝ)⁻¹ * (‖f.toBCF‖ * dist (v nu) w.1) :=
      selection_killedRep_dist_le hd hg j 0 hr nu lam _ _ (mul_nonneg (norm_nonneg _) dist_nonneg)
        (selection_product_load_error M f (v nu) w.1 w.2 (a nu)
          (killedIteratedResolventRep_spec hd hg j 0 hr nu p.1 load loads).2)
    refine ⟨?_, u.2⟩
    change Tendsto (fun nu => R nu (killedLoadProduct fL (a nu))) F (𝓝 u.1)
    apply tendsto_iff_dist_tendsto_zero.mpr
    have h0 := tendsto_iff_dist_tendsto_zero.mp hv
    have h1 := tendsto_iff_dist_tendsto_zero.mp hu
    have h2 := ((h0.const_mul ‖f.toBCF‖).const_mul ((lam : ℝ)⁻¹)).add h1
    simp only [mul_zero, add_zero] at h2
    exact squeeze_zero (fun _ => dist_nonneg) (fun nu =>
      (dist_triangle _ (R nu G) _).trans (add_le_add (hdist nu) le_rfl)) h2

end SpontaneousStochasticity.LimitSelection
