module

public import AnomalousScaling.TwoLevel.Window.Motion
import AnomalousScaling.Frozen.eq_freshMatrix_iff
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.TwoLevel.Defs.LinearSlope
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Prelim.HomogDet.Transport

/-!
# The functions of a two-level configuration on a window

AZ `sections/09-two-levels.tex:55`: the objects of Definition `d.two.level`(a),(b) for a window
`R(x + □_m)` of scale `m` in place of `□_m`, through the pullback of Lemma `l.pre.pullback`(b).
The configuration (scales, the pair `i = (z, z')`, chains, root) is that of the origin; the child,
grandchild and parent of the window are `rotCube R (x + latticePt n i.1.1) L`,
`rotCube R (x + latticePt n i.1.2) L'` and `rotCube R x m`.

Each object is defined from the origin object of the environment `ω^{R,x}` and the slope `Rᵗξ`,
and the theorems below say that it is the corresponding object of the window: it solves the window
problem, with the affine data `ℓ_ζ(p) = ζ·p` of `F`.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} {n L' L m : ℤ} {R : Mat d}

/-! ### The objects -/

/-- `u[ξ]` of the window. -/
@[expose] noncomputable def windowU (M : ABKModel d) (n m : ℤ) (R : Mat d) (x : Vec d)
    (ω : ℤ → ShellField d) (ξ : Vec d) : Vec d → ℝ :=
  fun p ↦ twoU M n m (envPull R x ω) (matVecMul (matTranspose R) ξ) (windowCoord R x p) +
    vecDot ξ (matVecMul R x)

/-- The fresh matrix `T` of the window. -/
@[expose] noncomputable def windowFresh (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (R : Mat d) (x : Vec d) (i : pairIndex d n L' L m) (ω : ℤ → ShellField d) : Mat d :=
  R * blockFresh M hs i (envPull R x ω) * matTranspose R

/-- `v[ξ]` of the window. -/
@[expose] noncomputable def windowV (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (R : Mat d) (x : Vec d) (i : pairIndex d n L' L m) (ω : ℤ → ShellField d) (ξ : Vec d) :
    Vec d → ℝ :=
  fun p ↦ twoV M hs i (envPull R x ω) (matVecMul (matTranspose R) ξ) (windowCoord R x p) +
    vecDot (matVecMul (1 + windowFresh M hs R x i ω) ξ) (matVecMul R x)

/-- `w[ξ] = u[ξ] - v[ξ]` of the window. -/
@[expose] noncomputable def windowW (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (R : Mat d) (x : Vec d) (i : pairIndex d n L' L m) (ω : ℤ → ShellField d) (ξ : Vec d) :
    Vec d → ℝ :=
  fun p ↦ windowU M n m R x ω ξ p - windowV M hs R x i ω ξ p

/-- The coarse slope `Σ` of the window. -/
@[expose] noncomputable def windowSlope (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (R : Mat d) (x : Vec d) (i : pairIndex d n L' L m) (ω : ℤ → ShellField d) : Mat d :=
  R * coarseSlope M hs i (envPull R x ω) * matTranspose R

/-! ### Geometry and linear algebra -/

theorem latticePt_zero (n : ℤ) : latticePt n (0 : Fin d → ℤ) = 0 := by
  funext k
  simp [latticePt]

/-- The cube `3^n y + □_k` is the preimage of the cube `R(x + 3^n y + □_k)` of the window. -/
theorem cube_latticePt_eq_preimage (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d)
    (n k : ℤ) (y : Fin d → ℤ) :
    cube (latticePt n y) k =
      (fun q ↦ matVecMul R (q + x)) ⁻¹' rotCube R (x + latticePt n y) k :=
  (preimage_rigid_rotCube hR x _ k).symm

/-- The parent `□_m` is the preimage of the window `R(x + □_m)`. -/
theorem cube_parent_eq_preimage (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d)
    (n m : ℤ) :
    cube (latticePt n (0 : Fin d → ℤ)) m =
      (fun q ↦ matVecMul R (q + x)) ⁻¹' rotCube R x m := by
  have h := cube_latticePt_eq_preimage hR x n m 0
  rwa [latticePt_zero, add_zero, ← latticePt_zero (d := d) n] at h

theorem transpose_mulVec_conj (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (A : Mat d)
    (ξ : Vec d) :
    matVecMul (matTranspose R) (matVecMul (R * A * matTranspose R) ξ) =
      matVecMul A (matVecMul (matTranspose R) ξ) := by
  change (matTranspose R).mulVec ((R * A * matTranspose R).mulVec ξ) =
    A.mulVec ((matTranspose R).mulVec ξ)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    orthogonal_transpose_mul hR, Matrix.one_mul]

theorem transpose_mulVec_one_add_conj (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (A : Mat d)
    (ξ : Vec d) :
    matVecMul (matTranspose R) (matVecMul (1 + R * A * matTranspose R) ξ) =
      matVecMul (1 + A) (matVecMul (matTranspose R) ξ) := by
  have h : (1 : Mat d) + R * A * matTranspose R = R * (1 + A) * matTranspose R := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, orthogonal_mul_transpose hR]
  rw [h, transpose_mulVec_conj hR]

/-- The zero forcing is invariant under the pull-back. -/
private theorem rigidPullVec_zero_ae (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {x : Vec d}
    {U V : Set (Vec d)} (hUV : V = (fun q ↦ matVecMul R (q + x)) ⁻¹' U) :
    ∀ᵐ q ∂volume.restrict V, (0 : VectorL2 V) q = rigidPullVec R x (0 : VectorL2 U) q := by
  filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict V),
    (measurePreserving_cubeMotion hR x hUV).quasiMeasurePreserving.ae
      (Lp.coeFn_zero (Vec d) 2 (volume.restrict U))] with q h1 h2
  rw [h1, rigidPullVec, h2]
  exact (Matrix.mulVec_zero (matTranspose R)).symm

/-! ### Integrability at the origin -/

/-! ### The objects are those of the window -/

/-- `u[ξ] = F(R(x + □_m), ξ, 0; a_m)`, and `∇u[ξ] = R ∇u_{ω^{R,x}}[Rᵗξ](T⁻¹·)`. -/
theorem windowU_ae_eq [NeZero d] (M : ABKModel d) (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (n m : ℤ) (x : Vec d) (ω : ℤ → ShellField d) (ξ : Vec d) :
    (windowU M n m R x ω ξ =ᵐ[volume.restrict (rotCube R x m)]
      solutionFun (rotCube R x m) (rotCube_isDomain hR x m) (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (rotCube_isDomain hR x m).2.1) ξ 0) ∧
    ∀ᵐ p ∂volume.restrict (rotCube R x m),
      solutionGrad (rotCube R x m) (rotCube_isDomain hR x m) (coeffField M.nu m ω)
          (coeffField_isUniformlyElliptic M.nu_pos m ω (rotCube_isDomain hR x m).2.1) ξ 0 p =
        matVecMul R (solutionGrad (cube (latticePt n (0 : Fin d → ℤ)) m) (cube_isDomain _ m)
          (coeffField M.nu m (envPull R x ω))
          (coeffField_isUniformlyElliptic M.nu_pos m _ (cube_isDomain _ m).2.1)
          (matVecMul (matTranspose R) ξ) 0 (windowCoord R x p)) := by
  have hUV := cube_parent_eq_preimage hR x n m
  have h := solution_windowCoord hR (isOpenBoundedConvexDomain_rotCube hR x m)
    (isBox_cube (latticePt n (0 : Fin d → ℤ)) m).isDomain hUV (rotCube_isDomain hR x m)
    (cube_isDomain _ m) (rigidPull_coeffField hR x M.nu m ω).symm
    (coeffField_isUniformlyElliptic M.nu_pos m ω (rotCube_isDomain hR x m).2.1)
    (coeffField_isUniformlyElliptic M.nu_pos m _ (cube_isDomain _ m).2.1) ξ 0 0
    (rigidPullVec_zero_ae hR hUV)
  exact ⟨h.1.mono fun p hp ↦ hp.symm, h.2⟩

/-- `R (f)_D = (R f(T⁻¹·))_{TD}`. -/
private theorem volumeAverageVec_windowCoord (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {x : Vec d} {U V : Set (Vec d)} (hUV : V = (fun q ↦ matVecMul R (q + x)) ⁻¹' U)
    {F : Vec d → Vec d} (hF : ∀ j, IntegrableOn (fun q ↦ F q j) V) :
    volumeAverageVec U (fun p ↦ matVecMul R (F (windowCoord R x p))) =
      matVecMul R (volumeAverageVec V F) := by
  funext a
  have hmp := measurePreserving_windowCoord hR hUV
  have hint : ∀ j, IntegrableOn (fun p ↦ F (windowCoord R x p) j) U := fun j ↦
    hmp.integrable_comp_of_integrable (hF j)
  have hsum : volumeAverage U (fun p ↦ ∑ j, R a j * F (windowCoord R x p) j) =
      ∑ j, R a j * volumeAverage U (fun p ↦ F (windowCoord R x p) j) := by
    unfold volumeAverage
    rw [integral_finsetSum _ fun j _ ↦ (hint j).const_mul (R a j), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul]; ring
  change volumeAverage U (fun p ↦ ∑ j, R a j * F (windowCoord R x p) j) =
    ∑ j, R a j * volumeAverage V (fun q ↦ F q j)
  rw [hsum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [volumeAverage_windowCoord hR hUV fun q ↦ F q j]

/-- `Tξ = (∇F(R(x + □_m), ξ, (k_m - k_L)ξ; σ̄_L I) - ξ)_{I_z}`, the fresh matrix of the window
(Definition `d.fresh`). -/
theorem matVecMul_windowFresh [NeZero d] (M : ABKModel d)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d)
    (i : pairIndex d n L' L m) (ω : ℤ → ShellField d) (ξ : Vec d)
    (g : VectorL2 (rotCube R x m))
    (hg : g =ᵐ[volume.restrict (rotCube R x m)] fun p ↦ matVecMul (shellBand ω L m p) ξ) :
    matVecMul (windowFresh M hs R x i ω) ξ =
      volumeAverageVec (rotCube R (x + latticePt n i.1.1) (L - 2)) (fun p ↦
        solutionGrad (rotCube R x m) (rotCube_isDomain hR x m)
          (fun _ ↦ sigmaBar M L • (1 : Mat d))
          (const_isUniformlyElliptic (Annealed.sigmaBar M L).2 _) ξ g p - ξ) := by
  set ω' := envPull R x ω with hω'
  set ξ' := matVecMul (matTranspose R) ξ with hξ'
  have hξ : matVecMul R ξ' = ξ := matVecMul_matVecMul_transpose hR ξ
  have hUV := cube_parent_eq_preimage hR x n m
  have hD : cube (latticePt n i.1.1) (L - 2) ⊆ cube (latticePt n (0 : Fin d → ℤ)) m :=
    (subcube_subset_cube (x := 0) (by lia) hs.2.2 (by simpa using i.2.1)).2.1
  have hg' : MemLp (fun q ↦ matVecMul (shellBand ω' L m q) ξ') 2
      (volume.restrict (cube (latticePt n (0 : Fin d → ℤ)) m)) :=
    memLp_shellBand_mulVec ω' L m (cube_isDomain _ m).2.1 (cube_isDomain _ m).1.measurableSet
      (memLp_two_const_cube _ m ξ')
  set G := solutionGrad (cube (latticePt n (0 : Fin d → ℤ)) m) (cube_isDomain _ m)
    (fun _ ↦ sigmaBar M L • (1 : Mat d))
    (const_isUniformlyElliptic (Annealed.sigmaBar M L).2 _) ξ' (hg'.toLp _) with hG
  have hfresh : matVecMul (blockFresh M hs i ω') ξ' =
      volumeAverageVec (cube (latticePt n i.1.1) (L - 2)) (fun q ↦ G q - ξ') := by
    refine ((eq_freshMatrix_iff M (latticePt n 0) m (m - L).toNat _
      (subcube_subset_cube (x := 0) (by lia) hs.2.2 (by simpa using i.2.1)) ω' _).1 rfl ξ').trans ?_
    have key : ∀ k : ℕ, m - (k : ℤ) = L →
        freshAverage M (latticePt n 0) m k (cube (latticePt n i.1.1) (L - 2)) ω' ξ' =
          volumeAverageVec (cube (latticePt n i.1.1) (L - 2)) (fun q ↦ G q - ξ') := by
      intro k hk
      subst hk
      rfl
    exact key _ (by lia)
  have hdata : ∀ᵐ q ∂volume.restrict (cube (latticePt n (0 : Fin d → ℤ)) m),
      (hg'.toLp _) q = rigidPullVec R x g q := by
    filter_upwards [hg'.coeFn_toLp,
      (measurePreserving_cubeMotion hR x hUV).quasiMeasurePreserving.ae hg] with q h1 h2
    rw [h1, rigidPullVec, h2, transpose_mulVec_shellBand hR]
  have hsol := (solution_windowCoord hR (isOpenBoundedConvexDomain_rotCube hR x m)
    (isBox_cube (latticePt n (0 : Fin d → ℤ)) m).isDomain hUV (rotCube_isDomain hR x m)
    (cube_isDomain _ m) (rigidPull_const_smul_one hR x (sigmaBar M L)).symm
    (const_isUniformlyElliptic (Annealed.sigmaBar M L).2 _)
    (const_isUniformlyElliptic (Annealed.sigmaBar M L).2 _) ξ g (hg'.toLp _) hdata).2
  have hUVD := cube_latticePt_eq_preimage hR x n (L - 2) i.1.1
  have hDW : rotCube R (x + latticePt n i.1.1) (L - 2) ⊆ rotCube R x m := by
    intro p hp
    have h1 : p ∈ windowCoord R x ⁻¹' cube (latticePt n i.1.1) (L - 2) := by
      rwa [← eq_preimage_windowCoord hR hUVD]
    rw [eq_preimage_windowCoord hR hUV]
    exact hD h1
  have hint : ∀ j, IntegrableOn (fun q ↦ (G q - ξ') j) (cube (latticePt n i.1.1) (L - 2)) := by
    intro j
    have : IsFiniteMeasure (volume.restrict (cube (latticePt n (0 : Fin d → ℤ)) m)) :=
      isFiniteMeasure_restrict.2 (cube_isDomain _ m).2.1.measure_lt_top.ne
    have hGm : MemLp G 2 (volume.restrict (cube (latticePt n (0 : Fin d → ℤ)) m)) :=
      (memLp_const ξ').add (Lp.memLp _)
    exact ((memLp_pi_iff.1 (hGm.sub (memLp_const ξ')) j).integrable one_le_two).mono_measure
      (Measure.restrict_mono hD le_rfl)
  rw [show matVecMul (windowFresh M hs R x i ω) ξ =
      matVecMul R (matVecMul (blockFresh M hs i ω') ξ') by
    rw [hξ', ← transpose_mulVec_conj hR, matVecMul_matVecMul_transpose hR]
    rfl, hfresh, ← volumeAverageVec_windowCoord hR hUVD hint]
  have hae : ∀ᵐ p ∂volume.restrict (rotCube R (x + latticePt n i.1.1) (L - 2)),
      matVecMul R (G (windowCoord R x p) - ξ') =
        solutionGrad (rotCube R x m) (rotCube_isDomain hR x m)
          (fun _ ↦ sigmaBar M L • (1 : Mat d))
          (const_isUniformlyElliptic (Annealed.sigmaBar M L).2 _) ξ g p - ξ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hDW hsol] with p hp
    rw [hp, show matVecMul R (G (windowCoord R x p) - ξ') =
      matVecMul R (G (windowCoord R x p)) - matVecMul R ξ' from Matrix.mulVec_sub R _ _, hξ]
  funext j
  exact congrArg _ (integral_congr_ae (hae.mono fun p hp ↦ congrFun hp j))

/-- `v[ξ] = F(W_z, (I + T)ξ, 0; a_L)` on the child of the window. -/
theorem windowV_ae_eq [NeZero d] (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d) (i : pairIndex d n L' L m)
    (ω : ℤ → ShellField d) (ξ : Vec d) :
    windowV M hs R x i ω ξ =ᵐ[volume.restrict (rotCube R (x + latticePt n i.1.1) L)]
      solutionFun (rotCube R (x + latticePt n i.1.1) L) (rotCube_isDomain hR _ L)
        (coeffField M.nu L ω)
        (coeffField_isUniformlyElliptic M.nu_pos L ω (rotCube_isDomain hR _ L).2.1)
        (matVecMul (1 + windowFresh M hs R x i ω) ξ) 0 := by
  have hUV := cube_latticePt_eq_preimage hR x n L i.1.1
  have h := (solution_windowCoord hR (isOpenBoundedConvexDomain_rotCube hR _ L)
    (isBox_cube (latticePt n i.1.1) L).isDomain hUV (rotCube_isDomain hR _ L)
    (cube_isDomain _ L) (rigidPull_coeffField hR x M.nu L ω).symm
    (coeffField_isUniformlyElliptic M.nu_pos L ω (rotCube_isDomain hR _ L).2.1)
    (coeffField_isUniformlyElliptic M.nu_pos L _ (cube_isDomain _ L).2.1)
    (matVecMul (1 + windowFresh M hs R x i ω) ξ) 0 0 (rigidPullVec_zero_ae hR hUV)).1
  rw [windowFresh, transpose_mulVec_one_add_conj hR] at h
  exact h.mono fun p hp ↦ hp.symm

/-- `w[ξ]` of the window is the pull-back of `w[Rᵗξ]` up to the constant `-Tξ·Rx`. -/
theorem windowW_eq (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (R : Mat d) (x : Vec d)
    (i : pairIndex d n L' L m) (ω : ℤ → ShellField d) (ξ : Vec d) :
    windowW M hs R x i ω ξ = fun p ↦
      twoW M hs i (envPull R x ω) (matVecMul (matTranspose R) ξ) (windowCoord R x p) +
        -vecDot (matVecMul (windowFresh M hs R x i ω) ξ) (matVecMul R x) := by
  funext p
  have h : vecDot (matVecMul (1 + windowFresh M hs R x i ω) ξ) (matVecMul R x) =
      vecDot ξ (matVecMul R x) +
        vecDot (matVecMul (windowFresh M hs R x i ω) ξ) (matVecMul R x) := by
    rw [show matVecMul (1 + windowFresh M hs R x i ω) ξ =
        ξ + matVecMul (windowFresh M hs R x i ω) ξ from
      (Matrix.add_mulVec _ _ _).trans (congrArg (· + _) (Matrix.one_mulVec ξ))]
    exact add_dotProduct _ _ _
  rw [windowW, windowU, windowV, twoW, h]
  ring

/-- `Σξ = ∇ℓ(w[ξ], W')` on the window. -/
theorem matVecMul_windowSlope (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d) (i : pairIndex d n L' L m)
    (ω : ℤ → ShellField d) (ξ : Vec d)
    (f : ScalarL2 (rotCube R (x + latticePt n i.1.2) L'))
    (hf : f =ᵐ[volume.restrict (rotCube R (x + latticePt n i.1.2) L')]
      windowW M hs R x i ω ξ) :
    matVecMul (windowSlope M hs R x i ω) ξ =
      affineSlope (rotCube R (x + latticePt n i.1.2) L') (rotCube_isDomain hR _ L') f := by
  have hUV := cube_latticePt_eq_preimage hR x n L' i.1.2
  have hc := (measurePreserving_windowCoord hR hUV).quasiMeasurePreserving.ae
    (coarseCorrection_ae_eq_twoW M hs i (envPull R x ω) (matVecMul (matTranspose R) ξ))
  rw [affineSlope_windowCoord hR hUV (rotCube_isDomain hR _ L') (cube_isDomain _ L') f
    (coarseCorrection M hs i (envPull R x ω) (matVecMul (matTranspose R) ξ))
    (-vecDot (matVecMul (windowFresh M hs R x i ω) ξ) (matVecMul R x)) (by
      filter_upwards [hf, hc] with p h1 h2
      rw [h1, h2, windowW_eq]),
    ← (eq_coarseSlope_iff M hs i (envPull R x ω) _).1 rfl, ← transpose_mulVec_conj hR,
    matVecMul_matVecMul_transpose hR]
  rfl

/-! ### The sizes of the window -/

end AnomalousScaling.TwoLevel
