module

public import AnomalousScaling.Block.Defect12.Chain
public import AnomalousScaling.Frozen.Defs.cellMatrix
public import AnomalousScaling.Frozen.Defs.freshMatrix
public import AnomalousScaling.Frozen.Defs.innerMatrix
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.TwoLevel.Defs.Partition
public import AnomalousScaling.TwoLevel.Defs.ShellBand
public import Algsuperdiff.Section3.Cutoff.Limit
import AnomalousScaling.Block.Defect12.Forcing
import AnomalousScaling.Block.Defect12.Indicator
import AnomalousScaling.Frozen.const_isUniformlyElliptic
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Frozen.cube_isDomain
import AnomalousScaling.Frozen.eq_cellMatrix_iff
import AnomalousScaling.Frozen.eq_freshMatrix_iff
import AnomalousScaling.Frozen.eq_innerMatrix_iff
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.Frozen.memLp_freshForcing
import AnomalousScaling.Frozen.neZero_of_model
import AnomalousScaling.Fresh.Inner.Cells
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.Flux
import AnomalousScaling.Prelim.Compare.Pairing
import AnomalousScaling.Prelim.Pullback.Field
import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderFreezing

/-!
# The identity and the pathwise bound for the defect matrix

AZ Lemma `l.blk.defect`, setup and Steps 1–2 (`sections/10-block.tex:55-111`). Here
`L₀ = n + 2`, `m = L₀ + g`, `V = x + □_m` with `x = 3^n z`, and the cell is `y + □_n` with
`y = 3^n z'`. Off the exceptional set,
`D_y ξ = (∇w)_{y+□_n} - (Q_{y+□_{L₀}} - I)(I + T_y)ξ` (e.blk.identity) with `w = f - ψ`, and
`|(∇w)_{y+□_n}| ≤ C (χ_V + φ_V + ∑_{i=n+1}^{m-1} r_i)`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support DivergenceFormProcess.Form
open Algsuperdiff.Section4.Provider.Schauder (integral_vecDot_add_split
  integral_vecDot_const_h10_eq_zero)
open AnomalousScaling.TwoLevel (partitionForcingBand shellBand)
open scoped ENNReal

namespace AnomalousScaling.Block

variable {d : ℕ}

/-- The geometry of `10:51`: for `y ∈ 3^n ℤ^d` in the inner cube of `V = x + □_m`, the cube
`y + □_{m-1}` and the cell lie in `V`. -/
theorem blk_cell_geometry [NeZero d] {n m : ℤ} (hm : n + 3 ≤ m) {z z' : Fin d → ℤ}
    (hz : z' - z ∈ cellIndex d n (m - 2)) :
    cube (latticePt n z' : Vec d) (m - 1) ⊆ cube (latticePt n z) m ∧
      MeasurableSet (cube (latticePt n z' : Vec d) n) ∧
      cube (latticePt n z' : Vec d) n ⊆ cube (latticePt n z) m ∧
      0 < volume (cube (latticePt n z' : Vec d) n) := by
  have h0 : ((3 : ℝ) ^ n • fun i ↦ (((z' - z) i : ℤ) : ℝ)) ∈ cube (0 : Vec d) (m - 2) := by
    exact ⟨_, hz, zero_add _⟩
  have hdist : dist (latticePt n z' : Vec d) (latticePt n z) < (3 : ℝ) ^ (m - 2) / 2 := by
    have heq : ((3 : ℝ) ^ n • fun i ↦ (((z' - z) i : ℤ) : ℝ)) =
        (latticePt n z' : Vec d) - latticePt n z := by
      funext i
      simp only [latticePt, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Int.cast_sub, mul_sub]
    rw [blk_cube_eq_ball, Metric.mem_ball, dist_zero_right, heq] at h0
    rwa [dist_eq_norm]
  have h1 : (3 : ℝ) ^ (m - 1) = 3 * 3 ^ (m - 2) := by
    rw [show m - 1 = m - 2 + 1 by ring, zpow_add_one₀ (three_ne_zero' ℝ), mul_comm]
  have h2 : (3 : ℝ) ^ m = 9 * 3 ^ (m - 2) := by
    conv_lhs => rw [show m = m - 2 + 2 by ring]
    rw [zpow_add₀ (three_ne_zero' ℝ), mul_comm]
    norm_num
  have h3 : (0 : ℝ) < 3 ^ (m - 2) := zpow_pos three_pos _
  have hbig : cube (latticePt n z' : Vec d) (m - 1) ⊆ cube (latticePt n z) m := by
    rw [blk_cube_eq_ball, blk_cube_eq_ball]
    refine Metric.ball_subset_ball' ?_
    linarith only [hdist, h1, h2, h3]
  have hn : (3 : ℝ) ^ n ≤ 3 ^ (m - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  refine ⟨hbig, (AnomalousScaling.compare_cube_domain _ n).1.isOpen.measurableSet, ?_, ?_⟩
  · refine Set.Subset.trans ?_ hbig
    rw [blk_cube_eq_ball, blk_cube_eq_ball]
    exact Metric.ball_subset_ball (by linarith only [hn])
  · rw [blk_cube_eq_ball]
    exact Metric.measure_ball_pos _ _ (by positivity)

/-- `10:55`: the child `y + □_{L₀}` has one cell, `y + □_n`, and its cell matrix is its inner
matrix. -/
theorem blk_cellMatrix_child [NeZero d] {ν : ℝ} (hν : 0 < ν) (n : ℤ) (z' : Fin d → ℤ)
    (hl : n + 2 ≤ n + 2) (hz : z' - z' ∈ cellIndex d n (n + 2 - 2)) (ω : ℤ → ShellField d) :
    cellMatrix hν hl hz ω = innerMatrix hν (n + 2) (latticePt n z') ω := by
  refine (AnomalousScaling.eq_innerMatrix_iff hν _ _ ω _).2 fun ξ ↦ ?_
  rw [(AnomalousScaling.eq_cellMatrix_iff hν hl hz ω _).1 rfl ξ, add_sub_cancel_right]
  rfl

/-- Any zero-trace Sobolev solution computes the gradient of `F(U, ξ, g; a)`. -/
private theorem blk_solutionGrad_ae [NeZero d] {U : Set (Vec d)} (hU : IsOpenBoundedConvexDomain U)
    (hdom : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) {a : CoeffField d}
    (ha : IsUniformlyElliptic U a) (ξ : Vec d) (gL : VectorL2 U) {g : Vec d → Vec d}
    (hg : gL =ᵐ[volume.restrict U] g) (f : H10Function U)
    (hf : ∀ v : H10Function U,
      ∫ p in U, vecDot (matVecMul (a p) (ξ + f.toH1Function.grad p)) (v.toH1Function.grad p) =
        -∫ p in U, vecDot (g p) (v.toH1Function.grad p)) :
    solutionGrad U hdom a ha ξ gL =ᵐ[volume.restrict U] fun p ↦ ξ + f.toH1Function.grad p := by
  have hgrad : ∀ q : H10Function U, hilbertVectorL2ToVectorL2
      (ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function q))
        =ᵐ[volume.restrict U] q.toH1Function.grad := by
    intro q
    rw [ZeroTraceSobolev.gradient_ofH10Function]
    filter_upwards [q.toH1Function.coeFn_gradToHilbertVectorL2,
      coeFn_hilbertVectorL2ToVectorL2 q.toH1Function.gradToHilbertVectorL2] with p h1 h2
    rw [h2, h1]
    rfl
  have hsol : IsWeakSolution U a ξ gL (ZeroTraceSobolev.ofH10Function f) := by
    intro v
    obtain ⟨q, -, hq⟩ := ZeroTraceSobolev.exists_h10Function hU v
    have hv : hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v)
        =ᵐ[volume.restrict U] q.toH1Function.grad := by
      filter_upwards [q.toH1Function.coeFn_gradToHilbertVectorL2,
        coeFn_hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v)] with p h1 h2
      rw [h2, ← hq, h1]
      rfl
    refine (integral_congr_ae ?_).trans ((hf q).trans (congrArg Neg.neg (integral_congr_ae ?_)))
    · filter_upwards [hgrad f, hv] with p h1 h2
      rw [h1, h2]
    · filter_upwards [hg, hv] with p h1 h2
      rw [h1, h2]
  have heq := (AnomalousScaling.eq_solution_iff U hdom a ha ξ gL _).2 hsol
  filter_upwards [hgrad f] with p hp
  unfold solutionGrad
  rw [← heq]
  exact congrArg (ξ + ·) hp

/-- **Steps 1–2 of Lemma `l.blk.defect`**: off the exceptional set the solutions of the setup
exist, and for any such solutions `(Q_{V,y} - I - T_y)ξ = (∇(f - ψ))_{y+□_n}`,
(e.blk.identity), where `Q_{y+□_{L₀}}` is the inner matrix of `blk_cellMatrix_child`, and
`|(∇(f - ψ))_{y+□_n}| ≤ C (χ_V + φ_V + ∑ r_i)`. -/
theorem blk_exists_pathwise_bound (d : ℕ) [NeZero d] (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s)
    (hs8 : s ≤ 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (n : ℤ) (g : ℕ), 1 ≤ g → ∀ (z z' : Fin d → ℤ)
      (hl : n + 2 ≤ n + 2 + (g : ℤ)) (hz : z' - z ∈ cellIndex d n (n + 2 + (g : ℤ) - 2))
      (hD : MeasurableSet (cube (latticePt n z' : Vec d) n) ∧
        cube (latticePt n z' : Vec d) n ⊆ cube (latticePt n z) (n + 2 + (g : ℤ)) ∧
        0 < volume (cube (latticePt n z' : Vec d) n))
      (ω : ℤ → ShellField d), Cutoff.LowerTailGood ω → ∀ ξ : Vec d,
      let m : ℤ := n + 2 + g
      let x : Vec d := latticePt n z
      let y : Vec d := latticePt n z'
      let σ : ℝ := sigmaBar M (n + 2)
      let equations : H1Function (cube x m) → H10Function (cube x m) → H10Function (cube x m) →
          Prop := fun ℓ f ψ ↦
        (ℓ.grad =ᵐ[volume.restrict (cube x m)] fun _ ↦ ξ) ∧
          IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube x m) (ℓ + f.toH1Function) 0 ∧
          IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (cube x m) ψ.toH1Function
            fun p ↦ matVecMul (shellBand ω (n + 2) m p) ξ
      (∃ ℓ f ψ, equations ℓ f ψ) ∧ ∀ ℓ f ψ, equations ℓ f ψ →
        let w : Vec d := volumeAverageVec (cube y n)
          fun p ↦ f.toH1Function.grad p - ψ.toH1Function.grad p
        let Q : Mat d := cellMatrix M.nu_pos hl hz ω
        let T : Mat d := freshMatrix M x m g (cube y n) hD ω
        let Qc : Mat d := innerMatrix M.nu_pos (n + 2) y ω
        matVecMul (Q - 1 - T) ξ = w ∧
          matVecMul (Q - Qc * (1 + T)) ξ = w - matVecMul (Qc - 1) (matVecMul (1 + T) ξ) ∧
          vecNorm w ≤ C * ((3 : ℝ) ^ (-m) * normalizedL2On (cube x m) f.toH1Function.toFun +
            (3 : ℝ) ^ (-m) * normalizedL2On (cube x m) ψ.toH1Function.toFun +
            ∑ i ∈ Finset.Icc (n + 1) (m - 1), blkDefectR s σ M.nu y i
              (coeffField M.nu (n + 2) ω) (ℓ + f.toH1Function).grad
              (partitionForcingBand ω (n + 2) m x m (ℓ + f.toH1Function).toFun)
              (partitionForcingBand ω (n + 2) m x m f.toH1Function.toFun)) := by
  obtain ⟨C, hC, hchain⟩ := blk_exists_chain_bound d hd hs hs8
  refine ⟨C, hC, ?_⟩
  intro M n g hg z z' hl hz hD ω hω ξ m x y σ equations
  have hσ : 0 < σ := (Annealed.sigmaBar M (n + 2)).2
  have hm : n + 3 ≤ m := by omega
  have hlm : n + 2 ≤ m := by omega
  have hdomain := (AnomalousScaling.compare_cube_domain x m).1
  have hbdd := hdomain.isBoundedDomain.isBounded
  have hne := (AnomalousScaling.compare_cube_domain x m).2.1
  have hmeas := hdomain.isOpen.measurableSet
  have : IsFiniteMeasure (volumeMeasureOn (cube x m)) :=
    isFiniteMeasure_restrict.2 (AnomalousScaling.compare_cube_domain x m).2.2.1
  have haell : ∀ k : ℤ, IsUniformlyElliptic (cube x m) (coeffField M.nu k ω) := fun k ↦
    AnomalousScaling.coeffField_isUniformlyElliptic M.nu_pos k ω hbdd
  have hσell := const_isUniformlyElliptic (d := d) hσ (cube x m)
  have hflux : ∀ (k : ℤ) (F : Vec d → Vec d), MemVectorL2 (cube x m) F →
      MemVectorL2 (cube x m) fun p ↦ matVecMul (coeffField M.nu k ω p) (F p) :=
    fun k F hF ↦ AnomalousScaling.compare_memVectorL2_flux (haell k) hF
  have hξ : MemVectorL2 (cube x m) fun _ ↦ ξ := memLp_const ξ
  have hKξ : MemVectorL2 (cube x m) fun p ↦ matVecMul (shellBand ω (n + 2) m p) ξ :=
    AnomalousScaling.TwoLevel.memLp_shellBand_mulVec ω (n + 2) m hbdd hmeas hξ
  -- the two equations of `F(V, ·, ·; ·)`, in terms of `ℓ_ξ + f`
  have hueq : ∀ (ℓ : H1Function (cube x m)) (f : H10Function (cube x m)),
      (ℓ.grad =ᵐ[volume.restrict (cube x m)] fun _ ↦ ξ) → ∀ v : H10Function (cube x m),
      ∫ p in cube x m, vecDot (matVecMul (coeffField M.nu m ω p) ((ℓ + f.toH1Function).grad p))
          (v.toH1Function.grad p) =
        ∫ p in cube x m, vecDot (matVecMul (coeffField M.nu m ω p) (ξ + f.toH1Function.grad p))
          (v.toH1Function.grad p) := by
    intro ℓ f hℓ v
    refine integral_congr_ae (hℓ.mono fun p hp ↦ ?_)
    simp only [H1Function.add_grad, hp]
  refine ⟨?_, ?_⟩
  · let ℓ := H1Function.affineOnIsSobolevRegularDomain hdomain.isSobolevRegularDomain ξ
    have hℓ : ℓ.grad =ᵐ[volume.restrict (cube x m)] fun _ ↦ ξ :=
      Filter.Eventually.of_forall fun p ↦
        H1Function.affineOnIsSobolevRegularDomain_grad hdomain.isSobolevRegularDomain ξ p
    obtain ⟨f, hf⟩ := compare_exists_dirichlet hdomain hne (haell m) (hflux m _ hξ)
    obtain ⟨ψ, hψ⟩ := compare_exists_dirichlet hdomain hne hσell hKξ
    refine ⟨ℓ, f, ψ, hℓ, fun v ↦ ?_, hψ⟩
    rw [hueq ℓ f hℓ v]
    have h := hf v
    have hsplit := integral_vecDot_add_split
      (H := fun p ↦ matVecMul (coeffField M.nu m ω p) (ξ + f.toH1Function.grad p))
      (hflux m _ hξ) (hflux m _ f.toH1Function.grad_memVectorL2)
      (fun p ↦ Matrix.mulVec_add _ _ _) v
    rw [hsplit, h]
    simp only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero, add_neg_cancel]
  rintro ℓ f ψ ⟨hℓ, hu, hψ⟩ w Q T Qc
  set u := ℓ + f.toH1Function with hudef
  have hG := blk_forcing_regularity d hs (hs8.trans (by norm_num)) ω x (n + 2) m u
  have hG₂ := (blk_forcing_regularity d hs (hs8.trans (by norm_num)) ω x (n + 2) m
    f.toH1Function).1
  obtain ⟨hu', hψ'⟩ := blk_setup_equations d M.nu σ ω hω x (n + 2) m hlm ξ ℓ hℓ f ψ hu hψ
    M.nu_pos
  have hgeo := blk_cell_geometry (d := d) hm (z := z) (z' := z') hz
  have hbound : vecNorm w ≤ C * ((3 : ℝ) ^ (-m) * normalizedL2On (cube x m) f.toH1Function.toFun +
      (3 : ℝ) ^ (-m) * normalizedL2On (cube x m) ψ.toH1Function.toFun +
      ∑ i ∈ Finset.Icc (n + 1) (m - 1), blkDefectR s σ M.nu y i (coeffField M.nu (n + 2) ω) u.grad
        (partitionForcingBand ω (n + 2) m x m u.toFun)
        (partitionForcingBand ω (n + 2) m x m f.toH1Function.toFun)) := by
    have hsymm : ∀ᵐ p ∂volume.restrict (cube x m),
        symmPart (coeffField M.nu (n + 2) ω p) = M.nu • (1 : Mat d) := by
      refine Filter.Eventually.of_forall fun p ↦ ?_
      ext i j
      simp only [symmPart, coeffField_add_swap, Matrix.smul_apply, smul_eq_mul]
      ring
    exact (hchain x y n m hm hgeo.1 _ (haell (n + 2)) M.nu M.nu_pos hsymm σ hσ ℓ ⟨ξ, hℓ⟩ _ _
      hG.1 hG.2 hG₂ f ψ hu' hψ').2
  suffices key : matVecMul Q ξ - ξ - matVecMul T ξ = w by
    have h1 : matVecMul (Q - 1 - T) ξ = w := by
      change (Q - 1 - T).mulVec ξ = w
      rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
      exact key
    refine ⟨h1, ?_, hbound⟩
    rw [← h1]
    change (Q - Qc * (1 + T)).mulVec ξ =
      (Q - 1 - T).mulVec ξ - (Qc - 1).mulVec ((1 + T).mulVec ξ)
    rw [Matrix.mulVec_mulVec, ← Matrix.sub_mulVec]
    congr 1
    rw [sub_mul, one_mul, mul_add Qc, mul_one]
    abel
  -- the identity
  have hQ : matVecMul (cellMatrix M.nu_pos hl hz ω) ξ =
      volumeAverageVec (cube y n) fun p ↦ ξ + f.toH1Function.grad p := by
    rw [(AnomalousScaling.eq_cellMatrix_iff M.nu_pos hl hz ω _).1 rfl ξ]
    have h := blk_solutionGrad_ae hdomain (cube_isDomain x m) (haell m) ξ 0 (g := 0)
      (Lp.coeFn_zero _ _ _) f (fun v ↦ by
        rw [← hueq ℓ f hℓ v]
        exact hu v)
    have h' := ae_restrict_of_ae_restrict_of_subset hgeo.2.2.1 h
    funext i
    change volumeAverage (cube y n) _ = volumeAverage (cube y n) _
    unfold volumeAverage
    exact congrArg _ (integral_congr_ae (h'.mono fun p hp ↦ congrFun hp i))
  have hscale : m - (g : ℤ) = n + 2 := by omega
  have hT : matVecMul (freshMatrix M x m g (cube y n) hD ω) ξ =
      volumeAverageVec (cube y n) ψ.toH1Function.grad := by
    rw [(AnomalousScaling.eq_freshMatrix_iff M x m g (cube y n) hD ω _).1 rfl ξ]
    have hσ' : sigmaBar M (m - g) = σ := by rw [hscale]
    have hform : ∀ v : H10Function (cube x m),
        ∫ p in cube x m, vecDot (matVecMul (sigmaBar M (m - g) • (1 : Mat d))
            (ξ + ψ.toH1Function.grad p)) (v.toH1Function.grad p) =
          -∫ p in cube x m, vecDot (matVecMul (shellBand ω (n + 2) m p) ξ)
            (v.toH1Function.grad p) := by
      intro v
      rw [← hψ v, hσ']
      have hc : MemVectorL2 (cube x m) fun _ : Vec d ↦ σ • ξ := memLp_const _
      have hgψ : MemVectorL2 (cube x m) (σ • ψ.toH1Function.grad) :=
        ψ.toH1Function.grad_memVectorL2.const_smul σ
      have hsplit := integral_vecDot_add_split
        (H := fun p ↦ σ • ξ + σ • ψ.toH1Function.grad p) hc hgψ (fun _ ↦ rfl) v
      have h0 : ∫ p in cube x m, vecDot (σ • ξ) (v.toH1Function.grad p) = 0 :=
        integral_vecDot_const_h10_eq_zero (σ • ξ) v
      rw [h0, zero_add] at hsplit
      simp only [matVecMul_scalarMatrix, smul_add]
      exact hsplit
    have hforce : ((memLp_freshForcing x m g ω ξ).toLp _ : Vec d → Vec d)
        =ᵐ[volume.restrict (cube x m)] fun p ↦ matVecMul (shellBand ω (n + 2) m p) ξ := by
      refine (memLp_freshForcing x m g ω ξ).coeFn_toLp.trans
        (Filter.Eventually.of_forall fun p ↦ ?_)
      simp only [shellBand, hscale]
    have hell : IsUniformlyElliptic (cube x m) fun _ ↦ sigmaBar M (m - g) • (1 : Mat d) :=
      const_isUniformlyElliptic (Annealed.sigmaBar M (m - g)).2 _
    have h := blk_solutionGrad_ae hdomain (cube_isDomain x m) hell ξ _ hforce ψ hform
    have h' := ae_restrict_of_ae_restrict_of_subset hgeo.2.2.1 h
    funext i
    change volumeAverage (cube y n) _ = volumeAverage (cube y n) _
    unfold volumeAverage
    refine congrArg _ (integral_congr_ae (h'.mono fun p hp ↦ ?_))
    have h2 := congrFun (congrArg (fun q ↦ q - ξ) hp) i
    simpa only [add_sub_cancel_left] using h2
  have hint : ∀ (q : H1Function (cube x m)) (i : Fin d),
      IntegrableOn (fun p ↦ q.grad p i) (cube y n) := by
    intro q i
    have : IsFiniteMeasure (volume.restrict (cube y n)) :=
      isFiniteMeasure_restrict.2 (AnomalousScaling.compare_cube_domain y n).2.2.1
    exact ((q.gradMemL2 i).mono_measure (Measure.restrict_mono hgeo.2.2.1 le_rfl)).integrable
      (by norm_num)
  have hvol : (volume (cube y n)).toReal ≠ 0 := by
    rw [(AnomalousScaling.compare_cube_domain y n).2.2.2]
    positivity
  change matVecMul (cellMatrix M.nu_pos hl hz ω) ξ - ξ -
    matVecMul (freshMatrix M x m g (cube y n) hD ω) ξ = w
  rw [hQ, hT]
  funext i
  have hconst : IntegrableOn (fun _ : Vec d ↦ ξ i) (cube y n) :=
    integrableOn_const (AnomalousScaling.compare_cube_domain y n).2.2.1
  change volumeAverage (cube y n) (fun p ↦ ξ i + f.toH1Function.grad p i) - ξ i -
      volumeAverage (cube y n) (fun p ↦ ψ.toH1Function.grad p i) =
    volumeAverage (cube y n) fun p ↦ f.toH1Function.grad p i - ψ.toH1Function.grad p i
  unfold volumeAverage
  rw [integral_add hconst (hint _ i), integral_sub (hint _ i) (hint _ i), setIntegral_const,
    smul_eq_mul, measureReal_def]
  field_simp
  ring

end AnomalousScaling.Block
