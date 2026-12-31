module

public import AnomalousScaling.TwoLevel.B3.Equations
import AnomalousScaling.Prelim.Compare.FaceGeometry
public import AnomalousScaling.TwoLevel.Defs.LinearSlope
public import AnomalousScaling.TwoLevel.Defs.Solutions
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Frozen.eq_affineSlope_iff
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.Model.BlockLinear.AffineSlope
import AnomalousScaling.TwoLevel.B12.ConfigDipoles
import AnomalousScaling.TwoLevel.B4.AssemblyBasics
import AnomalousScaling.TwoLevel.ChainA.Boxes
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.TwoLevel.Dipole.Representer
import AnomalousScaling.Weighted.Basic.Homogeneity
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepBoundaryHonest
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepTriangle
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepWeylRepresentative

/-!
# The remainder of a two-level configuration

AZ proof of Theorem `t.two.level`(b), Step 3 (`sections/09-two-levels.tex:528-549`).
With `w_u = f - ψ - ζ ∈ H¹₀(□_m)` and `w_v = f_v - ζ₁ ∈ H¹₀(W_z)`, the remainder
`Σ^rem = Σ - Σ^lin` satisfies `Σ^rem ξ = ∇ℓ(w_u - w_v, W')`, and Lemma `l.two.chain`(a),(c) on the
three chains gives `(e.two.rem)`: `|Σ^rem ξ| ≤ C Σ_Q d_Q`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict
  affineExcessRaw_add_le_of_memLp affineExcessRaw_sub_affineEval)
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg)
open AnomalousScaling.Block (blkDefectR blkDefectR_nonneg)

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} {n L' L m : ℤ}

/-- An affine function is square integrable on a cube. -/
theorem twoB3_memLp_affineEval (x : Vec d) (l : ℤ) (c : ℝ) (g : Vec d) :
    MemLp (affineEval c g) 2 (volume.restrict (cube x l)) := by
  have : IsFiniteMeasure (volume.restrict (cube x l)) :=
    isFiniteMeasure_restrict.2 (compare_cube_domain x l).2.2.1
  have h : MemLp (fun p ↦ vecDot g p) 2 (volume.restrict (cube x l)) := by
    have h' := (twoRemAffine x l g).memL2
    rw [twoRemAffine_toFun] at h'
    exact h'
  exact (memLp_const c).add h

/-- `∇ℓ(ℓ_t, U) = t`. -/
private theorem twoB3_affineSlope_vecDot {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) (t : Vec d)
    (hℓ : MemLp (fun y ↦ vecDot t y) 2 (volume.restrict U)) :
    affineSlope U hU (hℓ.toLp _) = t := by
  refine ((eq_affineSlope_iff U hU _ t).2 ⟨0, ?_⟩).symm
  have h0 : affineDistOn U (hℓ.toLp _) 0 t = 0 := by
    have h : ∫ y in U, ((hℓ.toLp _ : Vec d → ℝ) y - affineEval 0 t y) ^ 2 = 0 := by
      refine integral_eq_zero_of_ae (hℓ.coeFn_toLp.mono fun y hy ↦ ?_)
      simp [hy, affineEval]
    unfold affineDistOn normalizedL2On volumeAverage
    rw [h, mul_zero, Real.sqrt_zero]
  refine le_antisymm ?_ (affineExcessRaw_le_affineDistOn U _ 0 t)
  rw [h0]
  exact le_csInf (affineDistSet_nonempty U _) (by
    rintro _ ⟨p, rfl⟩
    exact normalizedL2On_nonneg _ _)

/-- `Σ^rem ξ = ∇ℓ(w_u - w_v, W')`, where `F` is a representative of
`w_u - w_v = w + ℓ_{Tξ} - (ψ + ζ - ζ₁)` on `W'` (`09:528`). -/
theorem twoRem_matVecMul_sub (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (c : ℤ)
    (i : pairIndex d n L' L m) (ω : ℤ → ShellField d) (ξ : Vec d) {F : Vec d → ℝ}
    (hF : MemLp F 2 (volume.restrict (cube (latticePt n i.1.2) L')))
    (hae : F =ᵐ[volume.restrict (cube (latticePt n i.1.2) L')] fun x ↦
      twoW M hs i ω ξ x + vecDot (matVecMul (blockFresh M hs i ω) ξ) x -
        (ZeroTraceSobolev.toL2 (twoPsi M n L m ω ξ) x +
          ZeroTraceSobolev.toL2 (twoZeta M n c L m ω ξ) x -
          ZeroTraceSobolev.toL2 (twoZetaOne M hs c i ω ξ) x)) :
    matVecMul (coarseSlope M hs i ω - twoLinearSlope M hs c i ω) ξ =
      affineSlope (cube (latticePt n i.1.2) L') (isBox_cube _ L').affineDomain (hF.toLp F) := by
  set t := matVecMul (blockFresh M hs i ω) ξ with ht
  have hℓ : MemLp (fun y ↦ vecDot t y) 2 (volume.restrict (cube (latticePt n i.1.2) L')) := by
    have h := twoB3_memLp_affineEval (latticePt n i.1.2) L' 0 t
    exact h.ae_eq (Filter.Eventually.of_forall fun y ↦ zero_add _)
  have hsum : hF.toLp F = (-1 : ℝ) • twoLinearCorrection M hs c i ω ξ +
      ((1 : ℝ) • coarseCorrection M hs i ω ξ + hℓ.toLp _) := by
    apply Lp.ext
    filter_upwards [hF.coeFn_toLp, hae, coarseCorrection_ae_eq_twoW M hs i ω ξ,
      coeFn_twoLinearCorrection M hs c i ω ξ, hℓ.coeFn_toLp,
      Lp.coeFn_add ((-1 : ℝ) • twoLinearCorrection M hs c i ω ξ)
        ((1 : ℝ) • coarseCorrection M hs i ω ξ + hℓ.toLp _),
      Lp.coeFn_smul (-1 : ℝ) (twoLinearCorrection M hs c i ω ξ),
      Lp.coeFn_add ((1 : ℝ) • coarseCorrection M hs i ω ξ) (hℓ.toLp _),
      Lp.coeFn_smul (1 : ℝ) (coarseCorrection M hs i ω ξ)] with x h1 h2 h3 h4 h5 h6 h7 h8 h9
    rw [h1, h2, h6, Pi.add_apply, h7, h8, Pi.add_apply, h9, Pi.smul_apply, Pi.smul_apply, h3, h4,
      h5, smul_eq_mul, smul_eq_mul]
    ring
  have hsub : matVecMul (coarseSlope M hs i ω - twoLinearSlope M hs c i ω) ξ =
      matVecMul (coarseSlope M hs i ω) ξ - matVecMul (twoLinearSlope M hs c i ω) ξ :=
    Matrix.sub_mulVec _ _ _
  rw [hsub, (eq_coarseSlope_iff M hs i ω _).1 rfl ξ, matVecMul_twoLinearSlope, hsum,
    Model.affineSlope_smul_add, Model.affineSlope_smul_add, twoB3_affineSlope_vecDot, ← ht]
  module

/-- An `H¹` representative of `ℓ_ξ + w`, `w` the zero-trace solution, solves the equation. -/
private theorem twoB3_rep [NeZero d] {x : Vec d} {l : ℤ} {a : CoeffField d}
    (hU : IsOpen (cube x l) ∧ Bornology.IsBounded (cube x l) ∧ (cube x l).Nonempty)
    (ha : IsUniformlyElliptic (cube x l) a) (ξ : Vec d) (g : VectorL2 (cube x l))
    {g' : Vec d → Vec d} (hg : (g : Vec d → Vec d) =ᵐ[volume.restrict (cube x l)] g')
    {h : H1Function (cube x l)}
    (hh : h.toFun =ᵐ[volume.restrict (cube x l)] fun p ↦
      vecDot ξ p + ZeroTraceSobolev.toL2 (solutionZeroTrace (cube x l) hU a ha ξ g) p) :
    IsDivFormWeakSolutionOn a (cube x l) h g' ∧
      h.grad =ᵐ[volume.restrict (cube x l)] (fun p ↦ ξ + hilbertVectorL2ToVectorL2
        (ZeroTraceSobolev.gradient (solutionZeroTrace (cube x l) hU a ha ξ g)) p) ∧
      ∃ z : H10Function (cube x l), z.toH1Function.toFun =ᵐ[volume.restrict (cube x l)]
        fun p ↦ h.toFun p - vecDot ξ p := by
  have hdom := (compare_cube_domain x l).1
  obtain ⟨h₀, ⟨z, hz⟩, hfun, hgrad, heq⟩ := AnomalousScaling.Weighted.exists_h1_of_isWeakSolution hdom
    ((eq_solution_iff (cube x l) hU a ha ξ g _).1 rfl)
  have hae : h.toFun =ᵐ[volume.restrict (cube x l)] h₀.toFun := hh.trans hfun.symm
  have hg₀ : h.grad =ᵐ[volume.restrict (cube x l)] h₀.grad :=
    Homogenization.Book.Ch03.H1Function.grad_ae_eq_of_toFun_ae_eq hdom.isOpen hae
  refine ⟨fun φ ↦ ?_, hg₀.trans hgrad, z, ?_⟩
  · refine (integral_congr_ae (hg₀.mono fun p hp ↦ by simp only [hp])).trans
      ((heq φ).trans (congrArg Neg.neg (integral_congr_ae (hg.mono fun p hp ↦ ?_))))
    simp only [hp]
  · filter_upwards [hae] with p hp
    rw [hp, hz]
    exact (add_sub_cancel_left _ _).symm

/-- The same for the zero slope, with the `H¹₀` representative. -/
private theorem twoB3_exists_zeroSlope [NeZero d] {x : Vec d} {l : ℤ} {a : CoeffField d}
    (hU : IsOpen (cube x l) ∧ Bornology.IsBounded (cube x l) ∧ (cube x l).Nonempty)
    (ha : IsUniformlyElliptic (cube x l) a) (g : VectorL2 (cube x l)) {g' : Vec d → Vec d}
    (hg : (g : Vec d → Vec d) =ᵐ[volume.restrict (cube x l)] g') :
    ∃ z : H10Function (cube x l), IsDivFormWeakSolutionOn a (cube x l) z.toH1Function g' ∧
      z.toH1Function.toFun =ᵐ[volume.restrict (cube x l)]
        ZeroTraceSobolev.toL2 (solutionZeroTrace (cube x l) hU a ha 0 g) := by
  obtain ⟨z, hz, -⟩ := ZeroTraceSobolev.exists_h10Function (compare_cube_domain x l).1
    (solutionZeroTrace (cube x l) hU a ha 0 g)
  have hae : z.toH1Function.toFun =ᵐ[volume.restrict (cube x l)]
      ZeroTraceSobolev.toL2 (solutionZeroTrace (cube x l) hU a ha 0 g) := by
    rw [← hz]
    exact z.toH1Function.coeFn_toScalarL2.symm
  refine ⟨z, (twoB3_rep hU ha 0 g hg (hae.trans ?_)).1, hae⟩
  exact Filter.Eventually.of_forall fun p ↦ by simp only [vecDot_zero_left, zero_add]

/-- `E(F₁ - F₂) ≤ E(F₁) + E(F₂)` and `|∇ℓ(F₁ - F₂)| ≤ |∇ℓ(F₁)| + |∇ℓ(F₂)|` on a cube. -/
private theorem twoB3_fit_sub (y : Vec d) (l : ℤ) {F₁ F₂ : Vec d → ℝ}
    (h₁ : MemLp F₁ 2 (volume.restrict (cube y l))) (h₂ : MemLp F₂ 2 (volume.restrict (cube y l)))
    (h : MemLp (fun p ↦ F₁ p - F₂ p) 2 (volume.restrict (cube y l))) :
    affineExcessScaled l (cube y l) (fun p ↦ F₁ p - F₂ p) ≤
        affineExcessScaled l (cube y l) F₁ + affineExcessScaled l (cube y l) F₂ ∧
      vecNorm (affineSlope (cube y l) (isBox_cube y l).affineDomain (h.toLp _)) ≤
        vecNorm (affineSlope (cube y l) (isBox_cube y l).affineDomain (h₁.toLp F₁)) +
          vecNorm (affineSlope (cube y l) (isBox_cube y l).affineDomain (h₂.toLp F₂)) := by
  constructor
  · obtain ⟨c, hmin⟩ := affineMinimizer_toLp (isBox_cube y l).affineDomain h₂
    set g := affineSlope (cube y l) (isBox_cube y l).affineDomain (h₂.toLp F₂)
    have haff := twoB3_memLp_affineEval y l
    have key := affineExcessRaw_add_le_of_memLp (W := cube y l)
      (u := fun p ↦ F₁ p - affineEval c g p) (w := fun p ↦ affineEval c g p - F₂ p)
      (h₁.sub (haff c g)) ((haff c g).sub h₂) haff
    have hfun : (fun p ↦ (F₁ p - affineEval c g p) + (affineEval c g p - F₂ p)) =
        fun p ↦ F₁ p - F₂ p := funext fun p ↦ by ring
    have hneg : normalizedL2On (cube y l) (fun p ↦ affineEval c g p - F₂ p) =
        affineExcessRaw (cube y l) F₂ := by
      refine Eq.trans ?_ hmin
      unfold affineDistOn normalizedL2On
      exact congrArg (fun f ↦ Real.sqrt (volumeAverage (cube y l) f))
        (funext fun p ↦ by ring)
    rw [hfun, affineExcessRaw_sub_affineEval, hneg] at key
    unfold affineExcessScaled
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left key (zpow_nonneg zero_le_three _)
  · have hLp : h.toLp _ = (-1 : ℝ) • h₂.toLp F₂ + h₁.toLp F₁ := by
      apply Lp.ext
      filter_upwards [h.coeFn_toLp, h₁.coeFn_toLp, h₂.coeFn_toLp,
        Lp.coeFn_add ((-1 : ℝ) • h₂.toLp F₂) (h₁.toLp F₁),
        Lp.coeFn_smul (-1 : ℝ) (h₂.toLp F₂)] with p a b c e f
      rw [a, e, Pi.add_apply, f, Pi.smul_apply, b, c, smul_eq_mul]
      ring
    rw [hLp, Model.affineSlope_smul_add, neg_one_smul, add_comm]
    refine (chain_vecNorm_add_le _ _).trans (le_of_eq (congrArg _ ?_))
    unfold Homogenization.Book.Ch02.vecNorm
    rw [WithLp.toLp_neg, norm_neg]

/-- **`(e.two.rem)`** (`sections/09-two-levels.tex:542-547`): `|Σ^rem ξ| ≤ C Σ_Q d_Q`, the sum
over the cubes of the three chains: `□_m` and `V_j`, `L - 5 < j < m`; `W_z` and `V_j`,
`L - 5 < j < L`; and `V_j`, `L' < j ≤ L - 5`, where `V_j = z' + □_j`. Here `u`, `v`, `ψ` are any
`H¹` representatives of `u[ξ]`, `v[ξ]` and `ψ`. -/
theorem exists_twoRem_bound (d : ℕ) [NeZero d] (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s)
    (hs8 : s ≤ 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (n c L' L m : ℤ)
      (hsc : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m), c ≤ L → L' + 6 ≤ L → L < m →
      ∀ (i : pairIndex d n L' L m) (ω : ℤ → ShellField d), Cutoff.LowerTailGood ω →
      ∀ ξ : Vec d,
      let x := latticePt n (0 : Fin d → ℤ)
      let z := latticePt n i.1.1
      let z' := latticePt n i.1.2
      let t := matVecMul (blockFresh M hsc i ω) ξ
      ∀ (u : H1Function (cube x m)) (v : H1Function (cube z L)) (ψ : H1Function (cube x m)),
        u.toFun =ᵐ[volume.restrict (cube x m)] twoU M n m ω ξ →
        v.toFun =ᵐ[volume.restrict (cube z L)] twoV M hsc i ω ξ →
        ψ.toFun =ᵐ[volume.restrict (cube x m)] ZeroTraceSobolev.toL2 (twoPsi M n L m ω ξ) →
        let D₁ := twoRemDOne s M.nu (sigmaBar M c) (sigmaBar M L) ω c L m x ξ u ψ.toFun
        let D₂ := twoRemDTwo s M.nu (sigmaBar M c) ω c L z (ξ + t) v
        let D₃ := twoRemDThree s M.nu (sigmaBar M c) (sigmaBar M L) ω c L m z ξ t u v ψ.toFun z'
        vecNorm (matVecMul (coarseSlope M hsc i ω - twoLinearSlope M hsc c i ω) ξ) ≤
          C * ((D₁ x m + ∑ j ∈ Finset.Ioc (L - 5) (m - 1), D₁ z' j) +
            (D₂ z L + ∑ j ∈ Finset.Ioc (L - 5) (L - 1), D₂ z' j) +
            ∑ j ∈ Finset.Ioc L' (L - 5), D₃ j) := by
  obtain ⟨C₀, hC₀, Hzero⟩ := exists_zeroTrace_chain_bound d hd hs hs8
  obtain ⟨C₃, hC₃, Hslope⟩ := exists_slope_chain_bound d hd hs hs8
  refine ⟨(C₃ + 1) * C₀ + C₃, by positivity, fun M n c L' L m hsc hc hL hLm i ω hω ξ ↦ ?_⟩
  intro x z z' t u v ψ hu hv hψ D₁ D₂ D₃
  have hz : cube z L ⊆ cube x m :=
    (subcube_subset_cube (x := 0) le_rfl hsc.2.2 (by simpa using i.2.1)).2.1
  have hσc : 0 < sigmaBar M c := (Annealed.sigmaBar M c).2
  have hσL : 0 < sigmaBar M L := (Annealed.sigmaBar M L).2
  have hW := (compare_cube_domain z L).1
  obtain ⟨hgm, hgL⟩ := twoRem_cube_grandchild_subset hLm i
  have hz' : cube z' L' ⊆ cube z L := (chainA_cube_subset z' (by omega)).trans hgL
  -- the equations of `u`, `v`, `ψ`, `ζ`, `ζ₁`
  obtain ⟨hueq, -, zu, hzu⟩ := twoB3_rep (cube_isDomain x m)
    (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain x m).2.1) ξ 0
    (g' := 0) (Lp.coeFn_zero _ _ _) hu
  obtain ⟨hveq, -, zv, hzv⟩ := twoB3_rep (cube_isDomain z L)
    (coeffField_isUniformlyElliptic M.nu_pos L ω (cube_isDomain z L).2.1)
    (matVecMul (1 + blockFresh M hsc i ω) ξ) 0 (g' := 0) (Lp.coeFn_zero _ _ _) hv
  have hψrep := twoB3_rep (cube_isDomain x m)
    (const_isUniformlyElliptic (Annealed.sigmaBar M L).2 (cube x m)) 0
    (bandData ω L m x m (memLp_two_const_cube x m ξ))
    (g' := fun p ↦ matVecMul (shellBand ω L m p) ξ) (MemLp.coeFn_toLp _) (h := ψ)
    (hψ.trans (Filter.Eventually.of_forall fun p ↦ by
      simp only [vecDot_zero_left, zero_add]
      rfl))
  obtain ⟨hψeq, hψgrad, zψ, hzψ⟩ := hψrep
  obtain ⟨zζ, hζeq, hζae⟩ := twoB3_exists_zeroSlope (cube_isDomain x m)
    (const_isUniformlyElliptic (Annealed.sigmaBar M c).2 (cube x m))
    (bandData ω c L x m (memLp_slope_add_grad x m ξ (twoPsi M n L m ω ξ)))
    (g' := fun p ↦ matVecMul (shellBand ω c L p) (ξ + ψ.grad p)) (by
      refine (MemLp.coeFn_toLp _).trans (hψgrad.mono fun p hp ↦ ?_)
      simp only [hp, zero_add]
      rfl)
  have ht : matVecMul (1 + blockFresh M hsc i ω) ξ = ξ + t :=
    (Matrix.add_mulVec _ _ _).trans (congrArg (· + t) (Matrix.one_mulVec ξ))
  obtain ⟨zζ₁, hζ₁eq, hζ₁ae⟩ := twoB3_exists_zeroSlope (cube_isDomain z L)
    (const_isUniformlyElliptic (Annealed.sigmaBar M c).2 (cube z L))
    (bandData ω c L z L (memLp_two_const_cube z L (matVecMul (1 + blockFresh M hsc i ω) ξ)))
    (g' := fun p ↦ matVecMul (shellBand ω c L p) (ξ + t)) (by
      refine (MemLp.coeFn_toLp _).trans (Filter.Eventually.of_forall fun p ↦ ?_)
      simp only [ht])
  set ζ := zζ.toH1Function
  set ζ₁ := zζ₁.toH1Function
  rw [ht] at hzv
  -- the three functions `w_u`, `w_v`, `w_u - w_v`
  set F₁ : Vec d → ℝ := fun p ↦ u.toFun p - (twoRemAffine x m ξ).toFun p - (ψ + ζ).toFun p
    with hF₁
  set F₂ : Vec d → ℝ := fun p ↦ v.toFun p - (twoRemAffine z L (ξ + t)).toFun p - ζ₁.toFun p
    with hF₂
  have hF₁D : MemLp F₁ 2 (volume.restrict (cube x m)) :=
    (u.memL2.sub (twoRemAffine x m ξ).memL2).sub (ψ + ζ).memL2
  have hF₂W : MemLp F₂ 2 (volume.restrict (cube z L)) :=
    (v.memL2.sub (twoRemAffine z L (ξ + t)).memL2).sub ζ₁.memL2
  have hmem₁ (l : ℤ) (hl : l ≤ L - 1) : MemLp F₁ 2 (volume.restrict (cube z' l)) :=
    hF₁D.mono_measure (Measure.restrict_mono
      (((chainA_cube_subset z' hl).trans hgL).trans hz) le_rfl)
  have hmem₂ (l : ℤ) (hl : l ≤ L - 1) : MemLp F₂ 2 (volume.restrict (cube z' l)) :=
    hF₂W.mono_measure (Measure.restrict_mono ((chainA_cube_subset z' hl).trans hgL) le_rfl)
  have hmem (l : ℤ) (hl : l ≤ L - 1) :
      MemLp (fun p ↦ F₁ p - F₂ p) 2 (volume.restrict (cube z' l)) :=
    (hmem₁ l hl).sub (hmem₂ l hl)
  -- chains (1) and (2)
  have h₁ := Hzero M.nu (sigmaBar M c) M.nu_pos hσc x m _ (twoRemAffine x m ξ) u (ψ + ζ) _ _ z'
    (L - 5) (by omega) hgm
    (twoRem_isChainData_one hs hs8 M.nu_pos hσL ω hω hc hLm.le x ξ u hueq ψ ζ hψeq hζeq)
    (by
      refine ⟨zu - zψ - zζ, ?_⟩
      filter_upwards [hzu, hzψ] with p h1 h2
      change zu.toH1Function.toFun p + -1 * zψ.toH1Function.toFun p + -1 * ζ.toFun p =
        u.toFun p - (twoRemAffine x m ξ).toFun p - (ψ.toFun p + ζ.toFun p)
      rw [h1, h2, twoRemAffine_toFun, vecDot_zero_left]
      ring)
    (hmem₁ (L - 5) (by omega))
  have h₂ := Hzero M.nu (sigmaBar M c) M.nu_pos hσc z L _ (twoRemAffine z L (ξ + t)) v ζ₁ _ _ z'
    (L - 5) (by omega) hgL
    (twoRem_isChainData_two hs hs8 M.nu_pos ω hω hc z (ξ + t) v hveq ζ₁ hζ₁eq)
    (by
      refine ⟨zv - zζ₁, ?_⟩
      filter_upwards [hzv] with p h1
      change zv.toH1Function.toFun p + -1 * ζ₁.toFun p =
        v.toFun p - (twoRemAffine z L (ξ + t)).toFun p - ζ₁.toFun p
      rw [h1, twoRemAffine_toFun]
      ring)
    (hmem₂ (L - 5) (by omega))
  -- chain (3)
  set uW := u.restrict hW.isOpen hz
  set ψW := ψ.restrict hW.isOpen hz
  set ζW := ζ.restrict hW.isOpen hz
  have hF₃ : (fun p ↦ (uW - v).toFun p - (twoRemAffine z L (-t)).toFun p -
      (ψW + ζW - ζ₁).toFun p) = fun p ↦ F₁ p - F₂ p := by
    funext p
    simp only [hF₁, hF₂, twoRemAffine_toFun, H1Function.sub_toFun, H1Function.add_toFun]
    change u.toFun p - v.toFun p - vecDot (-t) p - (ψ.toFun p + ζ.toFun p - ζ₁.toFun p) =
      u.toFun p - vecDot ξ p - (ψ.toFun p + ζ.toFun p) -
        (v.toFun p - vecDot (ξ + t) p - ζ₁.toFun p)
    rw [vecDot_add_left, vecDot_neg_left]
    ring
  have h₃ := Hslope M.nu (sigmaBar M c) M.nu_pos hσc z L _ (twoRemAffine z L (-t)) (uW - v)
    (ψW + ζW - ζ₁) _ _ z' L' (L - 5) (by omega) ((chainA_cube_subset z' (by omega)).trans hgL)
    (fun j _ ↦ twoRem_isChainData_three hs hs8 M.nu_pos hσL ω hω m hc z ξ t uW v
      (isDivFormWeakSolutionOn_restrict hW.isOpen hz hueq) hveq ψW ζW ζ₁
      (isDivFormWeakSolutionOn_restrict hW.isOpen hz hψeq)
      (isDivFormWeakSolutionOn_restrict hW.isOpen hz hζeq) hζ₁eq z' j)
  simp only [hF₃, H1Function.sub_grad] at h₃
  specialize h₃ (hmem L' (by omega)) (hmem (L - 5) (by omega))
  -- the identity `Σ^rem ξ = ∇ℓ(w_u - w_v, W')`
  have hid := twoRem_matVecMul_sub M hsc c i ω ξ (hmem L' (by omega)) (by
    have hsub := hz'.trans hz
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hu,
      ae_restrict_of_ae_restrict_of_subset hz' hv,
      ae_restrict_of_ae_restrict_of_subset hsub hψ,
      ae_restrict_of_ae_restrict_of_subset hsub hζae,
      ae_restrict_of_ae_restrict_of_subset hz' hζ₁ae] with p h1 h2 h3 h4 h5
    have e3 : ψ.toFun p = ZeroTraceSobolev.toL2 (twoPsi M n L m ω ξ) p := h3
    have e4 : ζ.toFun p = ZeroTraceSobolev.toL2 (twoZeta M n c L m ω ξ) p := h4
    have e5 : ζ₁.toFun p = ZeroTraceSobolev.toL2 (twoZetaOne M hsc c i ω ξ) p := h5
    simp only [hF₁, hF₂, twoW, twoRemAffine_toFun, H1Function.add_toFun]
    rw [h1, h2, e3, e4, e5, vecDot_add_left]
    ring)
  rw [hid]
  -- assembly
  have hfit := twoB3_fit_sub z' (L - 5) (hmem₁ (L - 5) (by omega)) (hmem₂ (L - 5) (by omega))
    (hmem (L - 5) (by omega))
  have hD₁ : 0 ≤ D₁ x m + ∑ j ∈ Finset.Ioc (L - 5) (m - 1), D₁ z' j :=
    add_nonneg (blkDefectR_nonneg hs hσc.le _ _ _ _ _ _ _)
      (Finset.sum_nonneg fun _ _ ↦ blkDefectR_nonneg hs hσc.le _ _ _ _ _ _ _)
  have hD₂ : 0 ≤ D₂ z L + ∑ j ∈ Finset.Ioc (L - 5) (L - 1), D₂ z' j :=
    add_nonneg (blkDefectR_nonneg hs hσc.le _ _ _ _ _ _ _)
      (Finset.sum_nonneg fun _ _ ↦ blkDefectR_nonneg hs hσc.le _ _ _ _ _ _ _)
  have hD₃ : 0 ≤ ∑ j ∈ Finset.Ioc L' (L - 5), D₃ j :=
    Finset.sum_nonneg fun _ _ ↦ blkDefectR_nonneg hs hσc.le _ _ _ _ _ _ _
  change _ + _ ≤ C₀ * (D₁ x m + ∑ j ∈ Finset.Ioc (L - 5) (m - 1), D₁ z' j) at h₁
  change _ + _ ≤ C₀ * (D₂ z L + ∑ j ∈ Finset.Ioc (L - 5) (L - 1), D₂ z' j) at h₂
  change _ + _ ≤ C₃ * (_ + ∑ j ∈ Finset.Ioc L' (L - 5), D₃ j) at h₃
  set S : (l : ℤ) → l ≤ L - 1 → Vec d := fun l hl ↦
    affineSlope (cube z' l) (isBox_cube z' l).affineDomain ((hmem l hl).toLp _)
  change vecNorm (S L' (by omega)) ≤ _
  have htri : vecNorm (S L' (by omega)) ≤
      vecNorm (S L' (by omega) - S (L - 5) (by omega)) + vecNorm (S (L - 5) (by omega)) := by
    have h := chain_vecNorm_add_le (S L' (by omega) - S (L - 5) (by omega))
      (S (L - 5) (by omega))
    rwa [sub_add_cancel] at h
  have hnn : 0 ≤ affineExcessScaled L' (cube z' L') (fun p ↦ F₁ p - F₂ p) :=
    mul_nonneg (zpow_nonneg zero_le_three _) (affineExcessRaw_nonneg _ _)
  have hnn₁ : 0 ≤ affineExcessScaled (L - 5) (cube z' (L - 5)) F₁ :=
    mul_nonneg (zpow_nonneg zero_le_three _) (affineExcessRaw_nonneg _ _)
  have hnn₂ : 0 ≤ affineExcessScaled (L - 5) (cube z' (L - 5)) F₂ :=
    mul_nonneg (zpow_nonneg zero_le_three _) (affineExcessRaw_nonneg _ _)
  have hE : affineExcessScaled (L - 5) (cube z' (L - 5)) (fun p ↦ F₁ p - F₂ p) ≤
      C₀ * (D₁ x m + ∑ j ∈ Finset.Ioc (L - 5) (m - 1), D₁ z' j) +
        C₀ * (D₂ z L + ∑ j ∈ Finset.Ioc (L - 5) (L - 1), D₂ z' j) -
        (vecNorm (affineSlope (cube z' (L - 5)) (isBox_cube z' (L - 5)).affineDomain
            ((hmem₁ (L - 5) (by omega)).toLp F₁)) +
          vecNorm (affineSlope (cube z' (L - 5)) (isBox_cube z' (L - 5)).affineDomain
            ((hmem₂ (L - 5) (by omega)).toLp F₂))) := by
    linarith only [hfit.1, h₁, h₂]
  have hSle : vecNorm (S (L - 5) (by omega)) ≤ _ := hfit.2
  have h4 : vecNorm (S L' (by omega) - S (L - 5) (by omega)) ≤
      C₃ * (C₀ * (D₁ x m + ∑ j ∈ Finset.Ioc (L - 5) (m - 1), D₁ z' j) +
        C₀ * (D₂ z L + ∑ j ∈ Finset.Ioc (L - 5) (L - 1), D₂ z' j) +
        ∑ j ∈ Finset.Ioc L' (L - 5), D₃ j) := by
    refine (le_add_of_nonneg_left hnn).trans (h₃.trans (mul_le_mul_of_nonneg_left ?_ hC₃.le))
    refine add_le_add (hE.trans (sub_le_self _ ?_)) le_rfl
    exact add_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _)
  have h5 : vecNorm (S (L - 5) (by omega)) ≤
      C₀ * (D₁ x m + ∑ j ∈ Finset.Ioc (L - 5) (m - 1), D₁ z' j) +
        C₀ * (D₂ z L + ∑ j ∈ Finset.Ioc (L - 5) (L - 1), D₂ z' j) := by
    refine hSle.trans (add_le_add ?_ ?_)
    · exact (le_add_of_nonneg_left hnn₁).trans h₁
    · exact (le_add_of_nonneg_left hnn₂).trans h₂
  refine htri.trans ((add_le_add h4 h5).trans ?_)
  linarith only [mul_nonneg hC₃.le hD₁, mul_nonneg hC₃.le hD₂,
    mul_nonneg (mul_nonneg (add_nonneg hC₃.le zero_le_one) hC₀.le) hD₃]

end AnomalousScaling.TwoLevel
