module

public import AZCondensed.Frozen.Defs.homogenizationAtom
public import AZCondensed.Frozen.Defs.solutionGrad
public import AZCondensed.Frozen.Defs.cube
public import Homogenization.PDE.Harmonic
public import AZCondensed.Model.Basic.Domains
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.Carrier
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import AZCondensed.Local.OneCube.Adjoint
import AZCondensed.Prelim.DirichletMap.Boundary
import AZCondensed.Prelim.Cubes.Geometry
import Homogenization.CoarseGraining.ResponseIdentities.Foundations.Ellipticity
import Homogenization.PDE.DirichletRHS

/-! # Energy of an affine Dirichlet cell

The scalar calculation uses the variational flux inequality at the original
comparator, so no change of the coefficient's domain is needed. -/

public section

open MeasureTheory Homogenization AZCondensed.Prelim AZCondensed.DirichletMap
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported Algsuperdiff.Section4.Support
open scoped ENNReal

namespace AZCondensed.Local.OneCube

variable {d : ℕ}

private theorem cell_atom_nonneg (U : Set (Vec d)) (a : CoeffField d) (σ : ℝ) :
    0 ≤ homogenizationAtom U a σ := by
  apply Real.sSup_nonneg
  rintro r ⟨b, _, e, _, rfl⟩
  exact responseJ_nonneg U _ _ b

private theorem affine_cell_energy [NeZero d]
    (var : ∀ (z : Vec d) (n : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (cube z n) a →
      ∀ ν σ : ℝ, 0 < ν → 0 < σ →
      (∀ᵐ x ∂volume.restrict (cube z n), symmPart (a x) = ν • (1 : Mat d)) →
      ∀ (b : CoeffField d), (b = a ∨ b = fun x ↦ matTranspose (a x)) →
      ∀ f : AHarmonicFunction b (cube z n),
      vecNormSq (volumeAverageVec (cube z n) (fun x ↦
        matVecMul (b x - σ • (1 : Mat d)) (f.toH1.grad x))) ≤
        2 * σ * ν * homogenizationAtom (cube z n) a σ *
          volumeAverage (cube z n) (fun x ↦ vecNormSq (f.toH1.grad x)))
    (z : Vec d) (n : ℤ) (a : CoeffField d) (ha : IsUniformlyElliptic (cube z n) a)
    (ν σ : ℝ) (hν : 0 < ν) (hσ : 0 < σ)
    (hs : ∀ᵐ x ∂volume.restrict (cube z n), symmPart (a x) = ν • (1 : Mat d))
    (e : Vec d) (hD : IsOpen (cube z n) ∧ Bornology.IsBounded (cube z n)) :
    let Q := cube z n
    Real.sqrt (ν / σ) * Real.sqrt (volumeAverage Q
      (fun x ↦ vecNormSq (solutionGrad Q hD a ha e 0 x))) ≤
        (1 + Real.sqrt (2 * homogenizationAtom Q a σ)) * Real.sqrt (vecNormSq e) := by
  intro Q
  have hQ : IsOpenBoundedConvexDomain Q := by
    change IsOpenBoundedConvexDomain (cube z n)
    rw [cube_eq_axisCube]
    exact isOpenBoundedConvexDomain_axisCube _ _
  let : IsFiniteMeasure (volumeMeasureOn Q) := hQ.isFiniteMeasure_restrict_volume
  obtain ⟨f, p, hp, hf⟩ := affine_solution_harmonic hQ a ha e
  have hgrad (x : Vec d) : f.toH1.grad x = e + p.toH1Function.grad x := by
    simp only [hp, H1Function.add_grad, H1Function.affineOnIsSobolevRegularDomain_grad]
  let A := volumeAverage Q (fun x ↦ vecNormSq (f.toH1.grad x))
  let J := homogenizationAtom Q a σ
  let F := fun x ↦ matVecMul (a x - σ • (1 : Mat d)) (f.toH1.grad x)
  let Y := volumeAverageVec Q F
  have hA : 0 ≤ A := mul_nonneg (by positivity) (integral_nonneg fun x ↦ vecNormSq_nonneg _)
  have hJ : 0 ≤ J := cell_atom_nonneg Q a σ
  have hL := f.toH1.grad_memVectorL2
  have haL := memVectorL2_coeff_mul ha hL
  have hF (x : Vec d) : F x = matVecMul (a x) (f.toH1.grad x) - σ • f.toH1.grad x := by
    rw [show F x = matVecMul (a x - σ • (1 : Mat d)) (f.toH1.grad x) from rfl,
      sub_matVecMul, smul_matVecMul, show matVecMul (1 : Mat d) (f.toH1.grad x) =
        f.toH1.grad x from Matrix.one_mulVec _]
  have hFL : MemVectorL2 Q F := by
    rw [show F = (fun x ↦ matVecMul (a x) (f.toH1.grad x) - σ • f.toH1.grad x) from funext hF]
    exact haL.sub (hL.const_smul σ)
  have hE : (∫ x in Q, vecDot (matVecMul (a x) (f.toH1.grad x)) (f.toH1.grad x)) =
      ν * ∫ x in Q, vecNormSq (f.toH1.grad x) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hs] with x hx
    rw [vecDot_comm, ← vecDot_matVecMul_symmPart, hx, smul_matVecMul,
      show matVecMul (1 : Mat d) (f.toH1.grad x) = f.toH1.grad x from Matrix.one_mulVec _,
      vecDot_smul_right, vecNormSq]
  have htest := f.isHarmonic.2 p
  change (∫ x in Q, vecDot (matVecMul (a x) (f.toH1.grad x)) (p.toH1Function.grad x)) = 0 at htest
  have hmain : (∫ x in Q, vecDot (matVecMul (a x) (f.toH1.grad x)) (f.toH1.grad x)) =
      ∫ x in Q, vecDot (matVecMul (a x) (f.toH1.grad x)) e := by
    have hsplit (x : Vec d) : vecDot (matVecMul (a x) (f.toH1.grad x)) (f.toH1.grad x) =
        vecDot (matVecMul (a x) (f.toH1.grad x)) e +
        vecDot (matVecMul (a x) (f.toH1.grad x)) (p.toH1Function.grad x) := by
      calc
        _ = vecDot (matVecMul (a x) (f.toH1.grad x)) (e + p.toH1Function.grad x) :=
          congrArg (vecDot (matVecMul (a x) (f.toH1.grad x))) (hgrad x)
        _ = _ := vecDot_add_right _ _ _
    simp_rw [hsplit]
    rw [integral_add (integrableOn_vecDot_of_memVectorL2 haL (memLp_const e))
      (integrableOn_vecDot_of_memVectorL2 haL p.toH1Function.grad_memVectorL2), htest, add_zero]
  have hsplit (x : Vec d) : vecDot (matVecMul (a x) (f.toH1.grad x)) e =
      vecDot (F x) e + σ * vecDot (f.toH1.grad x) e := by
    rw [hF, sub_eq_add_neg, vecDot_add_left, vecDot_neg_left, vecDot_smul_left]
    ring
  have hmean : (∫ x in Q, vecDot (f.toH1.grad x) e) = (volume Q).toReal * vecNormSq e := by
    simp_rw [hgrad, vecDot_add_left]
    rw [integral_add (integrable_const _) (integrableOn_vecDot_of_memVectorL2
      p.toH1Function.grad_memVectorL2 (memLp_const e)), setIntegral_const, smul_eq_mul]
    have hz : (∫ x in Q, vecDot (p.toH1Function.grad x) e) = 0 := by
      simp_rw [vecDot_comm _ e]
      exact integral_vecDot_const_zeroTraceGrad_eq_zero p e
    rw [hz, add_zero]
    rfl
  rw [hE] at hmain
  simp_rw [hsplit] at hmain
  rw [integral_add (integrableOn_vecDot_of_memVectorL2 hFL (memLp_const e))
    ((integrableOn_vecDot_of_memVectorL2 hL (memLp_const e)).const_mul σ),
    integral_const_mul, hmean] at hmain
  have hvol : 0 < (volume Q).toReal := by
    rw [volume_cube_toReal z n]
    positivity
  have havg : ν * A = σ * vecNormSq e + vecDot e Y := by
    rw [vecDot_comm e Y]
    change ν * A = σ * vecNormSq e + vecDot (fun i ↦ volumeAverage Q (fun x ↦ F x i)) e
    rw [← volumeAverage_vecDot_right F e (fun i ↦ (hFL.eval i).integrable one_le_two)]
    unfold A volumeAverage
    calc
      _ = (volume Q).toReal⁻¹ * (ν * ∫ x in Q, vecNormSq (f.toH1.grad x)) := by ring
      _ = _ := by rw [hmain]; field_simp; ring
  have hY : vecNormSq Y ≤ 2 * σ * ν * J * A := var z n a ha ν σ hν hσ hs a (Or.inl rfl) f
  let S := Real.sqrt (ν / σ) * Real.sqrt A
  let E := Real.sqrt (vecNormSq e)
  let T := Real.sqrt (2 * J) * E
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hE₀ : 0 ≤ E := Real.sqrt_nonneg _
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hS2 : S ^ 2 = ν / σ * A := by
    simp only [S, mul_pow, Real.sq_sqrt (div_nonneg hν.le hσ.le), Real.sq_sqrt hA]
  have hE2 : E ^ 2 = vecNormSq e := Real.sq_sqrt (vecNormSq_nonneg _)
  have hT2 : T ^ 2 = 2 * J * vecNormSq e := by
    rw [show T = Real.sqrt (2 * J) * E from rfl, mul_pow, Real.sq_sqrt (by positivity), hE2]
  have hdot : vecDot e Y ≤ σ * S * T := by
    refine (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (by positivity)).1 ?_)
    rw [sq_abs]
    calc
      _ ≤ vecNormSq e * vecNormSq Y := sq_vecDot_le_vecNormSq_mul_vecNormSq _ _
      _ ≤ vecNormSq e * (2 * σ * ν * J * A) := mul_le_mul_of_nonneg_left hY (vecNormSq_nonneg _)
      _ = _ := by rw [mul_pow, mul_pow, hS2, hT2]; field_simp
  have hla : S ^ 2 ≤ E ^ 2 + S * T := by
    apply le_of_mul_le_mul_left _ hσ
    rw [hS2, hE2, mul_add, show σ * (ν / σ * A) = ν * A by field_simp,
      ← mul_assoc, havg]
    exact add_le_add_right hdot _
  have hfinal : S ≤ E + T := by
    by_contra! h
    have hh := mul_pos (sub_pos.mpr h) (show 0 < S + E by linarith only [h, hE₀, hT])
    nlinarith only [hh, hla, mul_nonneg hE₀ hT]
  have hnorm : volumeAverage Q (fun x ↦ vecNormSq (solutionGrad Q hD a ha e 0 x)) = A := by
    unfold A volumeAverage
    rw [integral_congr_ae (hf.mono fun x hx ↦ congrArg vecNormSq hx.symm)]
  rw [hnorm]
  change S ≤ (1 + Real.sqrt (2 * J)) * E
  rw [add_mul, one_mul]
  exact hfinal

/-- Equation (3.36). The energy of the affine Dirichlet cell is bounded by the comparator and the
flux-response atom. -/
theorem _root_.AZCondensed.affine_dirichlet_cell_energy_of_inputs {d : ℕ} [NeZero d]
    (e_J_var : ∀ (z : Vec d) (n : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (cube z n) a →
      ∀ ν σ : ℝ, 0 < ν → 0 < σ →
      (∀ᵐ x ∂volume.restrict (cube z n), symmPart (a x) = ν • (1 : Mat d)) →
      ∀ (b : CoeffField d), (b = a ∨ b = fun x ↦ matTranspose (a x)) →
      ∀ f : AHarmonicFunction b (cube z n),
      vecNormSq (volumeAverageVec (cube z n) (fun x ↦
        matVecMul (b x - σ • (1 : Mat d)) (f.toH1.grad x))) ≤
        2 * σ * ν * homogenizationAtom (cube z n) a σ *
          volumeAverage (cube z n) (fun x ↦ vecNormSq (f.toH1.grad x))) :
    ∀ (y : Vec d) (n : ℤ) (ν σ : ℝ), 0 < ν → 0 < σ →
    ∀ a : CoeffField d,
    (∀ i j : Fin d, MemLp (fun x ↦ a x i j) ⊤ (volume.restrict (cube y n))) →
    (∀ᵐ x ∂volume.restrict (cube y n), a x + matTranspose (a x) = (2 * ν) • (1 : Mat d)) →
    ∀ ξ : Vec d,
      ∃ ha : IsUniformlyElliptic (cube y n) a,
      Real.sqrt (ν / σ) * vectorNormalizedL2On (cube y n)
        (solutionGrad (cube y n) ⟨(Model.cube_isDomain y n).1, (Model.cube_isDomain y n).2.1⟩ a ha ξ 0) ≤
        (1 + Real.sqrt (2 * homogenizationAtom (cube y n) a σ)) * Book.Ch02.vecNorm ξ := by
  intro y n ν σ hν hσ a hb hs ξ
  have haSym : ∀ᵐ x ∂volume.restrict (cube y n), symmPart (a x) = ν • (1 : Mat d) := by
    filter_upwards [hs] with x hx
    rw [symmPart_eq_smul_add_transpose, hx, smul_smul]
    congr 1
    ring
  have ha : IsUniformlyElliptic (cube y n) a := by
    refine ⟨hb, ν, hν, ?_⟩
    filter_upwards [haSym] with x hx e
    rw [← vecDot_matVecMul_symmPart, hx, smul_matVecMul,
      show matVecMul (1 : Mat d) e = e from Matrix.one_mulVec e, vecDot_smul_right]
    rfl
  refine ⟨ha, ?_⟩
  have h := affine_cell_energy e_J_var y n a ha ν σ hν hσ haSym ξ
    ⟨(Model.cube_isDomain y n).1, (Model.cube_isDomain y n).2.1⟩
  simpa only [vectorNormalizedL2On, normalizedL2On, euclideanNorm,
    Real.sq_sqrt (vecNormSq_nonneg _), ← Book.Ch02.vecNorm_sq_eq_vecNormSq ξ,
    Real.sqrt_sq (Book.Ch02.vecNorm_nonneg ξ)] using h

end AZCondensed.Local.OneCube
