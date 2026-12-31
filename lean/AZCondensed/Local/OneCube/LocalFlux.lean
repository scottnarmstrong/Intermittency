module

public import AZCondensed.Local.OneCube.Partition
public import AZCondensed.Prelim.Fractional.Besov
public import AZCondensed.Prelim.Fractional.Norms
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.Carrier
public import Homogenization.PDE.Harmonic
public import Homogenization.Sobolev.Fractional.EuclideanWspLocalization
import AZCondensed.Local.OneCube.ForcedEnergy
import AZCondensed.Local.OneCube.ForcingPairing
import AZCondensed.Local.OneCube.CellEnergy
import AZCondensed.Local.OneCube.Adjoint
import AZCondensed.Model.Basic.Domains
import AZCondensed.Prelim.Cubes.Geometry
import AZCondensed.Prelim.DirichletMap.Boundary
import Homogenization.Ambient.BlockMatrix
import Homogenization.PDE.DirichletRHS
import Homogenization.CoarseGraining.ResponseIdentities.Foundations.Algebra

/-! # The mean flux of a forced solution on one cube -/

public section

open MeasureTheory Homogenization AZCondensed.Prelim AZCondensed.DirichletMap
open Algsuperdiff.Section4.Support Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

namespace AZCondensed.Local.OneCube

variable {d : ℕ}

private theorem transpose_atom (Q : Set (Vec d)) (a : CoeffField d) (σ : ℝ) :
    homogenizationAtom Q (fun x ↦ matTranspose (a x)) σ = homogenizationAtom Q a σ := by
  have ht : (fun x ↦ matTranspose (matTranspose (a x))) = a :=
    funext fun _ ↦ Matrix.transpose_transpose _
  simp only [homogenizationAtom, ht, or_comm]

variable [NeZero d]
    (e_J_var : ∀ (z : Vec d) (n : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (cube z n) a →
      ∀ ν σ : ℝ, 0 < ν → 0 < σ →
      (∀ᵐ x ∂volume.restrict (cube z n), symmPart (a x) = ν • (1 : Mat d)) →
      ∀ (b : CoeffField d), (b = a ∨ b = fun x ↦ matTranspose (a x)) →
      ∀ f : AHarmonicFunction b (cube z n),
      vecNormSq (volumeAverageVec (cube z n) (fun x ↦
        matVecMul (b x - σ • (1 : Mat d)) (f.toH1.grad x))) ≤
        2 * σ * ν * homogenizationAtom (cube z n) a σ *
          volumeAverage (cube z n) (fun x ↦ vecNormSq (f.toH1.grad x)))
    (e_app_error : ∀ (y : Vec d) (n : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (cube y n) a →
      ∀ ν σ t : ℝ, 0 < ν → 0 < σ → 0 < t →
      (∀ᵐ x ∂volume.restrict (cube y n), symmPart (a x) = ν • (1 : Mat d)) →
      HasSum (fun j : ℕ ↦ (1 - (3 : ℝ) ^ (-2 * t)) *
        (3 : ℝ) ^ (-2 * t * (j : ℝ)) *
          ⨆ i : {i // i ∈ cellIndex d (n - (j : ℤ)) n},
            homogenizationAtom
              (cube (y + (3 : ℝ) ^ (n - (j : ℤ)) • fun k ↦ (i.1 k : ℝ))
                (n - (j : ℤ))) a σ)
        (homogenizationError y n t a σ ^ 2))
    (e_full_pair : ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (k L : ℤ), L ≤ k →
      ∀ (F φ : Vec d → Vec d) (v : H10Function (cube z k)),
        MemVectorL2 (cube z k) F → MemVectorL2 (cube z k) φ →
        fracSeminorm (1 / 4) (cube z k) φ ≠ ∞ →
        (∀ w : H10Function (cube z k),
          (∫ x in cube z k, vecDot (v.grad x) (w.grad x)) =
            ∫ x in cube z k, vecDot (F x) (w.grad x)) →
        ENNReal.ofReal |volumeAverage (cube z k) (fun x ↦ vecDot (v.grad x) (φ x))| ≤
          ENNReal.ofReal C * fracFullNorm L (cube z k) (fun x ↦ φ x - volumeAverageVec (cube z k) φ) *
            (descendantsENNAverage (originCube d k) (k - L).toNat (fun R ↦
              (ENNReal.ofReal ((3 : ℝ) ^ (-(L : ℝ) / 4)) *
                besovNegNorm (1 / 4) (triadicCubeShift R + z) L F) ^ 2)) ^ (1 / 2 : ℝ))
    (e_atom_partition : ∀ (z : Vec d) (n : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (cube z n) a → ∀ ν σ : ℝ, 0 < ν → 0 < σ →
      (∀ᵐ x ∂volume.restrict (cube z n), symmPart (a x) = ν • (1 : Mat d)) →
      ∀ (I : Type) [Countable I] (P : I → Set (Vec d)),
        (∀ i, ∃ (R : Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d) (r : ℝ),
          0 < r ∧ P i = matVecMul R.1 '' axisCube x r) →
        Pairwise (fun i j ↦ Disjoint (P i) (P j)) →
        (⋃ i, P i) =ᵐ[volume] cube z n →
        homogenizationAtom (cube z n) a σ ≤ ∑' i,
          (volume (P i)).toReal / (volume (cube z n)).toReal * homogenizationAtom (P i) a σ)
    (e_local_inherit : ∀ (z : Vec d) (m l : ℤ) (_hlm : l ≤ m)
      (i : Fin d → ℤ) (_hi : i ∈ cellIndex d l m)
      (a : CoeffField d) (_ha : IsUniformlyElliptic (cube z m) a)
      (ν σ s t : ℝ) (_hν : 0 < ν) (_hσ : 0 < σ)
      (_hs : 0 < s) (_hst : s ≤ t)
      (_haSym : ∀ᵐ x ∂volume.restrict (cube z m), symmPart (a x) = ν • (1 : Mat d)),
      let y := z + (3 : ℝ) ^ l • fun j ↦ (i j : ℝ)
      Real.sqrt (homogenizationAtom (cube y l) a σ) ≤ homogenizationError y l t a σ ∧
        homogenizationError y l t a σ ≤ homogenizationError y l s a σ ∧
        homogenizationError y l s a σ ≤
          (3 : ℝ) ^ (s * ((m - l : ℤ) : ℝ)) * homogenizationError z m s a σ)

include e_J_var e_app_error e_full_pair e_atom_partition e_local_inherit in
/-- Equation (3.45). The mean flux defect in a unit direction is bounded by the atom times the
gradient energy and by the partition-weighted forcing norm. -/
theorem exists_mean_forced_flux_le_of_inputs :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (n c : ℤ) (hc : c ≤ n)
      (a : CoeffField d) (ν : ℝ), 0 < ν →
      IsUniformlyElliptic (cube z n) a →
      (∀ᵐ x ∂volume.restrict (cube z n), a x + matTranspose (a x) = (2 * ν) • (1 : Mat d)) →
      ∀ (u : H1Function (cube z n)) (g : Vec d → Vec d),
        MemVectorL2 (cube z n) g → fracSeminorm (1 / 4) (cube z n) g ≠ ∞ →
        volumeAverageVec (cube z n) g = 0 →
        IsDivFormWeakSolutionOn a (cube z n) u g →
        ∀ e : Vec d, vecNormSq e = 1 →
          vecDot e (volumeAverageVec (cube z n) (fun x ↦ matVecMul (a x - 1) (u.grad x))) ≤
            Real.sqrt (2 * ν * homogenizationAtom (cube z n) a 1) *
              vectorNormalizedL2On (cube z n) u.grad +
            C * partitionErrorMax z n c hc a 1 * (1 + partitionErrorMax z n c hc a 1) *
              (fracFullNorm c (cube z n) g).toReal := by
  obtain ⟨C, hC, hpair⟩ := exists_harmonic_defect_forcing_pair_le_of_inputs d
    e_J_var e_app_error e_full_pair
  obtain ⟨D, hD, henergy⟩ := exists_harmonic_replacement_energy_le_of_inputs (d := d)
    e_J_var e_app_error e_full_pair
  refine ⟨(C + D) * (1 + Real.sqrt 2), by positivity, ?_⟩
  intro z n c hc a ν hν ha hs u g hg hgf hmean hu e he
  let Q := cube z n
  let B := partitionErrorMax z n c hc a 1
  let N := (fracFullNorm c Q g).toReal
  let J := homogenizationAtom Q a 1
  let a' : CoeffField d := fun x ↦ matTranspose (a x)
  let F (v : H1Function Q) := fun x ↦ matVecMul (a x - 1) (v.grad x)
  have hQ : IsOpenBoundedConvexDomain Q := by
    change IsOpenBoundedConvexDomain (cube z n)
    rw [cube_eq_axisCube]
    exact isOpenBoundedConvexDomain_axisCube _ _
  let : IsFiniteMeasure (volumeMeasureOn Q) := hQ.isFiniteMeasure_restrict_volume
  let hDom : IsOpen Q ∧ Bornology.IsBounded Q := ⟨hQ.1, hQ.isBoundedDomain.isBounded⟩
  have has : ∀ᵐ x ∂volume.restrict Q, symmPart (a x) = ν • (1 : Mat d) := by
    filter_upwards [hs] with x hx
    rw [symmPart_eq_smul_add_transpose, hx, smul_smul]
    congr 1
    ring
  have hs' : ∀ᵐ x ∂volume.restrict Q, a' x + matTranspose (a' x) = (2 * ν) • (1 : Mat d) := by
    filter_upwards [hs] with x hx
    change matTranspose (a x) + a x = _
    rwa [add_comm]
  have hB : 0 ≤ B := by
    have hcard : (cellIndex d c n).ncard ≠ 0 := by rw [ncard_cellIndex hc]; positivity
    obtain ⟨i, hi⟩ := Set.nonempty_of_ncard_ne_zero hcard
    exact (Real.sqrt_nonneg _).trans (partitionError_ge hc z a 1 i hi)
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hJ : 0 ≤ J := by
    apply Real.sSup_nonneg
    rintro r ⟨b, _, v, _, rfl⟩
    exact responseJ_nonneg _ _ _ _
  have hJB : J ≤ B ^ 2 := by
    have h := atom_le_partition_average_le_partitionErrorMax_sq_of_inputs
      e_atom_partition e_local_inherit z n c hc a ha ν hν has
    exact h.1.trans h.2
  have hroot : Real.sqrt (2 * J) ≤ Real.sqrt 2 * B := by
    rw [← Real.sqrt_sq hB, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hJB (by norm_num))
  obtain ⟨w, ⟨p, hp⟩, _⟩ := exists_harmonic_boundary_correction hQ ha u
  obtain ⟨f, q, hq, hf⟩ := affine_solution_harmonic hQ a' (isUniformlyElliptic_transpose ha) e
  let ell := H1Function.affineOnIsSobolevRegularDomain hQ.isSobolevRegularDomain e
  have hell : IsWeaklyHarmonicOn Q ell := by
    intro φ
    simp_rw [ell, H1Function.affineOnIsSobolevRegularDomain_grad]
    exact integral_vecDot_const_zeroTraceGrad_eq_zero φ e
  have htr : HasZeroTraceDifferenceOn Q f.toH1 ell := by
    refine ⟨q, ?_, ?_⟩ <;> intro x
    · rw [hq, H1Function.add_toFun]
    · rw [hq, H1Function.add_grad]
  have hfs : IsDivFormWeakSolutionOn a' Q f.toH1 0 := by
    intro φ
    simpa only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] using f.isHarmonic.2 φ
  have hfE := hpair z n c hc a a' ν hν ha hs (Or.inr rfl) f.toH1 ell g hfs hell htr hg hgf hmean
  have hegrad : ell.grad = fun _ ↦ e := funext (H1Function.affineOnIsSobolevRegularDomain_grad _ _)
  rw [hegrad] at hfE
  have hp' : u = w.toH1 + (-p).toH1Function := by
    rw [hp]
    change u = u + p.toH1Function + (-1 : ℝ) • p.toH1Function
    rw [neg_one_smul, add_neg_cancel_right]
  have hid := adjoint_cell_flux_identity z n a ha u w (-p) hp' g hg hu e he hDom
  have hval : volumeAverage Q (fun x ↦ vecDot (g x)
      (solutionGrad Q hDom a' (isUniformlyElliptic_transpose ha) e 0 x - e)) =
      volumeAverage Q (fun x ↦ vecDot (g x) (f.toH1.grad x - e)) := by
    unfold volumeAverage
    congr 1
    apply integral_congr_ae
    filter_upwards [hf] with x hx
    rw [← hx]
  rw [hval] at hid
  have hcell := affine_dirichlet_cell_energy_of_inputs (d := d) e_J_var z n ν 1
    hν one_pos a' (isUniformlyElliptic_transpose ha).1 hs' e
  obtain ⟨ha', hcell⟩ := hcell
  have hfn : vectorNormalizedL2On Q f.toH1.grad =
      vectorNormalizedL2On Q (solutionGrad Q hDom a' ha' e 0) := by
    unfold vectorNormalizedL2On normalizedL2On volumeAverage
    congr 2
    exact integral_congr_ae (hf.mono fun _ hx ↦ congrArg (fun v ↦ euclideanNorm v ^ 2) hx)
  have he' : Book.Ch02.vecNorm e = 1 :=
    (pow_eq_one_iff_of_nonneg (Book.Ch02.vecNorm_nonneg _) two_ne_zero).1
      ((Book.Ch02.vecNorm_sq_eq_vecNormSq _).trans he)
  rw [← hfn, transpose_atom, he', mul_one, div_one] at hcell
  have hwE := henergy z n c hc a ν hν ha hs u w p hp g hg hgf hmean hu
  have hnorm (v : H1Function Q) :
      vectorNormalizedL2On Q v.grad ^ 2 = volumeAverage Q (fun x ↦ vecNormSq (v.grad x)) := by
    unfold vectorNormalizedL2On normalizedL2On
    simp only [euclideanNorm_sq]
    exact Real.sq_sqrt (mul_nonneg (by positivity) (integral_nonneg fun x ↦ vecNormSq_nonneg _))
  have hvar := e_J_var z n a ha ν 1 hν one_pos has a (Or.inl rfl) w
  simp only [one_smul, mul_one] at hvar
  have hwflux : vecDot e (volumeAverageVec Q (F w.toH1)) ≤
      Real.sqrt (2 * J) * (Real.sqrt ν * vectorNormalizedL2On Q w.toH1.grad) := by
    have hgrad : 0 ≤ vectorNormalizedL2On Q w.toH1.grad := normalizedL2On_nonneg _ _
    refine (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (by positivity)).1 ?_)
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) hJ), Real.sq_sqrt hν.le]
    refine (sq_vecDot_le_vecNormSq_mul_vecNormSq _ _).trans ?_
    rw [he, one_mul]
    exact hvar.trans_eq (by rw [hnorm]; dsimp [J]; ring)
  have hF (v : H1Function Q) : MemVectorL2 Q (F v) := by
    have h : F v = fun x ↦ matVecMul (a x) (v.grad x) - v.grad x := by
      funext x
      simp only [F, sub_matVecMul, show matVecMul 1 (v.grad x) = v.grad x from Matrix.one_mulVec _]
    rw [h]
    exact (memVectorL2_coeff_mul ha v.grad_memVectorL2).sub v.grad_memVectorL2
  have hsplit : vecDot e (volumeAverageVec Q (F u)) =
      vecDot e (volumeAverageVec Q (F w.toH1)) +
        vecDot e (volumeAverageVec Q (fun x ↦ matVecMul (a x - 1) (u.grad x - w.toH1.grad x))) := by
    have hFdef : (fun x ↦ matVecMul (a x - 1) (u.grad x - w.toH1.grad x)) =
        fun x ↦ F u x - F w.toH1 x := funext fun x ↦ Matrix.mulVec_sub _ _ _
    rw [hFdef, ← vecDot_add_right]
    congr 1
    ext i
    change volumeAverage Q (fun x ↦ F u x i) =
      volumeAverage Q (fun x ↦ F w.toH1 x i) + volumeAverage Q (fun x ↦ (F u x - F w.toH1 x) i)
    simp only [Pi.sub_apply]
    rw [volumeAverage, volumeAverage, volumeAverage,
      integral_sub ((hF u).eval i |>.integrable one_le_two) ((hF w.toH1).eval i |>.integrable one_le_two)]
    ring
  change vecDot e (volumeAverageVec Q (F u)) ≤ _
  rw [hsplit, hid]
  let R := Real.sqrt (2 * J)
  let X := Real.sqrt ν * vectorNormalizedL2On Q w.toH1.grad
  let Y := Real.sqrt ν * vectorNormalizedL2On Q u.grad
  let Z := Real.sqrt ν * vectorNormalizedL2On Q f.toH1.grad
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  change X ≤ Y + D * B * N at hwE
  change Z ≤ 1 + R at hcell
  change vecDot e (volumeAverageVec Q (F w.toH1)) ≤ R * X at hwflux
  have hforcing : volumeAverage Q (fun x ↦ vecDot (g x) (f.toH1.grad x - e)) ≤
      C * B * N * Z := (le_abs_self _).trans (hfE.trans_eq (by ring))
  refine (add_le_add hwflux hforcing).trans ?_
  have hX' := mul_le_mul_of_nonneg_left hwE hR
  have hZ' := mul_le_mul_of_nonneg_left hcell (by positivity : 0 ≤ C * B * N)
  have hroot' := mul_le_mul_of_nonneg_right hroot (mul_nonneg (add_nonneg hC.le hD.le)
    (mul_nonneg hB hN))
  have hcoef : Real.sqrt (2 * ν * J) * vectorNormalizedL2On Q u.grad = R * Y := by
    rw [show 2 * ν * J = (2 * J) * ν by ring, Real.sqrt_mul (by positivity)]
    ring
  rw [hcoef]
  nlinarith only [hX', hZ', hroot', mul_nonneg (Real.sqrt_nonneg 2)
    (mul_nonneg (add_nonneg hC.le hD.le) (mul_nonneg hB hN)),
    mul_nonneg hD.le (mul_nonneg hB hN), mul_nonneg (add_nonneg hC.le hD.le)
      (mul_nonneg (sq_nonneg B) hN)]

end AZCondensed.Local.OneCube
