module

public import AZCondensed.Local.OneCube.Partition
public import AZCondensed.Prelim.Fractional.Besov
public import AZCondensed.Prelim.Fractional.Norms
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.Carrier
public import Homogenization.PDE.Harmonic
public import Homogenization.Sobolev.Fractional.EuclideanWspLocalization
import AZCondensed.Local.OneCube.ForcedBesov
import AZCondensed.Local.OneCube.SubcubeFlux
import AZCondensed.Local.OneCube.PoissonDefect
import AZCondensed.Local.OneCube.Rescale
import AZCondensed.Prelim.DirichletMap.Boundary
import AZCondensed.Prelim.Cubes.Geometry
import AZCondensed.Model.Basic.Domains
import Homogenization.Sobolev.PotentialSolenoidalL2Realization
import Homogenization.Ambient.BlockMatrix
import Homogenization.PDE.DirichletRHS
import Algsuperdiff.Section4.Provider.ExcessDecay.CoarseMeanComparison
import Algsuperdiff.Section4.Provider.ExcessDecay.AffineSplitLift

/-! # Forced comparison with a Laplace solution on a partition -/

public section

open MeasureTheory Homogenization AZCondensed.Prelim AZCondensed.DirichletMap
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

namespace AZCondensed.Local.OneCube

variable {d : ℕ}

private theorem normalized_vector_smul (Q : Set (Vec d)) (r : ℝ) (hr : 0 ≤ r)
    (g : Vec d → Vec d) :
    vectorNormalizedL2On Q (r • g) = r * vectorNormalizedL2On Q g := by
  unfold vectorNormalizedL2On normalizedL2On volumeAverage
  simp only [Pi.smul_apply, euclideanNorm_smul, abs_of_nonneg hr, mul_pow, integral_const_mul]
  rw [← mul_left_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr]

private theorem fractional_smul (Q : Set (Vec d)) (r : ℝ) (hr : 0 ≤ r)
    (g : Vec d → Vec d) (s : ℝ) :
    fracSeminorm s Q (r • g) = ENNReal.ofReal r * fracSeminorm s Q g := by
  unfold fracSeminorm
  simp_rw [Pi.smul_apply, ← smul_sub, vecNormSq_smul, ENNReal.ofReal_mul (sq_nonneg r),
    mul_assoc, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [← mul_left_comm, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (sq_nonneg r) (by norm_num),
    ← Real.sqrt_eq_rpow, Real.sqrt_sq hr]

private theorem fracFullNorm_smul (Q : Set (Vec d)) (r : ℝ) (hr : 0 ≤ r)
    (g : Vec d → Vec d) (c : ℤ) :
    fracFullNorm c Q (r • g) = ENNReal.ofReal r * fracFullNorm c Q g := by
  change ENNReal.ofReal (vectorNormalizedL2On Q (r • g)) + _ =
    ENNReal.ofReal r * (ENNReal.ofReal (vectorNormalizedL2On Q g) + _)
  rw [normalized_vector_smul Q r hr g, ENNReal.ofReal_mul hr, fractional_smul Q r hr,
    mul_add, mul_left_comm _ (ENNReal.ofReal r)]

private theorem exists_poisson_correction [NeZero d] {Q : Set (Vec d)}
    (hQ : IsOpenBoundedConvexDomain Q) (hne : Q.Nonempty)
    (F : Vec d → Vec d) (hF : MemVectorL2 Q F) :
    ∃ v : H10Function Q, ∀ w : H10Function Q,
      (∫ x in Q, vecDot (v.grad x) (w.grad x)) = ∫ x in Q, vecDot (F x) (w.grad x) := by
  let : IsFiniteMeasure (volumeMeasureOn Q) := hQ.isFiniteMeasure_restrict_volume
  obtain ⟨v, hv⟩ :=
    exists_isZeroTraceDirichletRhsWeakSolution_of_potentialZeroTraceClosureRealization
      hF (PotentialSolenoidalL2Data.hasPotentialZeroTraceClosureRealization_of_isOpenBoundedConvexDomain hQ)
      hne (isEllipticFieldOn_identityCoeffField (d := d) hQ.isOpen.measurableSet)
  refine ⟨v, fun w ↦ ?_⟩
  simpa only [matVecMul_identityCoeffField] using hv w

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
    (e_dual_osc : ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (k : ℤ)
      (F : Vec d → Vec d) (v : H10Function (cube z k)),
        MemVectorL2 (cube z k) F →
        (∀ w : H10Function (cube z k),
          (∫ x in cube z k, vecDot (v.grad x) (w.grad x)) =
            ∫ x in cube z k, vecDot (F x) (w.grad x)) →
        ENNReal.ofReal ((3 : ℝ)^(-k) * normalizedL2On (cube z k) v.toFun) ≤
          ENNReal.ofReal C * ENNReal.ofReal ((3 : ℝ)^(-(k : ℝ) / 4)) *
            Prelim.besovNegNorm (1 / 4) z k F)

include e_J_var e_app_error e_full_pair e_atom_partition e_local_inherit e_dual_osc in
/-- Equation (3.37). The Laplace comparison with matching boundary data is bounded by the
homogenization error, the partition forcing norm, and the forcing difference. -/
theorem _root_.AZCondensed.forced_partition_comparison_of_inputs :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : Vec d) (n : ℤ) (ν σ : ℝ), 0 < ν → 0 < σ →
    ∀ a : CoeffField d,
    (∀ i j : Fin d, MemLp (fun x ↦ a x i j) ⊤ (volume.restrict (cube y n))) →
    (∀ᵐ x ∂volume.restrict (cube y n), a x + matTranspose (a x) = (2 * ν) • (1 : Mat d)) →
    ∀ (u v : H1Function (cube y n)) (g g' : VectorL2 (cube y n)) (c : ℤ) (hc : c ≤ n),
      Prelim.fracSeminorm (1 / 4) (cube y n) g < ⊤ →
      IsDivFormWeakSolutionOn a (cube y n) u g →
      IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (cube y n) v g' →
      HasZeroTraceDifferenceOn (cube y n) u v →
      let B := partitionErrorMax y n c hc a σ
      (3 : ℝ) ^ (-n) * normalizedL2On (cube y n) (fun x ↦ u x - v x) ≤
        C * homogenizationError y n (1 / 16) a σ *
          Real.sqrt (ν / σ) * vectorNormalizedL2On (cube y n) u.grad +
        C * σ⁻¹ * (B * (1 + B) *
          (Prelim.fracFullNorm c (cube y n) (fun x ↦ g x - volumeAverageVec (cube y n) g)).toReal +
          vectorNormalizedL2On (cube y n) (fun x ↦ g x - g' x)) := by
  obtain ⟨C, hC, hflux⟩ := exists_forced_flux_besov_le_of_inputs (d := d)
    e_J_var e_app_error e_full_pair e_atom_partition e_local_inherit
  obtain ⟨D, hD, hdual⟩ := e_dual_osc
  obtain ⟨K, hK, hdiff⟩ := besovNegNorm_sub_le_l2 d
  let R := D * (Real.sqrt C + K)
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨R, hR, ?_⟩
  intro y n ν σ hν hσ a hb hs u v g g' c hc hfrac hu hv ht B
  let Q := cube y n
  let a₁ : CoeffField d := σ⁻¹ • a
  let r := σ⁻¹
  have hr : 0 < r := inv_pos.mpr hσ
  let m := volumeAverageVec Q g
  let g₁ : Vec d → Vec d := r • (fun x ↦ g x - m)
  let g₂ : Vec d → Vec d := r • (fun x ↦ g' x - m)
  let F : Vec d → Vec d := fun x ↦ matVecMul (a₁ x - 1) (u.grad x)
  let Δ := fun x ↦ g₁ x - g₂ x
  let E := homogenizationError y n (1 / 16) a σ
  let N := (fracFullNorm c Q (fun x ↦ g x - m)).toReal
  let G := vectorNormalizedL2On Q u.grad
  let H := vectorNormalizedL2On Q (fun x ↦ g x - g' x)
  let P := E * Real.sqrt (ν / σ) * G + r * B * (1+B) * N
  have hQ : IsOpenBoundedConvexDomain Q := by
    change IsOpenBoundedConvexDomain (cube y n)
    rw [cube_eq_axisCube]
    exact isOpenBoundedConvexDomain_axisCube _ _
  let : IsFiniteMeasure (volume.restrict Q) := hQ.isFiniteMeasure_restrict_volume
  have hvol : 0 < (volume Q).toReal := by
    change 0 < (volume (cube y n)).toReal
    rw [volume_cube_toReal]
    positivity
  have hg : MemVectorL2 Q g := Lp.memLp g
  have hg' : MemVectorL2 Q g' := Lp.memLp g'
  have hg₁ : MemVectorL2 Q g₁ := (hg.sub (memLp_const _)).const_smul r
  have hg₂ : MemVectorL2 Q g₂ := (hg'.sub (memLp_const _)).const_smul r
  have hB : 0 ≤ B := by
    have hcard : (cellIndex d c n).ncard ≠ 0 := by rw [ncard_cellIndex hc]; positivity
    obtain ⟨i, hi⟩ := Set.nonempty_of_ncard_ne_zero hcard
    exact (Real.sqrt_nonneg _).trans (partitionError_ge hc y a σ i hi)
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  have hG : 0 ≤ G := normalizedL2On_nonneg _ _
  have hH : 0 ≤ H := normalizedL2On_nonneg _ _
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hP₀ : 0 ≤ P := by dsimp only [P]; positivity
  have hb₁ (i j : Fin d) : MemLp (fun x ↦ a₁ x i j) ⊤ (volume.restrict Q) :=
    (hb i j).const_smul r
  have hs₁ : ∀ᵐ x ∂volume.restrict Q,
      a₁ x + matTranspose (a₁ x) = (2 * (ν / σ)) • (1 : Mat d) := by
    filter_upwards [hs] with x hx
    change r • a x + r • matTranspose (a x) = _
    rw [← smul_add, hx, smul_smul]
    congr 1
    dsimp [r]
    ring
  have ha₁ : IsUniformlyElliptic Q a₁ := by
    refine ⟨hb₁, ν / σ, div_pos hν hσ, ?_⟩
    filter_upwards [hs₁] with x hx e
    rw [← vecDot_matVecMul_symmPart, symmPart_eq_smul_add_transpose, hx,
      smul_smul, show (1 / 2 : ℝ) * (2 * (ν / σ)) = ν / σ by ring,
      smul_matVecMul, show matVecMul (1 : Mat d) e = e from Matrix.one_mulVec e,
      vecDot_smul_right]
    rfl
  have hu₁ : IsDivFormWeakSolutionOn a₁ Q u g₁ := by
    have h : IsDivFormWeakSolutionOn a Q u (fun x ↦ g x - m) := by
      intro φ
      rw [hu φ, integral_vecDot_sub_const_zeroTraceGrad_eq hg φ m]
    exact ((homogenizationAtom_error_normalize a hσ).2.2 _ _ _).1 h
  have hv₁ : IsDivFormWeakSolutionOn (fun _ ↦ (1 : ℝ) • (1 : Mat d)) Q v g₂ := by
    have h : IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) Q v (fun x ↦ g' x - m) := by
      intro φ
      rw [hv φ, integral_vecDot_sub_const_zeroTraceGrad_eq hg' φ m]
    have h' := ((homogenizationAtom_error_normalize (fun _ ↦ σ • (1 : Mat d)) hσ).2.2 _ _ _).1 h
    have haeq : σ⁻¹ • (fun _ : Vec d ↦ σ • (1 : Mat d)) = fun _ ↦ (1 : ℝ) • (1 : Mat d) := by
      funext x
      rw [Pi.smul_apply, smul_smul, inv_mul_cancel₀ hσ.ne']
    rwa [haeq] at h'
  have hF : MemVectorL2 Q F := by
    simp only [F, sub_matVecMul, show ∀ v : Vec d, matVecMul 1 v = v from Matrix.one_mulVec]
    exact (memVectorL2_coeff_mul ha₁ u.grad_memVectorL2).sub u.grad_memVectorL2
  obtain ⟨_, p, hp, _, hP⟩ := exists_poisson_replacement_defect ha₁ one_pos u v g₁ g₂ hg₁ hg₂ hu₁ hv₁ ht
  simp only [inv_one, one_smul] at hP
  have hΔL : MemVectorL2 Q Δ := hg₁.sub hg₂
  obtain ⟨p₂, hp₂⟩ := exists_poisson_correction hQ (Model.cube_isDomain y n).2.2 Δ hΔL
  let p₁ := p - p₂
  have hp₁ : ∀ w : H10Function Q,
      (∫ x in Q, vecDot (p₁.grad x) (w.grad x)) = ∫ x in Q, vecDot (F x) (w.grad x) := by
    intro w
    change (∫ x in Q, vecDot ((p.toH1Function - p₂.toH1Function).grad x) (w.grad x)) = _
    rw [H1Function.sub_grad]
    have hpL := integrableOn_vecDot_of_memVectorL2 p.toH1Function.grad_memVectorL2
      w.toH1Function.grad_memVectorL2
    have hp₂L := integrableOn_vecDot_of_memVectorL2 p₂.toH1Function.grad_memVectorL2
      w.toH1Function.grad_memVectorL2
    simp_rw [sub_eq_add_neg, vecDot_add_left, vecDot_neg_left, ← sub_eq_add_neg]
    rw [integral_sub hpL hp₂L, hP w, hp₂ w]
    change (∫ x in Q, vecDot (F x + Δ x) (w.grad x)) - _ = _
    simp_rw [vecDot_add_left]
    rw [integral_add (integrableOn_vecDot_of_memVectorL2 hF w.toH1Function.grad_memVectorL2)
      (integrableOn_vecDot_of_memVectorL2 hΔL w.toH1Function.grad_memVectorL2), add_sub_cancel_right]
  have hg₁frac : fracSeminorm (1 / 4) Q g₁ ≠ ∞ := by
    rw [show g₁ = r • (fun x ↦ g x - m) from rfl, fractional_smul Q r hr.le,
      fracSeminorm_sub_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfrac.ne
  have hg₁mean : volumeAverageVec Q g₁ = 0 := by
    have h : volumeAverageVec Q (fun x ↦ g x - m) = 0 :=
      volumeAverageVec_sub_average_eq_zero hg hvol.ne'
    ext i
    change volumeAverage Q (r • fun x ↦ (g x - m) i) = 0
    rw [volumeAverage_smul]
    change r * (volumeAverageVec Q (fun x ↦ g x - m)) i = 0
    rw [h, Pi.zero_apply, mul_zero]
  have hflux₁ := hflux y n c hc a₁ (ν/σ) (div_pos hν hσ) ha₁ hs₁
    u g₁ hg₁ hg₁frac hg₁mean hu₁
  have herr := (homogenizationAtom_error_normalize a hσ).2.1
  have hpart : partitionErrorMax y n c hc a₁ 1 = B := by
    change partitionErrorMax y n c hc (σ⁻¹ • a) 1 = partitionErrorMax y n c hc a σ
    unfold partitionErrorMax
    simp_rw [herr]
  have hN₁ : (fracFullNorm c Q g₁).toReal = r * N := by
    rw [show g₁ = r • (fun x ↦ g x - m) from rfl, fracFullNorm_smul Q r hr.le,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.le]
  have hmatch : homogenizationError y n (1 / 16) a₁ 1 = E := herr _ _ _
  rw [hmatch, hpart, hN₁] at hflux₁
  let k := (3 : ℝ) ^ (-(n : ℝ) / 4)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hk2 : k ^ 2 = (3 : ℝ) ^ (-(n : ℝ) / 2) := by
    dsimp [k]
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    norm_num
    ring
  have hF₁ : ENNReal.ofReal k * besovNegNorm (1 / 4) y n F ≤
      ENNReal.ofReal (Real.sqrt C * P) := by
    apply (ENNReal.rpow_le_rpow_iff (z := 2) (by norm_num)).1
    rw [ENNReal.rpow_two, ENNReal.rpow_two, mul_pow, ← ENNReal.ofReal_pow hk, hk2,
      ← ENNReal.ofReal_pow (by positivity)]
    refine hflux₁.trans (ENNReal.ofReal_le_ofReal ?_)
    change C * E ^ 2 * (ν / σ) * G ^ 2 + C * B ^ 2 * (1+B) ^ 2 * (r*N) ^ 2 ≤ _
    rw [show (Real.sqrt C * P) ^ 2 = C * P ^ 2 by rw [mul_pow, Real.sq_sqrt hC.le]]
    dsimp only [P]
    have hS : ν/σ = (Real.sqrt (ν/σ)) ^ 2 := (Real.sq_sqrt (div_nonneg hν.le hσ.le)).symm
    nth_rw 1 [hS]
    have hX : 0 ≤ E * Real.sqrt (ν/σ) * G := by positivity
    have hY : 0 ≤ r * B * (1+B) * N := by positivity
    nlinarith only [mul_nonneg hC.le (mul_nonneg hX hY)]
  have hΔ : Δ = r • fun x ↦ g x - g' x := by
    funext x
    change r • (g x - m) - r • (g' x - m) = r • (g x - g' x)
    rw [← smul_sub, sub_sub_sub_cancel_right]
  have hF₂ := hdiff y n g₁ g₂ hg₁ hg₂
  change ENNReal.ofReal k * besovNegNorm (1 / 4) y n Δ ≤
    ENNReal.ofReal (K * vectorNormalizedL2On Q Δ) at hF₂
  have hnormΔ : vectorNormalizedL2On Q Δ = r * H := by
    rw [hΔ, normalized_vector_smul Q r hr.le]
  rw [hnormΔ] at hF₂
  have h₁ := hdual y n F p₁ hF hp₁
  have h₂ := hdual y n Δ p₂ hΔL hp₂
  rw [mul_assoc] at h₁ h₂
  have h₁' := h₁.trans (mul_le_mul' (le_refl (ENNReal.ofReal D)) hF₁)
  have h₂' := h₂.trans (mul_le_mul' (le_refl (ENNReal.ofReal D)) hF₂)
  rw [← ENNReal.ofReal_mul hD.le] at h₁' h₂'
  have hL₁ := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h₁'
  have hL₂ := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h₂'
  have hn : normalizedL2On Q (fun x ↦ u x - v x) = normalizedL2On Q p.toFun := by
    unfold normalizedL2On
    congr 2
    funext x
    rw [hp x]
    ring
  have hadd := normalizedL2On_add_le p₁.toH1Function.memL2 p₂.toH1Function.memL2
  have hfun : (fun x ↦ p₁.toFun x + p₂.toFun x) = p.toFun := by
    funext x
    change (p.toH1Function - p₂.toH1Function).toFun x + p₂.toFun x = _
    rw [H1Function.sub_toFun, sub_add_cancel]
  rw [hfun] at hadd
  rw [hn]
  refine (mul_le_mul_of_nonneg_left hadd (by positivity)).trans ?_
  rw [mul_add]
  refine (add_le_add hL₁ hL₂).trans ?_
  change D * (Real.sqrt C * P) + D * (K * (r * H)) ≤
    R * E * Real.sqrt (ν/σ) * G + R * r * (B * (1+B) * N + H)
  have hX : 0 ≤ E * Real.sqrt (ν/σ) * G := by positivity
  have hY : 0 ≤ r * B * (1+B) * N := by positivity
  dsimp only [P, R]
  nlinarith only [mul_nonneg (mul_nonneg hD.le hK.le) (add_nonneg hX hY),
    mul_nonneg (mul_nonneg hD.le (Real.sqrt_nonneg C)) (mul_nonneg hr.le hH)]

end AZCondensed.Local.OneCube
