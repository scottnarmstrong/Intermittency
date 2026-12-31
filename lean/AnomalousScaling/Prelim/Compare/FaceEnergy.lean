module

public import AnomalousScaling.Prelim.Defs.Error
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.Section4.Support.NormalizedL2
public import Algsuperdiff.Section4.Provider.ExcessDecay.BoundaryLaneWindows
import AnomalousScaling.Prelim.Shared.Ellipticity
import AnomalousScaling.Prelim.Compare.Ellipticity
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.FaceTools
import AnomalousScaling.Prelim.Compare.Flux
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Compare.Pairing
import AnomalousScaling.Prelim.HomogDet.Caccioppoli
import Algsuperdiff.Section4.Provider.ExcessDecay.BoundaryCoveringTrace
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepWindows
import Algsuperdiff.Section4.Provider.ExcessDecay.ResidueScalarFlush
import Homogenization.Book.Ch02.Theorems.HomogenizationError.InfinityOne

/-!
# The energy bound at a face

`l.pre.compare`(b), second display (`05:403`), in coordinates centred at `D = □_m`:
`σ^{-1/2} √ν ‖∇u‖_{L̲²(U_{n-3})} ≤ C (3^{-n} ‖u - (u)_{U_n}‖_{L̲²(U_n)} + |ξ|)`.

The cube meeting the face is ABK26's well-placed cube `K` of scale `n - 1`. One subtracts from
`u` the `a`-harmonic function on `K` with boundary values `ℓ_ξ`; the mean of `u - ℓ_ξ` on `K` is
controlled through the flush subcube `K'` of scale `n - 3`, and the resulting term is absorbed.
-/

public section

open MeasureTheory Homogenization Homogenization.Book Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal Pointwise

namespace AnomalousScaling

variable {d : ℕ}

/-- The Caccioppoli inequality on a cube with `ℰ_{1/16} ≤ 1`, all factors absorbed. -/
private theorem exists_caccioppoli_const (d : ℕ) [NeZero d] :
    ∃ A : ℝ, 0 < A ∧ ∀ (x : Vec d) (l : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (cube x l) a → ∀ σ : ℝ, 0 < σ → homogErrorS (1 / 16) 1 x l a σ ≤ 1 →
      ∀ z ∈ openCubeSet (originCube d l), ∀ u : H1Function (cube x l),
        IsDivFormWeakSolutionOn a (cube x l) u 0 →
        LocalizedZeroTraceFunctionOn (cube x l) (cube (x + z) (l - 1)) u.toFun →
        volumeAverage (cube x l ∩ cube (x + z) (l - 2))
            (fun y ↦ vecDot (u.grad y) (matVecMul (a y) (u.grad y))) ≤
          A * σ * ((3 : ℝ) ^ (-l)) ^ 2 * volumeAverage (cube x l) (fun y ↦ u.toFun y ^ 2) := by
  obtain ⟨C, hC, H⟩ := exists_caccioppoli_rotCube d
  refine ⟨(2 * C) ^ 4 * 16 ^ 2, by positivity, fun x l a ha σ hσ hE z hz u hu htr ↦ ?_⟩
  have key := H 1 (one_mem _) x l a
  have hfam := @exists_isFamilyOn_rigidPull d 1 (one_mem _) x l a
  rw [compare_rotCube_one x l] at key hfam
  simp only [compare_rotCube_one] at key
  have h := key ha (1 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) z hz u
    hu htr
  obtain ⟨F, hF⟩ := hfam ha
  have h1adm : (Ch02.MultiscaleExponent.finite 1).IsAdmissible := by
    norm_num [Ch02.MultiscaleExponent.IsAdmissible]
  set lam := lowerEllipticity (1 / 4) (.finite 1) 1 x l a with hlamdef
  set Lam := upperEllipticity (1 / 4) (.finite 1) 1 x l a with hLamdef
  have hlam : 0 < lam := by
    rw [hlamdef, lowerEllipticity_eq hF]
    exact Ch02.lambdaSq_pos _ _ (by norm_num) h1adm
  have hLam : 0 ≤ Lam := by
    rw [hLamdef, upperEllipticity_eq hF]
    exact Ch02.LambdaSq_nonneg _ _ (by norm_num) h1adm
  have hP : σ⁻¹ * Lam + σ * lam⁻¹ ≤ 16 := by
    have h' := LocalStability.ellipticity_le_of_homogErrorS (r := 1 / 16) (τ := 1 / 4) (q := 1)
      (by norm_num) hσ (.inr ⟨rfl, by norm_num⟩) 1 x l a
    refine h'.trans ?_
    have h0 : 0 ≤ homogErrorS (1 / 16) 1 x l a σ := homogErrorS_nonneg (by norm_num) ..
    nlinarith only [hE, h0]
  have hp : σ⁻¹ * Lam ≤ 16 := le_trans (le_add_of_nonneg_right
    (mul_nonneg hσ.le (inv_nonneg.2 hlam.le))) hP
  have hq : σ * lam⁻¹ ≤ 16 := le_trans (le_add_of_nonneg_left
    (mul_nonneg (inv_nonneg.2 hσ.le) hLam)) hP
  have hLam' : Lam ≤ σ * 16 := by
    have := mul_le_mul_of_nonneg_left hp hσ.le
    rwa [mul_inv_cancel_left₀ hσ.ne'] at this
  have hratio : (Lam / lam) ^ (1 / 2 : ℝ) ≤ 16 := by
    have h2 : Lam / lam ≤ 16 ^ 2 := by
      have h3 : Lam / lam = (σ⁻¹ * Lam) * (σ * lam⁻¹) := by field_simp
      rw [h3, sq]
      exact mul_le_mul hp hq (mul_nonneg hσ.le (inv_nonneg.2 hlam.le)) (by norm_num)
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq (by norm_num))
  have he1 : (C / (1 - 1 / 4 - 1 / 4)) ^ (2 + 4 * (1 / 4) / (1 - 1 / 4 - 1 / 4) : ℝ) =
      (2 * C) ^ 4 := by
    rw [show (2 + 4 * (1 / 4) / (1 - 1 / 4 - 1 / 4) : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, show C / (1 - 1 / 4 - 1 / 4) = 2 * C by ring]
  have he2 : (1 / 4 : ℝ) / (1 - 1 / 4 - 1 / 4) = 1 / 2 := by norm_num
  have he3 : (3 : ℝ) ^ (-2 * (l : ℝ)) = ((3 : ℝ) ^ (-l)) ^ 2 := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul_natCast three_pos.le]
    push_cast
    ring_nf
  rw [he1, he2, he3] at h
  refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    (compare_average_nonneg fun _ ↦ sq_nonneg _))
  calc (2 * C) ^ 4 * (Lam / lam) ^ (1 / 2 : ℝ) * Lam ≤ (2 * C) ^ 4 * 16 * (σ * 16) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hratio (by positivity)) hLam' hLam (by positivity)
    _ = (2 * C) ^ 4 * 16 ^ 2 * σ := by ring

/-- The Caccioppoli inequality on `K` for a core centred at `q`. -/
private theorem exists_caccioppoli_core (d : ℕ) [NeZero d] :
    ∃ A : ℝ, 0 < A ∧ ∀ (c q : Vec d) (n : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (cube c (n - 1)) a → ∀ ν : ℝ,
      (∀ᵐ p ∂volume.restrict (cube c (n - 1)), symmPart (a p) = ν • (1 : Mat d)) →
      ∀ σ : ℝ, 0 < σ → homogErrorS (1 / 16) 1 c (n - 1) a σ ≤ 1 →
      q - c ∈ openCubeSet (originCube d (n - 1)) → ∀ v : H1Function (cube c (n - 1)),
        IsDivFormWeakSolutionOn a (cube c (n - 1)) v 0 →
        LocalizedZeroTraceFunctionOn (cube c (n - 1)) (cube q (n - 2)) v.toFun →
        ν * volumeAverage (cube c (n - 1) ∩ cube q (n - 3)) (fun p ↦ vecNormSq (v.grad p)) ≤
          A * σ * (9 / ((3 : ℝ) ^ n) ^ 2) *
            volumeAverage (cube c (n - 1)) (fun p ↦ v.toFun p ^ 2) := by
  obtain ⟨A, hA, HA⟩ := exists_caccioppoli_const d
  refine ⟨A, hA, fun c q n a ha ν has σ hσ hE hq v hv htr ↦ ?_⟩
  have hcq : c + (q - c) = q := add_sub_cancel c q
  have h1 : n - 1 - 1 = n - 2 := by ring
  have h2 : n - 1 - 2 = n - 3 := by ring
  have h3 : ((3 : ℝ) ^ (-(n - 1))) ^ 2 = 9 / ((3 : ℝ) ^ n) ^ 2 := by
    rw [zpow_neg, (compare_three_zpow n).1]
    have : (3 : ℝ) ^ n ≠ 0 := (zpow_pos three_pos _).ne'
    field_simp
    norm_num
  have h := HA c (n - 1) a ha σ hσ hE (q - c) hq v hv (by rw [hcq, h1]; exact htr)
  rw [hcq, h2, h3, compare_average_energy
    (ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left has)] at h
  exact h

/-- No face is seen: Caccioppoli for `u - (u)_{U_n}`. -/
private theorem exists_face_interior (d : ℕ) [NeZero d] :
    ∃ A ε : ℝ, 0 < A ∧ 0 < ε ∧ ∀ (z : Vec d) (m n : ℤ), n + 1 ≤ m →
      z ∈ openCubeSet (originCube d m) →
      ∀ a : CoeffField d, IsUniformlyElliptic (cube z n) a →
      ∀ ν : ℝ, (∀ᵐ p ∂volume.restrict (cube z n), symmPart (a p) = ν • (1 : Mat d)) →
      ∀ σ : ℝ, 0 < σ → ∀ s : ℝ, 0 < s → s ≤ 1 / 4 → homogErrorS (s / 8) 1 z n a σ ≤ ε →
      ∀ u : H1Function (openCubeSet (originCube d m)),
        IsDivFormWeakSolutionOn a (openCubeSet (originCube d m)) u 0 →
        (∀ i, |z i| ≤ wellPlacedHalfGap m (n - 1)) → ∀ mean : ℝ,
        ν * volumeAverage (truncatedWindow z m (n - 3)) (fun p ↦ vecNormSq (u.grad p)) ≤
          A * σ * (volumeAverage (truncatedWindow z m n) (fun p ↦ (u.toFun p - mean) ^ 2) /
            ((3 : ℝ) ^ n) ^ 2) := by
  obtain ⟨A, hA, HA⟩ := exists_caccioppoli_core d
  obtain ⟨CE, hCE, HE⟩ := exists_compare_error_sub d
  refine ⟨A * 9 * (3 : ℝ) ^ (5 * d), CE⁻¹, by positivity, inv_pos.2 hCE,
    fun z m n hnm hz a ha ν has σ hσ s hs hs4 hE u hu hint mean ↦ ?_⟩
  obtain ⟨hKD, hKV, hzc, hpatch, hcz⟩ := compare_wellPlaced hnm hz
  rw [hcz hint] at hKD hKV hzc hpatch
  have ht0 : (0 : ℝ) < (3 : ℝ) ^ n := zpow_pos three_pos _
  obtain ⟨hdom, hne, hfin, hvol⟩ := compare_cube_domain z (n - 1)
  have hEK : homogErrorS (1 / 16) 1 z (n - 1) a σ ≤ 1 := by
    refine (HE z z (n - 1) n a ha σ hσ s hs hs4 (by omega) (by omega) hKV).trans ?_
    have h := mul_le_mul_of_nonneg_left hE hCE.le
    rwa [mul_inv_cancel₀ hCE.ne'] at h
  have : IsFiniteMeasure (volumeMeasureOn (cube z (n - 1))) := isFiniteMeasure_restrict.2 hfin
  obtain ⟨v, hvg, hvf⟩ : ∃ v : H1Function (cube z (n - 1)),
      v.grad = u.grad ∧ ∀ p, v.toFun p = u.toFun p - mean :=
    ⟨(u.restrict hdom.isOpen hKD).addConst (-mean),
      funext fun p ↦ H1Function.grad_addConst _ _ p, fun _ ↦ (sub_eq_add_neg _ _).symm⟩
  have hvsol : IsDivFormWeakSolutionOn a (cube z (n - 1)) v 0 := fun φ ↦ by
    rw [hvg]
    exact isDivFormWeakSolutionOn_restrict hdom.isOpen hKD hu φ
  have htr : LocalizedZeroTraceFunctionOn (cube z (n - 1)) (cube z (n - 2)) v.toFun := by
    have key := @localizedZeroTraceFunctionOn_rotCube d 1 (one_mem _) z 0 (n - 1)
      (compare_cube_mono 0 (by omega))
    rw [add_zero, show n - 1 - 1 = n - 2 by ring, compare_rotCube_one z (n - 1)] at key
    simp only [compare_rotCube_one] at key
    exact key v
  have h := HA z z n a (compare_isUniformlyElliptic_mono ha hKV) ν
    (ae_restrict_of_ae_restrict_of_subset hKV has) σ hσ hEK hzc v hvsol htr
  have hmono : cube z (n - 3) ⊆ cube z (n - 1) := compare_cube_mono z (by omega)
  have hU3 : cube z (n - 1) ∩ cube z (n - 3) = truncatedWindow z m (n - 3) :=
    Set.Subset.antisymm (fun p hp ↦ ⟨hp.2, hKD hp.1⟩) fun p hp ↦ ⟨hmono hp.1, hp.1⟩
  rw [hU3, hvg] at h
  simp only [hvf] at h
  have hUN := volume_toReal_truncatedWindow_bounds (m := m) (k := n) z hz (by omega)
  have hKUN : cube z (n - 1) ⊆ truncatedWindow z m n := Set.subset_inter hKV hKD
  have hOint : IntegrableOn (fun p ↦ (u.toFun p - mean) ^ 2) (truncatedWindow z m n) := by
    have : IsFiniteMeasure (volume.restrict (openCubeSet (originCube d m))) :=
      isFiniteMeasure_restrict.2 (isBounded_openCubeSet _).measure_lt_top.ne
    exact ((u.memL2.sub (memLp_const mean)).integrable_sq).mono_measure
      (Measure.restrict_mono Set.inter_subset_right le_rfl)
  have hOK := compare_volumeAverage_le hKUN (le_of_eq (show ((3 : ℝ) ^ (n - 1)) ^ d = _ from
      hvol.symm)) (pow_pos (zpow_pos three_pos _) d) hUN.2
    (compare_pow_ratio ht0.le (by rw [(compare_three_zpow n).1]; linarith only [ht0]))
    (by positivity) (fun _ ↦ sq_nonneg _) hOint
    (measure_ne_top_of_subset Set.inter_subset_left (compare_cube_domain z n).2.2.1)
  refine h.trans ((mul_le_mul_of_nonneg_left hOK (by positivity)).trans_eq ?_)
  ring

/-- The `a`-harmonic function `v = ℓ_ξ + z₀` on `K` with the boundary values of `ℓ_ξ`: its
energy, and the smallness of `z₀`. -/
private theorem exists_face_corrector (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ CH ε : ℝ, 0 < CH ∧ 0 < ε ∧ ∀ (c z : Vec d) (n : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (cube z n) a → ∀ ν : ℝ, 0 < ν →
      (∀ᵐ p ∂volume.restrict (cube z n), symmPart (a p) = ν • (1 : Mat d)) →
      ∀ σ : ℝ, 0 < σ → ∀ s : ℝ, 0 < s → s ≤ 1 / 4 → homogErrorS (s / 8) 1 z n a σ ≤ ε →
      cube c (n - 1) ⊆ cube z n → homogErrorS (1 / 16) 1 c (n - 1) a σ ≤ 1 →
      ∀ ξ : Vec d, ∃ (z0 : H10Function (cube c (n - 1))) (v : H1Function (cube c (n - 1))),
        (∀ p, v.toFun p = vecDot ξ p + z0.toH1Function.toFun p) ∧
        (∀ p, v.grad p = ξ + z0.toH1Function.grad p) ∧
        IsDivFormWeakSolutionOn a (cube c (n - 1)) v 0 ∧
        ν * volumeAverage (cube c (n - 1)) (fun p ↦ vecNormSq (v.grad p)) ≤
          σ * (9 * vecNorm ξ ^ 2) ∧
        volumeAverage (cube c (n - 1)) (fun p ↦ z0.toH1Function.toFun p ^ 2) ≤
          9 * CH ^ 2 * ((3 : ℝ) ^ n) ^ 2 * vecNorm ξ ^ 2 := by
  obtain ⟨CH, hCH, HH⟩ := exists_compare_harmonic_le d hd
  refine ⟨CH, 1, hCH, one_pos,
    fun c z n a ha ν hν has σ hσ s hs hs4 hE hKV hEK ξ ↦ ?_⟩
  obtain ⟨hdom, hne, hfin, hvol⟩ := compare_cube_domain c (n - 1)
  have ht0 : (0 : ℝ) < (3 : ℝ) ^ n := zpow_pos three_pos _
  have haK : IsUniformlyElliptic (cube c (n - 1)) a := compare_isUniformlyElliptic_mono ha hKV
  have hasK := ae_restrict_of_ae_restrict_of_subset hKV has
  have hKfin : IsFiniteMeasure (volume.restrict (cube c (n - 1))) :=
    isFiniteMeasure_restrict.2 hfin
  set ℓ := H1Function.affineOnIsSobolevRegularDomain hdom.isSobolevRegularDomain ξ with hℓ
  have hℓg : ∀ p, ℓ.grad p = ξ :=
    H1Function.affineOnIsSobolevRegularDomain_grad hdom.isSobolevRegularDomain ξ
  have hℓf : ∀ p, ℓ.toFun p = vecDot ξ p := fun p ↦
    H1Function.affineOnIsSobolevRegularDomain_apply _ _ p
  have haξ : MemVectorL2 (cube c (n - 1)) fun p ↦ matVecMul (a p) ξ :=
    compare_memVectorL2_flux haK (memLp_const ξ)
  obtain ⟨z0, hz0⟩ := compare_exists_dirichlet hdom hne haK haξ
  set v : H1Function (cube c (n - 1)) := ℓ + z0.toH1Function with hv
  have hvg : ∀ p, v.grad p = ξ + z0.toH1Function.grad p := fun p ↦
    show ℓ.grad p + z0.toH1Function.grad p = _ by rw [hℓg]
  have hvf : ∀ p, v.toFun p = vecDot ξ p + z0.toH1Function.toFun p := fun p ↦
    show ℓ.toFun p + z0.toH1Function.toFun p = _ by rw [hℓf]
  have hzero : ∀ φ : H10Function (cube c (n - 1)),
      ∫ p in cube c (n - 1), vecDot ((0 : Vec d → Vec d) p) (φ.toH1Function.grad p) = 0 :=
    fun φ ↦ integral_eq_zero_of_ae (.of_forall fun p ↦ by simp [vecDot])
  have hvsol : IsDivFormWeakSolutionOn a (cube c (n - 1)) v 0 := fun φ ↦ by
    have hsum : ∀ p, vecDot (matVecMul (a p) (v.grad p)) (φ.toH1Function.grad p) =
        vecDot (matVecMul (a p) ξ) (φ.toH1Function.grad p) +
          vecDot (matVecMul (a p) (z0.toH1Function.grad p)) (φ.toH1Function.grad p) := fun p ↦ by
      rw [hvg, show matVecMul (a p) (ξ + z0.toH1Function.grad p) =
        matVecMul (a p) ξ + matVecMul (a p) (z0.toH1Function.grad p) from Matrix.mulVec_add _ _ _]
      exact add_dotProduct _ _ _
    simp only [hsum]
    rw [integral_add (integrableOn_vecDot_of_memVectorL2 haξ φ.toH1Function.grad_memVectorL2)
      (integrableOn_vecDot_of_memVectorL2
        (compare_memVectorL2_flux haK z0.toH1Function.grad_memVectorL2)
        φ.toH1Function.grad_memVectorL2), hz0 φ, add_neg_cancel, hzero, neg_zero]
  have hven : ν * volumeAverage (cube c (n - 1)) (fun p ↦ vecNormSq (v.grad p)) ≤
      σ * (9 * vecNorm ξ ^ 2) := by
    have key := @compare_energy_affine_le d _ 1 (one_mem _) c (n - 1) a
    rw [compare_rotCube_one c (n - 1)] at key
    have hbc : ∃ w : H10Function (cube c (n - 1)), w.toH1Function.toFun
        =ᵐ[volume.restrict (cube c (n - 1))] fun p ↦ v.toFun p - vecDot ξ p :=
      ⟨z0, .of_forall fun p ↦ show z0.toH1Function.toFun p = v.toFun p - vecDot ξ p by
        rw [hvf]
        ring⟩
    have h := key haK hσ ξ v hvsol hbc (t := 1 / 16) (by norm_num)
    have h3 : 1 + 2 * homogErrorS (1 / 16) 1 c (n - 1) a σ ≤ 3 := by linarith only [hEK]
    have h4 := h.trans (mul_le_mul_of_nonneg_right h3
      (mul_nonneg (Real.sqrt_nonneg _) (vecNorm_nonneg ξ)))
    rw [compare_average_energy hasK, Real.sqrt_le_left (mul_nonneg (by norm_num)
      (mul_nonneg (Real.sqrt_nonneg _) (vecNorm_nonneg ξ)))] at h4
    refine h4.trans_eq ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hσ.le]
    ring
  refine ⟨z0, v, hvf, hvg, hvsol, hven, ?_⟩
  have hσℓ : IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (cube c (n - 1)) ℓ 0 :=
    fun φ ↦ by
      have h : ∀ p, vecDot (matVecMul (σ • (1 : Mat d)) (ℓ.grad p)) (φ.toH1Function.grad p) =
          vecDot (σ • ξ) (φ.toH1Function.grad p) := fun p ↦ by
        rw [hℓg, show matVecMul (σ • (1 : Mat d)) ξ = σ • ξ from matVecMul_scalarMatrix σ ξ]
      simp only [h]
      rw [hzero, neg_zero]
      exact IsSolenoidalOn.const_isSolenoidalOn_of_isSobolevRegularDomain
        hdom.isSobolevRegularDomain (by rw [hvol]; positivity) (σ • ξ) φ
  have h := HH c z (n - 1) n a ha ν hν has σ hσ s hs hs4 (by omega) (by omega) hKV v ℓ hvsol hσℓ
    ⟨z0, .of_forall fun p ↦ by
      change z0.toH1Function.toFun p = v.toFun p - ℓ.toFun p
      rw [hvf, hℓf]
      ring⟩
  have hdiff : (fun p ↦ v.toFun p - ℓ.toFun p) = z0.toH1Function.toFun := funext fun p ↦ by
    rw [hvf, hℓf]
    ring
  rw [hdiff] at h
  set E := homogErrorS (s / 8) 1 z n a σ with hEdef
  have hE0 : 0 ≤ E := homogErrorS_nonneg (by linarith) ..
  have h1 : Real.sqrt ν * Real.sqrt
        (volumeAverage (cube c (n - 1)) fun p ↦ vecNormSq (v.grad p)) ≤
      Real.sqrt σ * (3 * vecNorm ξ) := by
    rw [← Real.sqrt_mul hν.le, Real.sqrt_le_left (mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num) (vecNorm_nonneg ξ))), mul_pow, Real.sq_sqrt hσ.le]
    refine hven.trans_eq ?_
    ring
  have h2 : (3 : ℝ) ^ (-(n - 1)) * normalizedL2On (cube c (n - 1)) z0.toH1Function.toFun ≤
      CH * (3 * vecNorm ξ) := by
    refine h.trans ((mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg hCH.le hE0)
      (inv_nonneg.2 (Real.sqrt_nonneg _)))).trans ?_)
    have : Real.sqrt σ ≠ 0 := (Real.sqrt_pos.2 hσ).ne'
    have e : CH * E * (Real.sqrt σ)⁻¹ * (Real.sqrt σ * (3 * vecNorm ξ)) =
        CH * (3 * vecNorm ξ) * E := by
      field_simp
    rw [e]
    exact mul_le_of_le_one_right (mul_nonneg hCH.le (mul_nonneg zero_le_three
      (vecNorm_nonneg ξ))) hE
  have h3 : normalizedL2On (cube c (n - 1)) z0.toH1Function.toFun ≤
      CH * (3 : ℝ) ^ n * vecNorm ξ := by
    rw [zpow_neg, (compare_three_zpow n).1, inv_mul_le_iff₀ (by positivity)] at h2
    refine h2.trans_eq ?_
    ring
  have h4 := pow_le_pow_left₀ (normalizedL2On_nonneg _ _) h3 2
  rw [normalizedL2On, Real.sq_sqrt (compare_average_nonneg fun _ ↦ sq_nonneg _)] at h4
  refine h4.trans ?_
  have : 0 ≤ 8 * CH ^ 2 * ((3 : ℝ) ^ n) ^ 2 * vecNorm ξ ^ 2 := by positivity
  linear_combination this

/-- The mean of `u - ℓ_ξ` on `K`, through the flush subcube `K'`. -/
private theorem exists_face_mean (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ Cf CH : ℝ, 0 ≤ Cf ∧ 0 < CH ∧ ∀ (z : Vec d) (m n : ℤ), n + 1 ≤ m →
      z ∈ openCubeSet (originCube d m) →
      ∀ a : CoeffField d, IsUniformlyElliptic (cube z n) a →
      ∀ ν : ℝ, 0 < ν → (∀ᵐ p ∂volume.restrict (cube z n), symmPart (a p) = ν • (1 : Mat d)) →
      ∀ σ : ℝ, 0 < σ → ∀ s : ℝ, 0 < s → s ≤ 1 / 4 →
      ∀ (ξ : Vec d) (u : H1Function (openCubeSet (originCube d m))),
        IsDivFormWeakSolutionOn a (openCubeSet (originCube d m)) u 0 →
        ∀ wD : H10Function (openCubeSet (originCube d m)),
        (∀ p, u.toFun p = vecDot ξ p + wD.toH1Function.toFun p) →
        (∀ p, u.grad p = ξ + wD.toH1Function.grad p) →
      ∀ (i : Fin d) (τ : ℝ), (τ = 1 ∨ τ = -1) → wellPlacedHalfGap m (n - 1) < τ * z i →
        |volumeAverage (cube (wellPlacedCentre z m (n - 1)) (n - 1))
            (fun p ↦ u.toFun p - vecDot ξ p)| ≤
          Cf * (Real.sqrt (volumeAverage (truncatedWindow z m n)
                (fun p ↦ (u.toFun p - volumeAverage (truncatedWindow z m n) u.toFun) ^ 2)) +
            (3 : ℝ) ^ n * (d * vecNorm ξ) +
            CH * homogErrorS (s / 8) 1 z n a σ * (Real.sqrt σ)⁻¹ *
              Real.sqrt (ν * volumeAverage (cube (flushSubCentre z m (n - 3) i τ) (n - 3))
                (fun p ↦ vecNormSq (u.grad p))) * ((3 : ℝ) ^ n / 27)) := by
  obtain ⟨CH, hCH, HH⟩ := exists_compare_harmonic_le d hd
  obtain ⟨Cf, hCf, Hf⟩ := exists_scalarControl_flushCube_harmonicResidue d
  refine ⟨Cf, CH, hCf, hCH, fun z m n hnm hz a ha ν hν has σ hσ s hs hs4 ξ u hu wD hwD hwDg
    i τ hτ hover ↦ ?_⟩
  have ht0 : (0 : ℝ) < (3 : ℝ) ^ n := zpow_pos three_pos _
  obtain ⟨h31, -, h33, -⟩ := compare_three_zpow n
  have hn0 : n - 3 + 2 = n - 1 := by ring
  have hn3 : n - 3 + 3 = n := by ring
  obtain ⟨hKD, hKV, -, -, -⟩ := compare_wellPlaced hnm hz
  obtain ⟨hK'K, -, -⟩ := compare_flush hnm hz hτ hover
  set q := flushSubCentre z m (n - 3) i τ with hq
  set UN := truncatedWindow z m n with hUN
  set mean := volumeAverage UN u.toFun with hmean
  set O := volumeAverage UN fun p ↦ (u.toFun p - mean) ^ 2 with hO
  set Y := ν * volumeAverage (cube q (n - 3)) (fun p ↦ vecNormSq (u.grad p)) with hY
  set E := homogErrorS (s / 8) 1 z n a σ with hEdef
  have hE0 : 0 ≤ E := homogErrorS_nonneg (by linarith) ..
  set R : ℝ := CH * E * (Real.sqrt σ)⁻¹ * Real.sqrt Y * ((3 : ℝ) ^ n / 27) with hR
  have hDdom : IsOpenBoundedConvexDomain (openCubeSet (originCube d m)) :=
    isOpenBoundedConvexDomain_openCubeSet _
  set ℓD := H1Function.affineOnIsSobolevRegularDomain hDdom.isSobolevRegularDomain ξ with hℓD
  have hℓDg : ∀ p, ℓD.grad p = ξ :=
    H1Function.affineOnIsSobolevRegularDomain_grad hDdom.isSobolevRegularDomain ξ
  have hℓDf : ∀ p, ℓD.toFun p = vecDot ξ p := fun p ↦
    H1Function.affineOnIsSobolevRegularDomain_apply _ _ p
  have h := Hf (n := n - 3) (m := m) (z := z) (i := i) (σ := τ) (by omega) hz hτ
    (by rw [hn0]; exact hover) u ℓD
    ⟨wD, fun p ↦ by rw [hℓDf]; exact hwD p, fun p ↦ by rw [hℓDg]; exact hwDg p⟩ R ?_
  swap
  · -- the harmonic replacement on the flush cube
    have hK'D : cube q (n - 3) ⊆ openCubeSet (originCube d m) := hK'K.trans hKD
    have hK'V : cube q (n - 3) ⊆ cube z n := hK'K.trans hKV
    have hset : translateSet q (openCubeSet (originCube d (n - 3))) = cube q (n - 3) := by
      ext p
      rw [cube, mem_translateSet_iff_sub_mem, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
        neg_add_eq_sub]
    have himg : (fun y ↦ q + y) '' openCubeSet (originCube d (n - 3)) = cube q (n - 3) := rfl
    rw [← hq, himg]
    revert hset
    generalize translateSet q (openCubeSet (originCube d (n - 3))) = T
    rintro rfl h' rho hharm hh -
    have hopen := (compare_cube_domain q (n - 3)).1.isOpen
    have huK' := isDivFormWeakSolutionOn_restrict hopen hK'D hu
    have hσh : IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (cube q (n - 3)) h' 0 :=
      fun φ ↦ by
        have h : ∀ p, vecDot (matVecMul (σ • (1 : Mat d)) (h'.grad p)) (φ.toH1Function.grad p) =
            σ * vecDot (h'.grad p) (φ.toH1Function.grad p) := fun p ↦ by
          rw [show matVecMul (σ • (1 : Mat d)) (h'.grad p) = σ • h'.grad p from
            matVecMul_scalarMatrix σ _]
          exact smul_dotProduct σ _ _
        simp only [h]
        rw [integral_const_mul, hharm φ, mul_zero]
        refine (neg_eq_zero.2 (integral_eq_zero_of_ae (.of_forall fun p ↦ ?_))).symm
        simp [vecDot]
    have h := HH q z (n - 3) n a ha ν hν has σ hσ s hs hs4 (by omega) (by omega) hK'V
      (u.restrict hopen hK'D) h' huK' hσh
      ⟨-rho, .of_forall fun p ↦ by
        change (-1 : ℝ) * rho.toH1Function.toFun p = u.toFun p - h'.toFun p
        rw [hh]
        ring⟩
    rw [zpow_neg, h33, inv_mul_le_iff₀ (by positivity)] at h
    refine h.trans_eq ?_
    rw [hR, hY, Real.sqrt_mul hν.le, ← hEdef]
    change (3 : ℝ) ^ n / 27 * (CH * E * (Real.sqrt σ)⁻¹ * (Real.sqrt ν * Real.sqrt
      (volumeAverage (cube q (n - 3)) fun p ↦ vecNormSq (u.grad p)))) = _
    ring
  have h1 : (fun y ↦ wellPlacedCentre z m (n - 3 + 2) + y) ''
      openCubeSet (originCube d (n - 3 + 2)) = cube (wellPlacedCentre z m (n - 1)) (n - 1) := by
    rw [hn0]
    rfl
  have h2 : ((fun y' ↦ z + y') '' openCubeSet (originCube d (n - 3 + 3))) ∩
      openCubeSet (originCube d m) = UN := by
    rw [hn3]
    rfl
  have hf' : (fun y ↦ u.toFun y - ℓD.toFun y) = fun p ↦ u.toFun p - vecDot ξ p :=
    funext fun y ↦ by rw [hℓDf]
  rw [h1, h2, ← hmean, hf'] at h
  have hUNfin : volume UN ≠ ∞ :=
    measure_ne_top_of_subset Set.inter_subset_left (compare_cube_domain z n).2.2.1
  have hKUN : cube (wellPlacedCentre z m (n - 1)) (n - 1) ⊆ UN := Set.subset_inter hKV hKD
  have hUNpos : 0 < volume UN := by
    obtain ⟨hdom, hne, -⟩ := compare_cube_domain (wellPlacedCentre z m (n - 1)) (n - 1)
    exact lt_of_lt_of_le (hdom.isOpen.measure_pos volume hne) (measure_mono hKUN)
  have hUNfinite : IsFiniteMeasure (volume.restrict UN) := isFiniteMeasure_restrict.2 hUNfin
  have hDfin : IsFiniteMeasure (volume.restrict (openCubeSet (originCube d m))) :=
    isFiniteMeasure_restrict.2 (isBounded_openCubeSet _).measure_lt_top.ne
  have hosc : (eLpNorm (fun y ↦ u.toFun y - mean) 2 (normalizedVolumeMeasureOn UN)).toReal =
      Real.sqrt O := by
    have hmem : MemLp (fun y ↦ u.toFun y - mean) 2 (volume.restrict UN) :=
      (u.memL2.sub (memLp_const mean)).mono_measure
        (Measure.restrict_mono Set.inter_subset_right le_rfl)
    rw [← normalizedL2On_eq_toReal_eLpNorm_normalizedVolumeMeasureOn hUNpos hUNfin hmem]
    rfl
  have hgradn : ∀ i', (eLpNorm (fun y ↦ ℓD.grad y i') 2
      (normalizedVolumeMeasureOn UN)).toReal = |ξ i'| := fun i' ↦ by
    have : (fun y ↦ ℓD.grad y i') = fun _ ↦ ξ i' := funext fun y ↦ by rw [hℓDg]
    rw [this, ← normalizedL2On_eq_toReal_eLpNorm_normalizedVolumeMeasureOn hUNpos hUNfin
      (memLp_const _), normalizedL2On,
      compare_average_const (ENNReal.toReal_pos hUNpos.ne' hUNfin).ne', Real.sqrt_sq_eq_abs]
  rw [hosc] at h
  simp only [hgradn] at h
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl ?_) le_rfl) hCf)
  have hsum : ∑ i', |ξ i'| ≤ d * vecNorm ξ :=
    (Finset.sum_le_sum (g := fun _ ↦ vecNorm ξ) fun i' _ ↦ compare_abs_le_vecNorm ξ i').trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  refine mul_le_mul ?_ hsum (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) ht0.le
  rw [h33]
  linarith only [ht0]

/-- `‖f - v + ℓ‖²` on `K`, from the three pieces. -/
private theorem face_square_le {d : ℕ} {CH Cf CHm r t O G Z mK b Vm Vz W : ℝ}
    (hG : 0 ≤ G) (hZ : 0 ≤ Z) (hr : 0 ≤ r)
    (hsplit : W ≤ 3 * Vm + 3 * mK ^ 2 + 3 * Vz)
    (hVm : Vm ≤ 2 * (r * O) + 2 * (d * b * t) ^ 2)
    (hmK : |mK| ≤ Cf * (Real.sqrt O + t * (d * b) + CHm * t * Real.sqrt Z))
    (hVz : Vz ≤ 9 * CH ^ 2 * t ^ 2 * b ^ 2) (hO0 : 0 ≤ O) (hOG : O ≤ t ^ 2 * G)
    (hbG : b ^ 2 ≤ G) :
    W ≤ 3 * (2 * r + 2 * (d : ℝ) ^ 2 + 3 * Cf ^ 2 * (1 + (d : ℝ) ^ 2 + CHm ^ 2) +
      9 * CH ^ 2) * t ^ 2 * (G + Z) := by
  have htG : (d * b * t) ^ 2 ≤ (d : ℝ) ^ 2 * (t ^ 2 * G) := by
    have h := mul_le_mul_of_nonneg_left hbG (show (0 : ℝ) ≤ (d : ℝ) ^ 2 * t ^ 2 by positivity)
    linear_combination h
  have hrO : r * O ≤ r * (t ^ 2 * G) := mul_le_mul_of_nonneg_left hOG hr
  have hmKsq : mK ^ 2 ≤ 3 * Cf ^ 2 * (t ^ 2 * G + (d : ℝ) ^ 2 * (t ^ 2 * G) +
      CHm ^ 2 * (t ^ 2 * Z)) := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hmK 2
    rw [sq_abs, mul_pow] at h1
    have h2 : (Real.sqrt O + t * (d * b) + CHm * t * Real.sqrt Z) ^ 2 ≤
        3 * (O + (d * b * t) ^ 2 + CHm ^ 2 * (t ^ 2 * Z)) := by
      have h3 : Real.sqrt O ^ 2 = O := Real.sq_sqrt hO0
      have h4 : (CHm * t * Real.sqrt Z) ^ 2 = CHm ^ 2 * (t ^ 2 * Z) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hZ]
        ring
      rw [← h4]
      nlinarith only [h3, sq_nonneg (Real.sqrt O - t * (d * b)),
        sq_nonneg (Real.sqrt O - CHm * t * Real.sqrt Z),
        sq_nonneg (t * (d * b) - CHm * t * Real.sqrt Z)]
    refine h1.trans ((mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add hOG htG) le_rfl) zero_le_three)) (sq_nonneg _)).trans_eq ?_)
    ring
  have hVz' : Vz ≤ 9 * CH ^ 2 * (t ^ 2 * G) := hVz.trans (by
    have h := mul_le_mul_of_nonneg_left hbG (show (0 : ℝ) ≤ 9 * CH ^ 2 * t ^ 2 by positivity)
    linear_combination h)
  have htG0 : 0 ≤ t ^ 2 * G := mul_nonneg (sq_nonneg _) hG
  have htZ0 : 0 ≤ t ^ 2 * Z := mul_nonneg (sq_nonneg _) hZ
  have hextra : 0 ≤ 3 * (2 * r + 2 * (d : ℝ) ^ 2 + 3 * Cf ^ 2 * (1 + (d : ℝ) ^ 2) +
        9 * CH ^ 2) * (t ^ 2 * Z) + 9 * Cf ^ 2 * CHm ^ 2 * (t ^ 2 * G) :=
    add_nonneg (mul_nonneg (by positivity) htZ0) (mul_nonneg (by positivity) htG0)
  linear_combination hsplit + (3 : ℝ) * hVm + (3 : ℝ) * hmKsq + (3 : ℝ) * hVz' +
    (6 : ℝ) * hrO + (6 : ℝ) * htG + hextra

/-- The cube meets a face. -/
private theorem exists_face_boundary (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ A ε : ℝ, 0 < A ∧ 0 < ε ∧ ∀ (z : Vec d) (m n : ℤ), n + 1 ≤ m →
      z ∈ openCubeSet (originCube d m) →
      ∀ a : CoeffField d, IsUniformlyElliptic (cube z n) a →
      ∀ ν : ℝ, 0 < ν → (∀ᵐ p ∂volume.restrict (cube z n), symmPart (a p) = ν • (1 : Mat d)) →
      ∀ σ : ℝ, 0 < σ → ∀ s : ℝ, 0 < s → s ≤ 1 / 4 → homogErrorS (s / 8) 1 z n a σ ≤ ε →
      ∀ (ξ : Vec d) (u : H1Function (openCubeSet (originCube d m))),
        IsDivFormWeakSolutionOn a (openCubeSet (originCube d m)) u 0 →
        ∀ wD : H10Function (openCubeSet (originCube d m)),
        (∀ p, u.toFun p = vecDot ξ p + wD.toH1Function.toFun p) →
        (∀ p, u.grad p = ξ + wD.toH1Function.grad p) →
      ∀ (i : Fin d) (τ : ℝ), (τ = 1 ∨ τ = -1) → wellPlacedHalfGap m (n - 1) < τ * z i →
        ν * volumeAverage (truncatedWindow z m (n - 3)) (fun p ↦ vecNormSq (u.grad p)) ≤
          A * σ * (volumeAverage (truncatedWindow z m n)
                (fun p ↦ (u.toFun p - volumeAverage (truncatedWindow z m n) u.toFun) ^ 2) /
              ((3 : ℝ) ^ n) ^ 2 + vecNorm ξ ^ 2) := by
  obtain ⟨A, hA, HA⟩ := exists_caccioppoli_core d
  obtain ⟨CE, hCE, HE⟩ := exists_compare_error_sub d
  obtain ⟨CH, εv, hCH, hεv, Hv⟩ := exists_face_corrector d hd
  obtain ⟨Cf, CHm, hCf, hCHm, Hm⟩ := exists_face_mean d hd
  set r : ℝ := (3 : ℝ) ^ (5 * d) with hr
  have hr0 : 0 < r := by positivity
  set M : ℝ := 3 * (2 * r + 2 * (d : ℝ) ^ 2 + 3 * Cf ^ 2 * (1 + (d : ℝ) ^ 2 + CHm ^ 2) +
    9 * CH ^ 2) with hM
  have hM0 : 0 < M := by positivity
  set B : ℝ := A * M * 9 with hB
  have hB0 : 0 < B := mul_pos (mul_pos hA hM0) (by norm_num)
  set Y₀ : ℝ := 4 * B + 36 * r with hY₀
  have hY₀0 : 0 < Y₀ := by positivity
  set K₁ : ℝ := 2 * B * (1 + Y₀) + 18 * r with hK₁
  have hK₁0 : 0 < K₁ := by positivity
  set ε : ℝ := min (min 1 CE⁻¹) (min εv (1 / (4 * B + 1))) with hε
  have hε0 : 0 < ε := lt_min (lt_min one_pos (inv_pos.2 hCE)) (lt_min hεv (by positivity))
  refine ⟨K₁, ε, hK₁0, hε0, fun z m n hnm hz a ha ν hν has σ hσ s hs hs4 hE ξ u hu wD hwD hwDg
    i τ hτ hover ↦ ?_⟩
  set E := homogErrorS (s / 8) 1 z n a σ with hEdef
  have hE0 : 0 ≤ E := homogErrorS_nonneg (by linarith) ..
  have hE1 : E ≤ 1 := hE.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hECE : CE * E ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (hE.trans ((min_le_left _ _).trans (min_le_right _ _)))
      hCE.le
    rwa [mul_inv_cancel₀ hCE.ne'] at h
  have hEv : E ≤ εv := hE.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hEB : 2 * B * E ^ 2 ≤ 1 / 2 := by
    have h : E ≤ 1 / (4 * B + 1) := hE.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h
    have h2 : E ^ 2 ≤ E := by
      rw [sq]
      exact mul_le_of_le_one_right hE0 hE1
    have h3 := mul_le_mul_of_nonneg_left h2 hB0.le
    nlinarith only [h, h3, hE0]
  have ht0 : (0 : ℝ) < (3 : ℝ) ^ n := zpow_pos three_pos _
  obtain ⟨h31, -, h33, h35⟩ := compare_three_zpow n
  obtain ⟨hKD, hKV, hzc, hpatchz, -⟩ := compare_wellPlaced hnm hz
  obtain ⟨hK'K, hqc, hpatchq⟩ := compare_flush hnm hz hτ hover
  have hmean := Hm z m n hnm hz a ha ν hν has σ hσ s hs hs4 ξ u hu wD hwD hwDg i τ hτ hover
  set c := wellPlacedCentre z m (n - 1) with hc
  set q := flushSubCentre z m (n - 3) i τ with hq
  set UN := truncatedWindow z m n with hUN
  set mean := volumeAverage UN u.toFun with hmeandef
  set O := volumeAverage UN fun p ↦ (u.toFun p - mean) ^ 2 with hO
  have hO0 : 0 ≤ O := compare_average_nonneg fun _ ↦ sq_nonneg _
  set b := vecNorm ξ with hb
  have hb0 : 0 ≤ b := vecNorm_nonneg ξ
  set G := O / ((3 : ℝ) ^ n) ^ 2 + b ^ 2 with hG
  have hG0 : 0 ≤ G := add_nonneg (div_nonneg hO0 (sq_nonneg _)) (sq_nonneg _)
  have hOG : O ≤ ((3 : ℝ) ^ n) ^ 2 * G := by
    rw [hG, mul_add, mul_div_cancel₀ _ (pow_ne_zero 2 ht0.ne')]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hbG : b ^ 2 ≤ G := le_add_of_nonneg_left (div_nonneg hO0 (sq_nonneg _))
  obtain ⟨hdom, hne, hfin, hvol⟩ := compare_cube_domain c (n - 1)
  have haK : IsUniformlyElliptic (cube c (n - 1)) a := compare_isUniformlyElliptic_mono ha hKV
  have hasK := ae_restrict_of_ae_restrict_of_subset hKV has
  have hEK : homogErrorS (1 / 16) 1 c (n - 1) a σ ≤ 1 :=
    (HE c z (n - 1) n a ha σ hσ s hs hs4 (by omega) (by omega) hKV).trans hECE
  obtain ⟨z0, v, hvf, hvg, hvsol, hven, hz0⟩ :=
    Hv c z n a ha ν hν has σ hσ s hs hs4 hEv hKV hEK ξ
  -- the difference `w = u - v` on `K`
  set uK : H1Function (cube c (n - 1)) := u.restrict hdom.isOpen hKD with huK
  have huKsol : IsDivFormWeakSolutionOn a (cube c (n - 1)) uK 0 :=
    isDivFormWeakSolutionOn_restrict hdom.isOpen hKD hu
  set w : H1Function (cube c (n - 1)) := uK - v with hw
  have hwg : ∀ p, w.grad p = u.grad p - v.grad p := fun p ↦ by
    rw [hw, H1Function.sub_grad]
    rfl
  have hwf : ∀ p, w.toFun p = wD.toH1Function.toFun p - z0.toH1Function.toFun p := fun p ↦ by
    rw [hw, H1Function.sub_toFun]
    change u.toFun p - v.toFun p = _
    rw [hvf, hwD]
    ring
  have hflux : ∀ F : H1Function (cube c (n - 1)),
      MemVectorL2 (cube c (n - 1)) fun p ↦ matVecMul (a p) (F.grad p) := fun F ↦
    compare_memVectorL2_flux haK F.grad_memVectorL2
  have hwsol : IsDivFormWeakSolutionOn a (cube c (n - 1)) w 0 := fun φ ↦ by
    have hsum : ∀ p, vecDot (matVecMul (a p) (w.grad p)) (φ.toH1Function.grad p) =
        vecDot (matVecMul (a p) (uK.grad p)) (φ.toH1Function.grad p) -
          vecDot (matVecMul (a p) (v.grad p)) (φ.toH1Function.grad p) := fun p ↦ by
      rw [hwg, show matVecMul (a p) (u.grad p - v.grad p) =
        matVecMul (a p) (u.grad p) - matVecMul (a p) (v.grad p) from Matrix.mulVec_sub _ _ _]
      exact sub_dotProduct _ _ _
    simp only [hsum]
    rw [integral_sub
      (integrableOn_vecDot_of_memVectorL2 (hflux _) φ.toH1Function.grad_memVectorL2)
      (integrableOn_vecDot_of_memVectorL2 (hflux _) φ.toH1Function.grad_memVectorL2),
      huKsol φ, hvsol φ, sub_self]
    refine (neg_eq_zero.2 (integral_eq_zero_of_ae (.of_forall fun p ↦ ?_))).symm
    simp [vecDot]
  have htrace : ∀ p' : Vec d, cube p' (n - 2) ∩ openCubeSet (originCube d m) ⊆ cube c (n - 1) →
      LocalizedZeroTraceFunctionOn (cube c (n - 1)) (cube p' (n - 2)) w.toFun := fun p' hp' ↦ by
    have h1 := localizedZeroTraceFunctionOn_of_memH10_of_inter_subset hdom.isOpen hKD hp' wD
    have h2 := localizedZeroTraceFunctionOn_neg
      (localizedZeroTraceFunctionOn_of_h10_any (V := cube p' (n - 2)) z0)
    have h := localizedZeroTraceFunctionOn_add h1 h2
    rwa [show w.toFun = fun p ↦ wD.toH1Function.toFun p + -z0.toH1Function.toFun p from
      funext fun p ↦ by rw [hwf, sub_eq_add_neg]]
  -- `‖w‖²` on `K`
  set Y := ν * volumeAverage (cube q (n - 3)) (fun p ↦ vecNormSq (u.grad p)) with hY
  have hY0 : 0 ≤ Y := mul_nonneg hν.le (compare_average_nonneg fun _ ↦ vecNormSq_nonneg _)
  set Z := E ^ 2 * (σ⁻¹ * Y) with hZ
  have hZ0 : 0 ≤ Z := mul_nonneg (sq_nonneg _) (mul_nonneg (inv_nonneg.2 hσ.le) hY0)
  have hKfin : IsFiniteMeasure (volume.restrict (cube c (n - 1))) :=
    isFiniteMeasure_restrict.2 hfin
  have hKpos : (volume (cube c (n - 1))).toReal ≠ 0 := by rw [hvol]; positivity
  have hKUN : cube c (n - 1) ⊆ UN := Set.subset_inter hKV hKD
  have hUNfin : volume UN ≠ ∞ :=
    measure_ne_top_of_subset Set.inter_subset_left (compare_cube_domain z n).2.2.1
  set f : Vec d → ℝ := fun p ↦ u.toFun p - vecDot ξ p with hf
  have hfw : f = wD.toH1Function.toFun := funext fun p ↦ by
    change u.toFun p - vecDot ξ p = _
    rw [hwD]
    ring
  have hfK : MemLp f 2 (volume.restrict (cube c (n - 1))) := by
    rw [hfw]
    exact wD.toH1Function.memL2.mono_measure (Measure.restrict_mono hKD le_rfl)
  have hOint : IntegrableOn (fun p ↦ (u.toFun p - mean) ^ 2) UN := by
    have : IsFiniteMeasure (volume.restrict (openCubeSet (originCube d m))) :=
      isFiniteMeasure_restrict.2 (isBounded_openCubeSet _).measure_lt_top.ne
    exact ((u.memL2.sub (memLp_const mean)).integrable_sq).mono_measure
      (Measure.restrict_mono Set.inter_subset_right le_rfl)
  have hUNvol := volume_toReal_truncatedWindow_bounds (m := m) (k := n) z hz (by omega)
  have hKvol : ((3 : ℝ) ^ (n - 1)) ^ d ≤ (volume (cube c (n - 1))).toReal := le_of_eq hvol.symm
  have hOK : volumeAverage (cube c (n - 1)) (fun p ↦ (u.toFun p - mean) ^ 2) ≤ r * O :=
    compare_volumeAverage_le hKUN hKvol (pow_pos (zpow_pos three_pos _) d) hUNvol.2
      (compare_pow_ratio ht0.le (by rw [h31]; linarith only [ht0])) hr0.le
      (fun _ ↦ sq_nonneg _) hOint hUNfin
  have hdev : volumeAverage (cube c (n - 1)) (fun p ↦ (f p - volumeAverage (cube c (n - 1)) f) ^ 2)
      ≤ 2 * (r * O) + 2 * (d * b * (3 : ℝ) ^ n) ^ 2 := by
    refine (compare_average_sq_sub_le hKpos hfin hfK (mean - vecDot ξ c)).trans ?_
    have hdot : ∀ p ∈ cube c (n - 1), (vecDot ξ p - vecDot ξ c) ^ 2 ≤
        (d * b * (3 : ℝ) ^ n) ^ 2 := fun p hp ↦ by
      have h1 : vecDot ξ p - vecDot ξ c = ∑ j, ξ j * (p j - c j) := by
        simp only [vecDot, mul_sub, Finset.sum_sub_distrib]
      rw [h1]
      refine sq_le_sq.2 ?_
      rw [abs_of_nonneg (show (0 : ℝ) ≤ d * b * (3 : ℝ) ^ n by positivity)]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ ↦ b * (3 : ℝ) ^ n) fun j _ ↦ ?_).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc])
      rw [abs_mul]
      refine mul_le_mul (compare_abs_le_vecNorm ξ j) ?_ (abs_nonneg _) hb0
      have h2 := compare_mem_cube.1 hp j
      rw [h31] at h2
      exact h2.le.trans (by linarith only [ht0])
    have hOKint : Integrable (fun p ↦ (u.toFun p - mean) ^ 2) (volume.restrict (cube c (n - 1))) :=
      hOint.mono_set hKUN
    have hi : ∫ p in cube c (n - 1), (f p - (mean - vecDot ξ c)) ^ 2 ≤
        ∫ p in cube c (n - 1),
          (2 * (u.toFun p - mean) ^ 2 + 2 * (d * b * (3 : ℝ) ^ n) ^ 2) := by
      refine setIntegral_mono_on (hfK.sub (memLp_const _)).integrable_sq
        ((hOKint.const_mul 2).add (integrable_const _)) hdom.isOpen.measurableSet fun p hp ↦ ?_
      have h1 : f p - (mean - vecDot ξ c) =
          (u.toFun p - mean) - (vecDot ξ p - vecDot ξ c) := by
        rw [hf]
        ring
      rw [h1]
      nlinarith only [hdot p hp, sq_nonneg (u.toFun p - mean + (vecDot ξ p - vecDot ξ c))]
    rw [integral_add (hOKint.const_mul 2) (integrable_const _), integral_const_mul,
      setIntegral_const, measureReal_def, smul_eq_mul] at hi
    have h2 := mul_le_mul_of_nonneg_left hi (inv_nonneg.2
      (ENNReal.toReal_nonneg (a := volume (cube c (n - 1)))))
    rw [mul_add, inv_mul_cancel_left₀ hKpos] at h2
    refine h2.trans (add_le_add ?_ le_rfl)
    have h3 := mul_le_mul_of_nonneg_left hOK (zero_le_two (α := ℝ))
    unfold volumeAverage at h3
    linear_combination h3
  have hsplit : volumeAverage (cube c (n - 1)) (fun p ↦ w.toFun p ^ 2) ≤
      3 * volumeAverage (cube c (n - 1)) (fun p ↦ (f p - volumeAverage (cube c (n - 1)) f) ^ 2) +
        3 * volumeAverage (cube c (n - 1)) f ^ 2 +
        3 * volumeAverage (cube c (n - 1)) (fun p ↦ z0.toH1Function.toFun p ^ 2) := by
    have h := compare_average_sq_three_le (g := fun p ↦ -z0.toH1Function.toFun p) hKpos hfin
      (hfK.sub (memLp_const (volumeAverage (cube c (n - 1)) f))) z0.toH1Function.memL2.neg w.memL2
      (volumeAverage (cube c (n - 1)) f) fun p ↦ by
        rw [hwf, hfw]
        simp only [Pi.sub_apply]
        ring
    simp only [neg_sq, Pi.sub_apply] at h
    exact h
  have hmK : |volumeAverage (cube c (n - 1)) f| ≤
      Cf * (Real.sqrt O + (3 : ℝ) ^ n * (d * b) + CHm / 27 * (3 : ℝ) ^ n * Real.sqrt Z) := by
    refine hmean.trans_eq ?_
    have h1 : Real.sqrt Z = E * ((Real.sqrt σ)⁻¹ * Real.sqrt Y) := by
      rw [hZ, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hE0, Real.sqrt_mul (inv_nonneg.2 hσ.le),
        Real.sqrt_inv]
    rw [h1]
    ring
  have hW : volumeAverage (cube c (n - 1)) (fun p ↦ w.toFun p ^ 2) ≤
      M * ((3 : ℝ) ^ n) ^ 2 * (G + Z) := by
    refine (face_square_le (CHm := CHm / 27) hG0 hZ0 hr0.le hsplit hdev hmK hz0 hO0 hOG
      hbG).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      (add_nonneg hG0 hZ0))
    rw [hM]
    have h1 : (CHm / 27) ^ 2 ≤ CHm ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hCHm]) 2
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 9 * Cf ^ 2 by positivity)
    linear_combination h2
  -- Caccioppoli on the two cores
  have hcore : ∀ q' : Vec d, q' - c ∈ openCubeSet (originCube d (n - 1)) →
      cube q' (n - 2) ∩ openCubeSet (originCube d m) ⊆ cube c (n - 1) →
      ν * volumeAverage (cube c (n - 1) ∩ cube q' (n - 3)) (fun p ↦ vecNormSq (w.grad p)) ≤
        B * (σ * G) + B * E ^ 2 * Y := by
    intro q' hq' hp'
    refine (HA c q' n a haK ν hasK σ hσ hEK hq' w hwsol (htrace q' hp')).trans ?_
    refine (mul_le_mul_of_nonneg_left hW (by positivity)).trans_eq ?_
    have h1 : (3 : ℝ) ^ n ≠ 0 := ht0.ne'
    have h2 : σ ≠ 0 := hσ.ne'
    rw [hB, hZ]
    field_simp
  have hsplitu : ∀ S : Set (Vec d), S ⊆ cube c (n - 1) → ∀ vS : ℝ, vS ≤ (volume S).toReal →
      0 < vS → ((3 : ℝ) ^ (n - 1)) ^ d ≤ r * vS →
      ν * volumeAverage S (fun p ↦ vecNormSq (u.grad p)) ≤
        2 * (ν * volumeAverage S (fun p ↦ vecNormSq (w.grad p))) + 18 * r * (σ * b ^ 2) := by
    intro S hSK vS hS hvS hr'
    have hres : volume.restrict S ≤ volume.restrict (cube c (n - 1)) :=
      Measure.restrict_mono hSK le_rfl
    have h1 := compare_average_vecNormSq_add_le (S := S) (F := w.grad) (G := v.grad) (H := u.grad)
      (w.grad_memVectorL2.mono_measure hres) (v.grad_memVectorL2.mono_measure hres)
      (fun p ↦ by rw [hwg, sub_add_cancel]) (uK.grad_memVectorL2.mono_measure hres)
    have h2 : volumeAverage S (fun p ↦ vecNormSq (v.grad p)) ≤
        r * volumeAverage (cube c (n - 1)) (fun p ↦ vecNormSq (v.grad p)) :=
      compare_volumeAverage_le hSK hS hvS (le_of_eq hvol) hr' hr0.le
        (fun _ ↦ vecNormSq_nonneg _) (compare_integrable_vecNormSq v.grad_memVectorL2) hfin
    have h3 := mul_le_mul_of_nonneg_left h1 hν.le
    have h4 := mul_le_mul_of_nonneg_left h2 (mul_nonneg zero_le_two hν.le)
    have h5 := mul_le_mul_of_nonneg_left hven (show (0 : ℝ) ≤ 2 * r by positivity)
    linear_combination h3 + h4 + h5
  have hYbound : Y ≤ Y₀ * (σ * G) := by
    have hvol' := (compare_cube_domain q (n - 3)).2.2.2
    have h1 := hsplitu (cube q (n - 3)) hK'K _ (le_of_eq hvol'.symm)
      (pow_pos (zpow_pos three_pos _) d)
      (compare_pow_ratio (zpow_nonneg three_pos.le _) (by rw [h31, h33]; linarith only [ht0]))
    have h2 := hcore q hqc hpatchq
    rw [Set.inter_eq_right.2 hK'K] at h2
    rw [← hY] at h1
    have h3 : 2 * B * E ^ 2 * Y ≤ 1 / 2 * Y := mul_le_mul_of_nonneg_right hEB hY0
    have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbG hσ.le)
      (show (0 : ℝ) ≤ 18 * r by positivity)
    rw [hY₀]
    linear_combination (2 : ℝ) * h1 + (4 : ℝ) * h2 + (2 : ℝ) * h3 + (2 : ℝ) * h4
  have hmono : cube z (n - 3) ⊆ cube z (n - 2) := compare_cube_mono z (by omega)
  have hU3K : truncatedWindow z m (n - 3) ⊆ cube c (n - 1) := fun p hp ↦
    hpatchz ⟨hmono hp.1, hp.2⟩
  have hU3 : cube c (n - 1) ∩ cube z (n - 3) = truncatedWindow z m (n - 3) :=
    Set.Subset.antisymm (fun p hp ↦ ⟨hp.2, hKD hp.1⟩) fun p hp ↦ ⟨hU3K hp, hp.1⟩
  have hU3vol := (volume_toReal_truncatedWindow_bounds (m := m) (k := n - 3) z hz (by omega)).1
  rw [show n - 3 - 2 = n - 5 by ring] at hU3vol
  have h1 := hsplitu _ hU3K _ hU3vol (pow_pos (zpow_pos three_pos _) d)
    (compare_pow_ratio (zpow_nonneg three_pos.le _) (by rw [h31, h35]; linarith only [ht0]))
  have h2 := hcore z hzc hpatchz
  rw [hU3] at h2
  have h3 : B * E ^ 2 * Y ≤ B * (Y₀ * (σ * G)) :=
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hB0.le (pow_le_one₀ hE0 hE1)) hY0).trans
      (mul_le_mul_of_nonneg_left hYbound hB0.le)
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbG hσ.le)
    (show (0 : ℝ) ≤ 18 * r by positivity)
  rw [hK₁]
  linear_combination h1 + (2 : ℝ) * h2 + (2 : ℝ) * h3 + h4

/-- **`l.pre.compare` (b)**, the energy bound, on `D = □_m`. -/
theorem exists_compare_face_energy (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ (z : Vec d) (m n : ℤ), n + 1 ≤ m →
      z ∈ openCubeSet (originCube d m) →
      ∀ a : CoeffField d, IsUniformlyElliptic (cube z n) a →
      ∀ ν : ℝ, 0 < ν → (∀ᵐ p ∂volume.restrict (cube z n), symmPart (a p) = ν • (1 : Mat d)) →
      ∀ σ : ℝ, 0 < σ → ∀ s : ℝ, 0 < s → s ≤ 1 / 4 → homogErrorS (s / 8) 1 z n a σ ≤ ε →
      ∀ (ξ : Vec d) (u : H1Function (openCubeSet (originCube d m))),
        IsDivFormWeakSolutionOn a (openCubeSet (originCube d m)) u 0 →
        ∀ wD : H10Function (openCubeSet (originCube d m)),
        (∀ p, u.toFun p = vecDot ξ p + wD.toH1Function.toFun p) →
        (∀ p, u.grad p = ξ + wD.toH1Function.grad p) →
        (Real.sqrt σ)⁻¹ * (Real.sqrt ν * Real.sqrt
            (volumeAverage (truncatedWindow z m (n - 3)) fun p ↦ vecNormSq (u.grad p))) ≤
          C * ((3 : ℝ) ^ (-n) * normalizedL2On (truncatedWindow z m n)
              (fun p ↦ u.toFun p - volumeAverage (truncatedWindow z m n) u.toFun) +
            vecNorm ξ) := by
  obtain ⟨Ai, εi, hAi, hεi, Hi⟩ := exists_face_interior d
  obtain ⟨Ab, εb, hAb, hεb, Hb⟩ := exists_face_boundary d hd
  refine ⟨Real.sqrt (Ai + Ab), min εi εb, Real.sqrt_pos.2 (add_pos hAi hAb), lt_min hεi hεb,
    fun z m n hnm hz a ha ν hν has σ hσ s hs hs4 hE ξ u hu wD hwD hwDg ↦ ?_⟩
  have ht0 : (0 : ℝ) < (3 : ℝ) ^ n := zpow_pos three_pos _
  set mean := volumeAverage (truncatedWindow z m n) u.toFun with hmean
  set O := volumeAverage (truncatedWindow z m n) fun p ↦ (u.toFun p - mean) ^ 2 with hO
  have hO0 : 0 ≤ O := compare_average_nonneg fun _ ↦ sq_nonneg _
  have hb0 : 0 ≤ vecNorm ξ := vecNorm_nonneg ξ
  set G := O / ((3 : ℝ) ^ n) ^ 2 + vecNorm ξ ^ 2 with hG
  have hG0 : 0 ≤ G := add_nonneg (div_nonneg hO0 (sq_nonneg _)) (sq_nonneg _)
  have hX : ν * volumeAverage (truncatedWindow z m (n - 3)) (fun p ↦ vecNormSq (u.grad p)) ≤
      (Ai + Ab) * (σ * G) := by
    by_cases hface : ∀ i, |z i| ≤ wellPlacedHalfGap m (n - 1)
    · have h := Hi z m n hnm hz a ha ν has σ hσ s hs hs4 (hE.trans (min_le_left _ _)) u hu
        hface mean
      rw [← hO] at h
      refine h.trans ?_
      have h1 : O / ((3 : ℝ) ^ n) ^ 2 ≤ G := le_add_of_nonneg_right (sq_nonneg _)
      calc Ai * σ * (O / ((3 : ℝ) ^ n) ^ 2) ≤ Ai * σ * G :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg hAi.le hσ.le)
        _ = Ai * (σ * G) := by ring
        _ ≤ (Ai + Ab) * (σ * G) := mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_right hAb.le) (mul_nonneg hσ.le hG0)
    · obtain ⟨i, hi⟩ := not_forall.1 hface
      rw [not_le] at hi
      obtain ⟨τ, hτ, hover⟩ : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧
          wellPlacedHalfGap m (n - 1) < τ * z i := by
        rcases lt_abs.1 hi with h | h
        · exact ⟨1, .inl rfl, by rwa [one_mul]⟩
        · exact ⟨-1, .inr rfl, by rwa [neg_one_mul]⟩
      have h := Hb z m n hnm hz a ha ν hν has σ hσ s hs hs4 (hE.trans (min_le_right _ _)) ξ u hu
        wD hwD hwDg i τ hτ hover
      rw [← hmean, ← hO, ← hG] at h
      refine h.trans ?_
      calc Ab * σ * G = Ab * (σ * G) := by ring
        _ ≤ (Ai + Ab) * (σ * G) := mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_left hAi.le) (mul_nonneg hσ.le hG0)
  have h1 := Real.sqrt_le_sqrt hX
  rw [Real.sqrt_mul hν.le, Real.sqrt_mul (add_pos hAi hAb).le, Real.sqrt_mul hσ.le] at h1
  have h2 : Real.sqrt G ≤ (3 : ℝ) ^ (-n) *
      normalizedL2On (truncatedWindow z m n) (fun p ↦ u.toFun p - mean) + vecNorm ξ := by
    have h3 : (3 : ℝ) ^ (-n) *
        normalizedL2On (truncatedWindow z m n) (fun p ↦ u.toFun p - mean) =
        Real.sqrt O / (3 : ℝ) ^ n := by
      rw [zpow_neg, inv_mul_eq_div]
      rfl
    rw [h3, Real.sqrt_le_left (add_nonneg (div_nonneg (Real.sqrt_nonneg _) ht0.le) hb0),
      add_sq, div_pow, Real.sq_sqrt hO0, hG]
    have : 0 ≤ 2 * (Real.sqrt O / (3 : ℝ) ^ n) * vecNorm ξ :=
      mul_nonneg (mul_nonneg zero_le_two (div_nonneg (Real.sqrt_nonneg _) ht0.le)) hb0
    linarith only [this]
  rw [inv_mul_le_iff₀ (Real.sqrt_pos.2 hσ)]
  refine h1.trans ?_
  calc Real.sqrt (Ai + Ab) * (Real.sqrt σ * Real.sqrt G)
      = Real.sqrt σ * (Real.sqrt (Ai + Ab) * Real.sqrt G) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

end AnomalousScaling
