module

public import AnomalousScaling.Prelim.Defs.Error
public import Algsuperdiff.Section4.Support.AffineExcess
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.Section4.Provider.ExcessDecay.BoundaryLaneWindows
import AnomalousScaling.Prelim.Compare.FaceEnergy
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.FaceTools
import Algsuperdiff.Section4.Provider.ExcessDecay.BoundaryCoveringTrace
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepBoundaryCompose
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepBoundaryHonest
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepDatumZeroTrace
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepPartialReflection
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepSchauderComposeBoundary
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepWindows
import Algsuperdiff.Section4.Provider.ExcessDecay.QuasiMonotone
import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderBoundaryOneStep

/-!
# Excess decay at a face

`l.pre.compare`(b), first display (`05:399`), in coordinates centred at `D = □_m`. On the
well-placed cube `P` of scale `n - 4`, with `U_{n-5} ⊆ P ⊆ U_{n-3}`, let `v` be harmonic with the
boundary values of `u`. The odd reflection of `v - ℓ_ξ` through the faces of `D` is a harmonic
competitor for the one-step boundary excess decay of `u - ℓ_ξ`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section4.Provider.Schauder Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open scoped ENNReal Pointwise

namespace AnomalousScaling

variable {d : ℕ}

/-- The harmonic competitor: odd about the faces met, and `u - ℓ_ξ - V = u - v` on `U_{n-5}`,
where `v` is harmonic on the well-placed cube with the boundary values of `u`. -/
private theorem exists_face_competitor (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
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
      ∃ V : Vec d → ℝ,
        MemLp V 2 (volume.restrict (reflectedWindow z m (n - 5))) ∧
        (∀ l : Fin d, MeetsUpperFace z m (n - 5) l → ∀ y ∈ reflectedWindow z m (n - 5),
          V (coordFaceReflection ((1 / 2 : ℝ) * (3 : ℝ) ^ m) l y) = -V y) ∧
        (∀ l : Fin d, MeetsLowerFace z m (n - 5) l → ∀ y ∈ reflectedWindow z m (n - 5),
          V (coordFaceReflection (-(1 / 2 : ℝ) * (3 : ℝ) ^ m) l y) = -V y) ∧
        InnerProductSpace.HarmonicOnNhd (V ∘ (toEuc.symm : EuclideanSpace ℝ (Fin d) → Vec d))
          ((toEuc : Vec d → EuclideanSpace ℝ (Fin d)) '' reflectedWindow z m (n - 5)) ∧
        (3 : ℝ) ^ (-n) * normalizedL2On (truncatedWindow z m (n - 5))
            (fun y ↦ (u.toFun y - affineEval 0 ξ y) - V y) ≤
          C * homogErrorS (s / 8) 1 z n a σ *
            ((3 : ℝ) ^ (-n) * normalizedL2On (truncatedWindow z m n)
                (fun p ↦ u.toFun p - volumeAverage (truncatedWindow z m n) u.toFun) +
              vecNorm ξ) := by
  obtain ⟨CH, hCH, HH⟩ := exists_compare_harmonic_le d hd
  obtain ⟨CF, εF, hCF, hεF, HF⟩ := exists_compare_face_energy d hd
  set r : ℝ := (3 : ℝ) ^ (5 * d) with hr
  have hr0 : 0 < r := by positivity
  refine ⟨r * CH * CF, εF, mul_pos (mul_pos hr0 hCH) hCF, hεF,
    fun z m n hnm hz a ha ν hν has σ hσ s hs hs4 hE ξ u hu wD hwD hwDg ↦ ?_⟩
  have hF := HF z m n hnm hz a ha ν hν has σ hσ s hs hs4 hE ξ u hu wD hwD hwDg
  set E := homogErrorS (s / 8) 1 z n a σ with hEdef
  have hE0 : 0 ≤ E := homogErrorS_nonneg (by linarith) ..
  have h3 : (3 : ℝ) ≠ 0 := three_ne_zero
  have ht0 : (0 : ℝ) < (3 : ℝ) ^ n := zpow_pos three_pos _
  have h34 : (3 : ℝ) ^ (n - 4) = (3 : ℝ) ^ n / 81 := by
    rw [zpow_sub₀ h3]
    norm_num
  have h37 : (3 : ℝ) ^ (n - 7) = (3 : ℝ) ^ n / 2187 := by
    rw [zpow_sub₀ h3]
    norm_num
  obtain ⟨-, -, h33, -⟩ := compare_three_zpow n
  -- the well-placed cube `P`
  obtain ⟨hPD, hP3, -, hU5P, -⟩ := compare_wellPlaced (n := n - 3) (m := m) (by omega) hz
  rw [show n - 3 - 1 = n - 4 by ring] at hPD hP3 hU5P
  rw [show n - 3 - 2 = n - 5 by ring] at hU5P
  set c := wellPlacedCentre z m (n - 4) with hc
  have hPV : cube c (n - 4) ⊆ cube z n := hP3.trans (compare_cube_mono z (by omega))
  have hP3' : cube c (n - 4) ⊆ truncatedWindow z m (n - 3) := Set.subset_inter hP3 hPD
  have hU5 : truncatedWindow z m (n - 5) ⊆ cube c (n - 4) := hU5P
  obtain ⟨hdom, hne, hfin, hvol⟩ := compare_cube_domain c (n - 4)
  have hPfin : IsFiniteMeasure (volumeMeasureOn (cube c (n - 4))) :=
    isFiniteMeasure_restrict.2 hfin
  set uP : H1Function (cube c (n - 4)) := u.restrict hdom.isOpen hPD with huP
  have huPsol : IsDivFormWeakSolutionOn a (cube c (n - 4)) uP 0 :=
    isDivFormWeakSolutionOn_restrict hdom.isOpen hPD hu
  obtain ⟨v, hvsol, wP, hvf, hvg⟩ := compare_exists_harmonic hσ uP
  -- `‖u - v‖` on `P`
  have hdiff : ∃ w : H10Function (cube c (n - 4)), w.toH1Function.toFun
      =ᵐ[volume.restrict (cube c (n - 4))] fun p ↦ uP.toFun p - v.toFun p :=
    ⟨-wP, .of_forall fun p ↦ by
      change (-1 : ℝ) * wP.toH1Function.toFun p = uP.toFun p - v.toFun p
      rw [hvf]
      ring⟩
  have hH := HH c z (n - 4) n a ha ν hν has σ hσ s hs hs4 (by omega) (by omega) hPV uP v huPsol
    hvsol hdiff
  set N := normalizedL2On (cube c (n - 4)) (fun p ↦ uP.toFun p - v.toFun p) with hN
  set X3 := (Real.sqrt σ)⁻¹ * (Real.sqrt ν * Real.sqrt
    (volumeAverage (truncatedWindow z m (n - 3)) fun p ↦ vecNormSq (u.grad p))) with hX3
  have hX30 : 0 ≤ X3 := mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hU3vol := (volume_toReal_truncatedWindow_bounds (m := m) (k := n - 3) z hz (by omega)).2
  have hU3fin : volume (truncatedWindow z m (n - 3)) ≠ ∞ :=
    measure_ne_top_of_subset Set.inter_subset_left (compare_cube_domain z (n - 3)).2.2.1
  have hgrad : volumeAverage (cube c (n - 4)) (fun p ↦ vecNormSq (u.grad p)) ≤
      r * volumeAverage (truncatedWindow z m (n - 3)) fun p ↦ vecNormSq (u.grad p) :=
    compare_volumeAverage_le hP3' (le_of_eq hvol.symm) (pow_pos (zpow_pos three_pos _) d) hU3vol
      (compare_pow_ratio (zpow_nonneg three_pos.le _) (by rw [h33, h34]; linarith only [ht0]))
      hr0.le (fun _ ↦ vecNormSq_nonneg _)
      (compare_integrable_vecNormSq (u.grad_memVectorL2.mono_measure
        (Measure.restrict_mono Set.inter_subset_right le_rfl))) hU3fin
  have hNle : (3 : ℝ) ^ (-n) * N ≤ CH * E * (Real.sqrt r * X3) := by
    have h1 : (3 : ℝ) ^ (-n) * N ≤ (3 : ℝ) ^ (-(n - 4)) * N :=
      mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by omega))
        (normalizedL2On_nonneg _ _)
    refine h1.trans (hH.trans ?_)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCH.le hE0)
    have h2 := Real.sqrt_le_sqrt hgrad
    rw [Real.sqrt_mul hr0.le] at h2
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
      (inv_nonneg.2 (Real.sqrt_nonneg _))).trans_eq ?_
    rw [hX3]
    ring
  -- the odd reflection of `f = v - ℓ_ξ`
  set ℓ := H1Function.affineOnIsSobolevRegularDomain hdom.isSobolevRegularDomain ξ with hℓ
  have hℓg : ∀ p, ℓ.grad p = ξ :=
    H1Function.affineOnIsSobolevRegularDomain_grad hdom.isSobolevRegularDomain ξ
  have hℓf : ∀ p, ℓ.toFun p = vecDot ξ p := fun p ↦
    H1Function.affineOnIsSobolevRegularDomain_apply _ _ p
  set f : H1Function (cube c (n - 4)) := v - ℓ with hf
  have hff : ∀ p, f.toFun p = v.toFun p - vecDot ξ p := fun p ↦ by
    rw [hf, H1Function.sub_toFun]
    change v.toFun p - ℓ.toFun p = _
    rw [hℓf]
  have hfg : ∀ p, f.grad p = v.grad p - ξ := fun p ↦ by
    rw [hf, H1Function.sub_grad]
    change v.grad p - ℓ.grad p = _
    rw [hℓg]
  have hfsol : IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube c (n - 4)) f 0 := fun φ ↦ by
    have hzero : ∫ p in cube c (n - 4), vecDot ((0 : Vec d → Vec d) p) (φ.toH1Function.grad p)
        = 0 := integral_eq_zero_of_ae (.of_forall fun p ↦ by simp [vecDot])
    have hv0 : ∫ p in cube c (n - 4), vecDot (v.grad p) (φ.toH1Function.grad p) = 0 := by
      have h := hvsol φ
      have e : ∀ p, vecDot (matVecMul (σ • (1 : Mat d)) (v.grad p)) (φ.toH1Function.grad p) =
          σ * vecDot (v.grad p) (φ.toH1Function.grad p) := fun p ↦ by
        rw [show matVecMul (σ • (1 : Mat d)) (v.grad p) = σ • v.grad p from
          matVecMul_scalarMatrix σ _]
        exact smul_dotProduct σ _ _
      simp only [e] at h
      rw [integral_const_mul, hzero, neg_zero] at h
      exact (mul_eq_zero.1 h).resolve_left hσ.ne'
    have hℓ0 : ∫ p in cube c (n - 4), vecDot ξ (φ.toH1Function.grad p) = 0 :=
      IsSolenoidalOn.const_isSolenoidalOn_of_isSobolevRegularDomain
        hdom.isSobolevRegularDomain (by rw [hvol]; positivity) ξ φ
    have e : ∀ p, vecDot (matVecMul (1 : Mat d) (f.grad p)) (φ.toH1Function.grad p) =
        vecDot (v.grad p) (φ.toH1Function.grad p) - vecDot ξ (φ.toH1Function.grad p) :=
      fun p ↦ by
        rw [show matVecMul (1 : Mat d) (f.grad p) = f.grad p from Matrix.one_mulVec _, hfg]
        exact sub_dotProduct _ _ _
    simp only [e]
    rw [integral_sub (integrableOn_vecDot_of_memVectorL2 v.grad_memVectorL2
        φ.toH1Function.grad_memVectorL2)
      (integrableOn_vecDot_of_memVectorL2 (memLp_const ξ) φ.toH1Function.grad_memVectorL2),
      hv0, hℓ0, hzero, sub_zero, neg_zero]
  have hU5open := isOpen_truncatedWindow z m (n - 5)
  set f5 : H1Function (truncatedWindow z m (n - 5)) := f.restrict hU5open hU5 with hf5
  have hf5harm : IsWeaklyHarmonicOn (truncatedWindow z m (n - 5)) f5 := fun φ ↦ by
    have h := isDivFormWeakSolutionOn_restrict hU5open hU5 hfsol φ
    have e : ∀ p, matVecMul (1 : Mat d) (f.grad p) = f.grad p := fun p ↦ Matrix.one_mulVec _
    change ∫ p in truncatedWindow z m (n - 5), vecDot (f.grad p) (φ.toH1Function.grad p) = 0
    refine (Eq.trans ?_ h).trans (neg_eq_zero.2 (integral_eq_zero_of_ae
      (.of_forall fun p ↦ by simp [vecDot])))
    exact integral_congr_ae (.of_forall fun p ↦ by
      change vecDot (f.grad p) _ = vecDot (matVecMul (1 : Mat d) (f.grad p)) _
      rw [e])
  have hrefl : reflectedWindow z m (n - 5) ∩ openCubeSet (originCube d m) ⊆
      truncatedWindow z m (n - 5) := (reflectedWindow_inter_openCubeSet z m (n - 5)).le
  have htr : LocalizedZeroTraceFunctionOn (truncatedWindow z m (n - 5))
      (reflectedWindow z m (n - 5)) f5.toFun := by
    have h1 := localizedZeroTraceFunctionOn_of_memH10_of_inter_subset hU5open
      (hU5.trans hPD) hrefl wD
    have h2 := localizedZeroTraceFunctionOn_of_memH10_of_inter_subset hU5open hU5
      ((Set.inter_subset_inter_right _ hPD).trans hrefl) wP
    refine localizedZeroTraceFunctionOn_congr (fun p ↦ ?_)
      (localizedZeroTraceFunctionOn_add h1 h2)
    change _ = f.toFun p
    rw [hff, hvf]
    change _ = u.toFun p + _ - _
    rw [hwD]
    ring
  obtain ⟨w, hwharm, hwf, hwodd⟩ :=
    exists_h1_oddReflection_reflectedWindow (by omega) f5 hf5harm htr
  obtain ⟨V, hVharm, hVmem, hVae⟩ :=
    exists_classicalCompetitor_reflectedWindow z m (n - 5) hwharm
  obtain ⟨hup, hlow⟩ := faceOdd_eqOn_reflectedWindow_of_ae (by omega) hVharm hVae
    (fun i hi ↦ (hwodd i).1 hi) fun i hi ↦ (hwodd i).2 hi
  refine ⟨V, hVmem.restrict _, hup, hlow, hVharm, ?_⟩
  -- on `U_{n-5}`, `u - ℓ_ξ - V = u - v`
  have hae : normalizedL2On (truncatedWindow z m (n - 5))
        (fun y ↦ (u.toFun y - affineEval 0 ξ y) - V y) =
      normalizedL2On (truncatedWindow z m (n - 5)) fun y ↦ uP.toFun y - v.toFun y := by
    unfold normalizedL2On volumeAverage
    refine congrArg (fun I ↦ Real.sqrt (_ * I)) (integral_congr_ae ?_)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (truncatedWindow_subset_reflectedWindow z m (n - 5)) hVae,
      ae_restrict_mem hU5open.measurableSet] with y hy hmem
    have h1 : V y = v.toFun y - vecDot ξ y := by
      rw [hy, hwf y hmem]
      exact hff y
    change ((u.toFun y - affineEval 0 ξ y) - V y) ^ 2 = (u.toFun y - v.toFun y) ^ 2
    rw [h1, affineEval]
    ring
  rw [hae]
  have hU5vol := (volume_toReal_truncatedWindow_bounds (m := m) (k := n - 5) z hz (by omega)).1
  rw [show n - 5 - 2 = n - 7 by ring] at hU5vol
  have hsq : normalizedL2On (truncatedWindow z m (n - 5)) (fun y ↦ uP.toFun y - v.toFun y) ≤
      Real.sqrt r * N := by
    rw [hN, normalizedL2On, normalizedL2On, ← Real.sqrt_mul hr0.le]
    refine Real.sqrt_le_sqrt (compare_volumeAverage_le hU5 hU5vol
      (pow_pos (zpow_pos three_pos _) d) (le_of_eq hvol)
      (compare_pow_ratio (zpow_nonneg three_pos.le _) (by rw [h34, h37]; linarith only [ht0]))
      hr0.le (fun _ ↦ sq_nonneg _) ?_ hfin)
    exact (uP.memL2.sub v.memL2).integrable_sq
  have hfinal : (3 : ℝ) ^ (-n) * normalizedL2On (truncatedWindow z m (n - 5))
      (fun y ↦ uP.toFun y - v.toFun y) ≤ r * CH * E * X3 := by
    refine (mul_le_mul_of_nonneg_left hsq (zpow_nonneg three_pos.le _)).trans ?_
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left hNle (Real.sqrt_nonneg _)).trans_eq ?_
    have h := Real.mul_self_sqrt hr0.le
    linear_combination (CH * E * X3) * h
  refine hfinal.trans ?_
  refine (mul_le_mul_of_nonneg_left hF
    (mul_nonneg (mul_nonneg hr0.le hCH.le) hE0)).trans_eq ?_
  ring

/-- `3^{-n} ‖u - (u)_{U_n}‖ ≤ 2 (E(u, U_n) + d |∇ℓ(u, U_n)|)`. -/
private theorem face_oscillation_le [NeZero d] {z : Vec d} {m n : ℤ} (hnm : n + 1 ≤ m)
    (hz : z ∈ openCubeSet (originCube d m)) (u : H1Function (openCubeSet (originCube d m)))
    {c : ℝ} {g : Vec d} (hmin : IsAffineMinimizer (truncatedWindow z m n) u.toFun c g) :
    (3 : ℝ) ^ (-n) * normalizedL2On (truncatedWindow z m n)
        (fun p ↦ u.toFun p - volumeAverage (truncatedWindow z m n) u.toFun) ≤
      2 * (affineExcess (truncatedWindow z m n) u.toFun + d * slopeMagnitude g) := by
  set W := truncatedWindow z m n with hW
  have ht0 : (0 : ℝ) < (3 : ℝ) ^ n := zpow_pos three_pos _
  have hvol := volume_toReal_truncatedWindow_bounds (m := m) (k := n) z hz (by omega)
  rw [← hW] at hvol
  have hV0 : 0 < (volume W).toReal := (pow_pos (zpow_pos three_pos _) d).trans_le hvol.1
  have hWD : W ⊆ openCubeSet (originCube d m) := Set.inter_subset_right
  have hWfin : volume W ≠ ∞ :=
    measure_ne_top_of_subset Set.inter_subset_left (compare_cube_domain z n).2.2.1
  have : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.2 hWfin
  have hD : IsOpenBoundedConvexDomain (openCubeSet (originCube d m)) :=
    isOpenBoundedConvexDomain_openCubeSet _
  have : IsFiniteMeasure (volumeMeasureOn (openCubeSet (originCube d m))) :=
    isFiniteMeasure_restrict.2 (isBounded_openCubeSet _).measure_lt_top.ne
  have humem : MemLp u.toFun 2 (volume.restrict W) :=
    u.memL2.mono_measure (Measure.restrict_mono hWD le_rfl)
  have hlin : MemLp (fun y ↦ vecDot g y) 2 (volume.restrict W) := by
    have h := (H1Function.affineOnIsSobolevRegularDomain hD.isSobolevRegularDomain g).memL2
    refine (h.mono_measure (Measure.restrict_mono hWD le_rfl)).ae_eq (.of_forall fun y ↦ ?_)
    exact H1Function.affineOnIsSobolevRegularDomain_apply _ _ y
  have haff : MemLp (fun y ↦ u.toFun y - affineEval c g y) 2 (volume.restrict W) := by
    have e : (fun y ↦ u.toFun y - affineEval c g y) = fun y ↦ (u.toFun y - c) - vecDot g y :=
      funext fun y ↦ by rw [affineEval]; ring
    rw [e]
    exact (humem.sub (memLp_const c)).sub hlin
  set R := affineExcessRaw W u.toFun with hR
  have hR0 : 0 ≤ R := affineExcessRaw_nonneg _ _
  have hRsq : volumeAverage W (fun y ↦ (u.toFun y - affineEval c g y) ^ 2) = R ^ 2 := by
    have h : affineDistOn W u.toFun c g = R := hmin
    rw [← h, affineDistOn, normalizedL2On,
      Real.sq_sqrt (compare_average_nonneg fun _ ↦ sq_nonneg _)]
  set B : ℝ := d * slopeMagnitude g * (3 : ℝ) ^ n with hB
  have hB0 : 0 ≤ B := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (slopeMagnitude_nonneg _)) ht0.le
  have hdot : ∀ p ∈ W, (vecDot g p - vecDot g z) ^ 2 ≤ B ^ 2 := fun p hp ↦ by
    have h1 : vecDot g p - vecDot g z = ∑ j, g j * (p j - z j) := by
      simp only [vecDot, mul_sub, Finset.sum_sub_distrib]
    rw [h1]
    refine sq_le_sq.2 ?_
    rw [abs_of_nonneg hB0]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ ↦ slopeMagnitude g * (3 : ℝ) ^ n) fun j _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hB, mul_assoc])
    rw [abs_mul]
    have hj : |g j| ≤ slopeMagnitude g := by
      refine Real.abs_le_sqrt ?_
      rw [sq]
      exact Finset.single_le_sum (f := fun i ↦ g i * g i) (fun _ _ ↦ mul_self_nonneg _)
        (Finset.mem_univ j)
    refine mul_le_mul hj ?_ (abs_nonneg _) (slopeMagnitude_nonneg _)
    have h2 := compare_mem_cube.1 hp.1 j
    exact h2.le.trans (by linarith only [ht0])
  have hsq : volumeAverage W (fun p ↦ (u.toFun p - volumeAverage W u.toFun) ^ 2) ≤
      2 * R ^ 2 + 2 * B ^ 2 := by
    refine (compare_average_sq_sub_le hV0.ne' hWfin humem (c + vecDot g z)).trans ?_
    have hi : ∫ p in W, (u.toFun p - (c + vecDot g z)) ^ 2 ≤
        ∫ p in W, (2 * (u.toFun p - affineEval c g p) ^ 2 + 2 * B ^ 2) := by
      refine setIntegral_mono_on (humem.sub (memLp_const _)).integrable_sq
        ((haff.integrable_sq.const_mul 2).add (integrable_const _))
        (isOpen_truncatedWindow z m n).measurableSet fun p hp ↦ ?_
      have h1 : u.toFun p - (c + vecDot g z) =
          (u.toFun p - affineEval c g p) + (vecDot g p - vecDot g z) := by
        rw [affineEval]
        ring
      rw [h1]
      nlinarith only [hdot p hp,
        sq_nonneg (u.toFun p - affineEval c g p - (vecDot g p - vecDot g z))]
    rw [integral_add (haff.integrable_sq.const_mul 2) (integrable_const _), integral_const_mul,
      setIntegral_const, measureReal_def, smul_eq_mul] at hi
    have h2 := mul_le_mul_of_nonneg_left hi (inv_nonneg.2 hV0.le)
    rw [mul_add, inv_mul_cancel_left₀ hV0.ne'] at h2
    refine h2.trans_eq ?_
    rw [← hRsq]
    unfold volumeAverage
    ring
  have hosc : normalizedL2On W (fun p ↦ u.toFun p - volumeAverage W u.toFun) ≤ 2 * (R + B) := by
    rw [normalizedL2On, Real.sqrt_le_left (mul_nonneg zero_le_two (add_nonneg hR0 hB0))]
    refine hsq.trans ?_
    nlinarith only [hR0, hB0, mul_nonneg hR0 hB0]
  have hRE : R ≤ (3 : ℝ) ^ n * affineExcess W u.toFun := by
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
    have h1 : (volume W).toReal ^ ((d : ℝ)⁻¹) ≤ (3 : ℝ) ^ n := by
      refine (Real.rpow_le_rpow hV0.le hvol.2 (by positivity)).trans_eq ?_
      exact Real.pow_rpow_inv_natCast ht0.le (NeZero.ne d)
    have h2 : R = (volume W).toReal ^ ((d : ℝ)⁻¹) * affineExcess W u.toFun := by
      rw [affineExcess, ← mul_assoc, ← Real.rpow_add hV0, add_neg_cancel, Real.rpow_zero,
        one_mul]
    exact h2.le.trans (mul_le_mul_of_nonneg_right h1 (affineExcess_nonneg _ _))
  rw [zpow_neg, inv_mul_le_iff₀ ht0]
  refine hosc.trans ?_
  rw [hB]
  linear_combination (2 : ℝ) * hRE

/-- **`l.pre.compare` (b)**, the excess decay, on `D = □_m`. -/
theorem exists_compare_face_decay (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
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
      ∀ k : ℕ, 6 ≤ k → ∀ (c : ℝ) (g : Vec d),
        IsAffineMinimizer (truncatedWindow z m n) u.toFun c g →
        affineExcess (truncatedWindow z m (n - k)) u.toFun ≤
          C * (3 : ℝ) ^ (-(k : ℝ)) * affineExcess (truncatedWindow z m n) u.toFun +
            C * (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * k) * homogErrorS (s / 8) 1 z n a σ *
              (affineExcess (truncatedWindow z m n) u.toFun + slopeMagnitude g + vecNorm ξ) := by
  obtain ⟨CV, εV, hCV, hεV, HV⟩ := exists_face_competitor d hd
  set r : ℝ := (3 : ℝ) ^ (5 * d) with hr
  have hr0 : 0 < r := by positivity
  set Q : ℝ := r ^ ((d : ℝ)⁻¹ + 1 / 2) with hQ
  have hQ0 : 0 ≤ Q := Real.rpow_nonneg hr0.le _
  set A : ℝ := boundaryContractionConst d * 27 * Q with hA
  have hA0 : 0 ≤ A := mul_nonneg (mul_nonneg (boundaryContractionConst_nonneg d) (by norm_num)) hQ0
  set c1 : ℝ := 81 * Algsuperdiff.Section4.Provider.Schauder.taylorLipschitzConst d *
    (boundaryLipschitzWindowConst d * boundaryFoldConst d) with hc1
  have hc10 : 0 ≤ c1 := mul_nonneg (mul_nonneg (by norm_num) (taylorLipschitzConst_nonneg d))
    (mul_nonneg (boundaryLipschitzWindowConst_nonneg d) (boundaryFoldConst_nonneg d))
  set B : ℝ := (c1 + 9) * 27 * CV * (2 + 2 * d) with hB
  have hB0 : 0 < B :=
    mul_pos (mul_pos (mul_pos (by linarith) (by norm_num)) hCV) (by positivity)
  refine ⟨A + B, εV, add_pos_of_nonneg_of_pos hA0 hB0, hεV,
    fun z m n hnm hz a ha ν hν has σ hσ s hs hs4 hE ξ u hu wD hwD hwDg k hk c g hmin ↦ ?_⟩
  obtain ⟨V, hVmem, hup, hlow, hVharm, hVerr⟩ :=
    HV z m n hnm hz a ha ν hν has σ hσ s hs hs4 hE ξ u hu wD hwD hwDg
  have hosc := face_oscillation_le hnm hz u hmin
  set E := homogErrorS (s / 8) 1 z n a σ with hEdef
  have hE0 : 0 ≤ E := homogErrorS_nonneg (by linarith) ..
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 3 := ⟨k - 3, by omega⟩
  set uf : Vec d → ℝ := fun y ↦ u.toFun y - affineEval 0 ξ y with huf
  have hD : IsOpenBoundedConvexDomain (openCubeSet (originCube d m)) :=
    isOpenBoundedConvexDomain_openCubeSet _
  have : IsFiniteMeasure (volumeMeasureOn (openCubeSet (originCube d m))) :=
    isFiniteMeasure_restrict.2 (isBounded_openCubeSet _).measure_lt_top.ne
  have hlin : ∀ g' : Vec d, MemLp (fun y ↦ vecDot g' y) 2
      (volume.restrict (openCubeSet (originCube d m))) := fun g' ↦
    (H1Function.affineOnIsSobolevRegularDomain hD.isSobolevRegularDomain g').memL2.ae_eq
      (.of_forall fun y ↦ H1Function.affineOnIsSobolevRegularDomain_apply _ _ y)
  have hsubD : ∀ j : ℤ, truncatedWindow z m j ⊆ openCubeSet (originCube d m) :=
    fun _ ↦ Set.inter_subset_right
  have huj : ∀ j : ℤ, MemLp uf 2 (volume.restrict (truncatedWindow z m j)) := fun j ↦ by
    have e : uf = fun y ↦ u.toFun y - vecDot ξ y := funext fun y ↦ by
      simp only [huf, affineEval, zero_add]
    rw [e]
    exact (u.memL2.sub (hlin ξ)).mono_measure (Measure.restrict_mono (hsubD j) le_rfl)
  have h53 : n - 3 - 2 = n - 5 := by ring
  have hstep := excessDecay_oneStep_boundary_lipschitz (NeZero.ne d) (m := m) (n := n - 3)
    (k := k') (by omega) hz (by omega) (by omega) (u := uf) (V := V) (huj _)
    (by rw [h53]; exact hVmem) (by rw [h53]; exact hup) (by rw [h53]; exact hlow)
    (by rw [h53]; exact hVharm)
  rw [h53, show n - 3 - (k' : ℤ) = n - ((k' + 3 : ℕ) : ℤ) by push_cast; ring] at hstep
  have hexc : ∀ W : Set (Vec d), affineExcess W uf = affineExcess W u.toFun := fun W ↦
    affineExcess_sub_affineEval W u.toFun 0 ξ
  rw [hexc, hexc] at hstep
  -- `E(u, U_{n-3}) ≤ Q E(u, U_n)`
  set Ek := affineExcess (truncatedWindow z m n) u.toFun with hEk
  have hEk0 : 0 ≤ Ek := affineExcess_nonneg _ _
  have h3vol := (volume_toReal_truncatedWindow_bounds (m := m) (k := n - 3) z hz (by omega)).1
  rw [show n - 3 - 2 = n - 5 by ring] at h3vol
  have hnvol := (volume_toReal_truncatedWindow_bounds (m := m) (k := n) z hz (by omega)).2
  have h30 : 0 < (volume (truncatedWindow z m (n - 3))).toReal :=
    (pow_pos (zpow_pos three_pos _) d).trans_le h3vol
  have hsub3 : truncatedWindow z m (n - 3) ⊆ truncatedWindow z m n :=
    Set.inter_subset_inter_left _ (compare_cube_mono z (by omega))
  have hn0 : 0 < (volume (truncatedWindow z m n)).toReal := by
    refine (pow_pos (zpow_pos three_pos _) d).trans_le
      (volume_toReal_truncatedWindow_bounds (m := m) (k := n) z hz (by omega)).1
  have ht0 : (0 : ℝ) < (3 : ℝ) ^ n := zpow_pos three_pos _
  have hE3 : affineExcess (truncatedWindow z m (n - 3)) u.toFun ≤ Q * Ek := by
    refine (affineExcess_le_of_subset hsub3 hn0 h30 fun c' g' ↦ ?_).trans
      (mul_le_mul_of_nonneg_right ?_ hEk0)
    · have : IsFiniteMeasure (volume.restrict (truncatedWindow z m n)) :=
        isFiniteMeasure_restrict.2
          (measure_ne_top_of_subset Set.inter_subset_left (compare_cube_domain z n).2.2.1)
      have e : (fun y ↦ u.toFun y - affineEval c' g' y) =
          fun y ↦ (u.toFun y - c') - vecDot g' y := funext fun y ↦ by rw [affineEval]; ring
      have h : MemLp (fun y ↦ u.toFun y - affineEval c' g' y) 2
          (volume.restrict (truncatedWindow z m n)) := by
        rw [e]
        exact ((u.memL2.mono_measure (Measure.restrict_mono (hsubD n) le_rfl)).sub
          (memLp_const c')).sub ((hlin g').mono_measure (Measure.restrict_mono (hsubD n) le_rfl))
      exact h.integrable_sq
    · refine Real.rpow_le_rpow (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ?_
        (by positivity)
      rw [div_le_iff₀ h30]
      refine hnvol.trans ((compare_pow_ratio ht0.le ?_).trans
        (mul_le_mul_of_nonneg_left h3vol hr0.le))
      rw [(compare_three_zpow n).2.2.2]
      linarith only [ht0]
  -- the powers of three
  set P : ℝ := (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((k' + 3 : ℕ) : ℝ)) with hP
  have hP1 : 1 ≤ P := Real.one_le_rpow (by norm_num) (mul_nonneg (by positivity)
    (Nat.cast_nonneg _))
  set T : ℝ := (3 : ℝ) ^ (-((k' + 3 : ℕ) : ℝ)) with hT
  have hT0 : 0 ≤ T := Real.rpow_nonneg three_pos.le _
  have hkT : (3 : ℝ) ^ (-(k' : ℤ)) = 27 * T := by
    rw [hT, ← Real.rpow_intCast, show (27 : ℝ) = (3 : ℝ) ^ (3 : ℝ) by norm_num,
      ← Real.rpow_add three_pos]
    congr 1
    push_cast
    ring
  have hrem : boundaryRemainderConst d k' ≤ (c1 + 9) * P := by
    rw [boundaryRemainderConst, ← hc1, add_mul]
    refine add_le_add (le_mul_of_one_le_right hc10 hP1) ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have h1 : (3 : ℝ) ^ (k' : ℤ) * Real.sqrt (((3 : ℝ) ^ (k' : ℤ)) ^ d) =
        (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * k') := by
      rw [zpow_natCast, ← pow_mul, Real.sqrt_eq_rpow, ← Real.rpow_natCast 3 (k' * d),
        ← Real.rpow_mul three_pos.le, ← Real.rpow_natCast 3 k', ← Real.rpow_add three_pos]
      congr 1
      push_cast
      ring
    rw [h1]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact_mod_cast Nat.le_add_right k' 3
  have h33 : (3 : ℝ) ^ (-(n - 3)) = 27 * (3 : ℝ) ^ (-n) := by
    rw [show -(n - 3) = 3 + -n by ring, zpow_add₀ three_ne_zero]
    norm_num
  rw [h33, hkT] at hstep
  set X := Ek + slopeMagnitude g + vecNorm ξ with hX
  have hg0 : 0 ≤ slopeMagnitude g := slopeMagnitude_nonneg g
  have hξ0 : 0 ≤ vecNorm ξ := vecNorm_nonneg ξ
  have herr : (3 : ℝ) ^ (-n) * normalizedL2On (truncatedWindow z m (n - 5)) (fun y ↦ uf y - V y)
      ≤ CV * E * ((2 + 2 * d) * X) := by
    refine hVerr.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCV.le hE0))
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have h1 : 0 ≤ 2 * d * Ek + 2 * slopeMagnitude g + (2 * d + 1) * vecNorm ξ + 2 * d * vecNorm ξ
        := by positivity
    have h2 : 0 ≤ 2 * (d : ℝ) * vecNorm ξ := by positivity
    rw [hX]
    nlinarith only [hosc, h1, h2, hξ0, hg0, hEk0, mul_nonneg hd0 hEk0, mul_nonneg hd0 hg0]
  have herr0 : 0 ≤ (3 : ℝ) ^ (-n) *
      normalizedL2On (truncatedWindow z m (n - 5)) (fun y ↦ uf y - V y) :=
    mul_nonneg (zpow_nonneg three_pos.le _) (normalizedL2On_nonneg _ _)
  have hX0 : 0 ≤ X := add_nonneg (add_nonneg hEk0 hg0) hξ0
  have h1 : boundaryContractionConst d * (27 * T) *
      affineExcess (truncatedWindow z m (n - 3)) u.toFun ≤ A * T * Ek := by
    refine (mul_le_mul_of_nonneg_left hE3 (mul_nonneg (boundaryContractionConst_nonneg d)
      (mul_nonneg (by norm_num) hT0))).trans_eq ?_
    rw [hA]
    ring
  have h2 : boundaryRemainderConst d k' * (27 * (3 : ℝ) ^ (-n) *
      normalizedL2On (truncatedWindow z m (n - 5)) (fun y ↦ uf y - V y)) ≤ B * P * E * X := by
    rw [mul_assoc (27 : ℝ)]
    refine (mul_le_mul hrem (mul_le_mul_of_nonneg_left herr (by norm_num))
      (mul_nonneg (by norm_num) herr0) (mul_nonneg (by linarith only [hc10])
      (zero_le_one.trans hP1))).trans_eq ?_
    rw [hB]
    ring
  refine hstep.trans ((add_le_add h1 h2).trans (add_le_add ?_ ?_))
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hB0.le) hT0) hEk0
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hA0) (zero_le_one.trans hP1)) hE0) hX0

end AnomalousScaling
