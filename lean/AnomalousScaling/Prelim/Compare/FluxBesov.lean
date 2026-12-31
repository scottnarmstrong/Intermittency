module

public import AnomalousScaling.Prelim.Compare.Pairing
public import AnomalousScaling.Prelim.HomogDet.Transport
public import Homogenization.Deterministic.WeakNormInterfaces.Definitions
import AnomalousScaling.Prelim.Compare.Ellipticity
import AnomalousScaling.Prelim.Defs.Size
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.Prelim.HomogDet.Identities
import Algsuperdiff.Section4.Provider.Annular.DescendantLattice
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import Homogenization.Geometry.BoundaryLayer

/-!
# The negative Besov norm of the flux defect

The sum over subcubes in the proof of `l.pre.compare` (a)
(`sections/05-preliminaries.tex:437–439`): clause (c) on every triadic subcube of `□_n` bounds
`3^{-tn}[(a - σ)∇u]_{B^{-t}_{2,2}(□_n)}`, `t = 3/32`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section4.Provider.Annular
open scoped ENNReal Pointwise

namespace AnomalousScaling

variable {d : ℕ}

/-- The average over the triadic subcubes of depth `m` of the integrals of a nonnegative
function is at most its integral over the cube. -/
private theorem sum_setLIntegral_descendants_le (Q : TriadicCube d) (m : ℕ)
    (f : Vec d → ℝ≥0∞) :
    ∑ P ∈ descendantsAtDepth Q m, ∫⁻ x in openCubeSet P, f x ≤
      ∫⁻ x in openCubeSet Q, f x := by
  rw [← lintegral_biUnion_finset (pairwiseDisjoint_openCubeSet_descendantsAtDepth Q m)
    fun P _ ↦ (isOpen_openCubeSet P).measurableSet]
  exact lintegral_mono_set (Set.iUnion₂_subset fun P hP ↦
    openCubeSet_subset_of_mem_descendantsAtDepth hP)

/-- Weighted sums with the weights `3^{-3j/16}`. -/
private theorem sum_geometric_le (N : ℕ) :
    ∑ j ∈ Finset.range N, (3 : ℝ) ^ (-(3 / 16 : ℝ) * j) ≤ (1 - (3 : ℝ) ^ (-(3 / 16 : ℝ)))⁻¹ := by
  set r : ℝ := (3 : ℝ) ^ (-(3 / 16 : ℝ)) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg three_pos.le _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have h : ∀ j : ℕ, (3 : ℝ) ^ (-(3 / 16 : ℝ) * j) = r ^ j := fun j ↦ by
    rw [hr, ← Real.rpow_mul_natCast three_pos.le]
  simp only [h]
  rw [← tsum_geometric_of_lt_one hr0 hr1]
  exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ fun _ _ ↦ pow_nonneg hr0 _

/-- **The flux defect in `B^{-3/32}`**, on the cube `□_n`. -/
theorem exists_compare_fluxBesov_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s)
    (hs8 : s ≤ 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (openCubeSet (originCube d n)) a →
      ∀ ν : ℝ, 0 < ν → (∀ᵐ y ∂volume.restrict (openCubeSet (originCube d n)),
        symmPart (a y) = ν • (1 : Mat d)) →
      ∀ σ : ℝ, 0 < σ → ∀ g : Vec d → Vec d, MemVectorL2 (openCubeSet (originCube d n)) g →
        fracSeminorm s (openCubeSet (originCube d n)) g ≠ ∞ →
      ∀ u : H1Function (openCubeSet (originCube d n)),
        IsDivFormWeakSolutionOn a (openCubeSet (originCube d n)) u g → ∀ N : ℕ,
        cubeBesovNegativeVectorPartialSeminormTwo (originCube d n) (3 / 32) N
            (fun y ↦ matVecMul (a y) (u.grad y) - σ • u.grad y) ≤
          C * (homogErrorS (1 / 16) 1 0 n a σ * Real.sqrt σ *
              (Real.sqrt ν * Real.sqrt (volumeAverage (openCubeSet (originCube d n))
                fun y ↦ vecNormSq (u.grad y))) +
            homogErrorS (s / 8) 1 0 n a σ * (1 + homogErrorS (s / 8) 1 0 n a σ) *
              ((3 : ℝ) ^ (s * n) *
                (fracSeminorm s (openCubeSet (originCube d n)) g).toReal)) := by
  obtain ⟨C₁, hC₁, Hc⟩ := exists_compare_flux_le d hd hs hs8
  set c : ℝ := (1 - (3 : ℝ) ^ (-(3 / 16 : ℝ)))⁻¹ with hc
  have hr1 : (3 : ℝ) ^ (-(3 / 16 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hc0 : 0 < c := inv_pos.2 (sub_pos.2 hr1)
  refine ⟨Real.sqrt (2 * c) * C₁, mul_pos (Real.sqrt_pos.2 (by positivity)) hC₁,
    fun n a ha ν hν has σ hσ g hg hfin ↦ ?_⟩
  set Q := originCube d n with hQ
  intro u hu N
  have h1mem : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hQrot : rotCube (1 : Mat d) 0 n = openCubeSet Q := by
    rw [rotCube, cube_zero_eq, hQ]
    exact (Set.image_congr fun y _ ↦ Matrix.one_mulVec y).trans (Set.image_id _)
  have haQ : IsUniformlyElliptic (rotCube 1 0 n) a := hQrot.symm ▸ ha
  set X := Real.sqrt ν * Real.sqrt (volumeAverage (openCubeSet Q)
    fun y ↦ vecNormSq (u.grad y)) with hX
  set E := homogErrorS (s / 8) 1 0 n a σ with hE
  set E16 := homogErrorS (1 / 16) 1 0 n a σ with hE16
  set H := (3 : ℝ) ^ (s * n) * (fracSeminorm s (openCubeSet Q) g).toReal with hH
  have hs8' : 0 < s / 8 := by linarith
  have hE0 : 0 ≤ E := homogErrorS_nonneg hs8' ..
  have hE160 : 0 ≤ E16 := homogErrorS_nonneg (by norm_num) ..
  have hX0 : 0 ≤ X := by positivity
  have hH0 : 0 ≤ H := mul_nonneg (Real.rpow_nonneg three_pos.le _) ENNReal.toReal_nonneg
  set F : Vec d → Vec d := fun y ↦ matVecMul (a y) (u.grad y) - σ • u.grad y with hF
  -- the energy density and the fractional density
  have hg2 : Integrable (fun y ↦ vecNormSq (u.grad y)) (volume.restrict (openCubeSet Q)) := by
    unfold vecNormSq vecDot
    exact integrable_finsetSum _ fun i _ ↦ (u.gradMemL2 i).integrable_mul (u.gradMemL2 i)
  set e : Vec d → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (vecNormSq (u.grad y)) with he
  set k : Vec d → ℝ≥0∞ := fun x ↦ ∫⁻ y in openCubeSet Q,
    ENNReal.ofReal (vecNormSq (g x - g y)) *
      ENNReal.ofReal (vecNorm (x - y)) ^ (-((d : ℝ) + 2 * s)) with hk
  have hfrac2 : ∀ U : Set (Vec d), fracSeminorm s U g ^ 2 = (volume U)⁻¹ * ∫⁻ x in U,
      ∫⁻ y in U, ENNReal.ofReal (vecNormSq (g x - g y)) *
        ENNReal.ofReal (vecNorm (x - y)) ^ (-((d : ℝ) + 2 * s)) := fun U ↦ by
    unfold fracSeminorm
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hvolQ : (volume (openCubeSet Q)).toReal = ((3 : ℝ) ^ n) ^ d := by
    rw [← hQrot]
    exact volume_toReal_rotCube h1mem 0 n
  have hQ0 : volume (openCubeSet Q) ≠ 0 := fun h ↦ by
    rw [h, ENNReal.toReal_zero] at hvolQ
    exact (pow_pos (zpow_pos three_pos n) d).ne hvolQ
  have hQt : volume (openCubeSet Q) ≠ ∞ := (volume_openCubeSet_lt_top Q).ne
  have hkQ : ∫⁻ x in openCubeSet Q, k x =
      volume (openCubeSet Q) * fracSeminorm s (openCubeSet Q) g ^ 2 := by
    rw [hfrac2, ← mul_assoc, ENNReal.mul_inv_cancel hQ0 hQt, one_mul]
  have hkt : ∫⁻ x in openCubeSet Q, k x ≠ ∞ := by
    rw [hkQ]
    exact ENNReal.mul_ne_top hQt (ENNReal.pow_ne_top hfin)
  have heQ : ∫⁻ x in openCubeSet Q, e x =
      ENNReal.ofReal (∫ y in openCubeSet Q, vecNormSq (u.grad y)) :=
    (ofReal_integral_eq_lintegral_ofReal hg2 (.of_forall fun _ ↦ vecNormSq_nonneg _)).symm
  -- one level
  have hlevel : ∀ j : ℕ, cubeBesovNegativeVectorDepthSeminorm Q (3 / 32) F j ^ 2 ≤
      2 * C₁ ^ 2 * (σ * X ^ 2 * ((3 : ℝ) ^ (-(3 / 16 : ℝ) * j) *
          sSup ((fun P ↦ coarseJ P a σ) '' triadicSubcubes 1 0 n (n - j))) +
        (E * (1 + E) * H) ^ 2 * (3 : ℝ) ^ (-(3 / 16 : ℝ) * j)) := by
    intro j
    set D := descendantsAtDepth Q j with hD
    have hcard : (0 : ℝ) < D.card :=
      Nat.cast_pos.2 (Finset.card_pos.2 (descendantsAtDepth_nonempty _ _))
    set Mj := sSup ((fun P ↦ coarseJ P a σ) '' triadicSubcubes 1 0 n (n - j)) with hMj
    set w : ℝ := (3 : ℝ) ^ (s * j / 4) with hw
    set hk' : ℝ := (3 : ℝ) ^ (s * ((n : ℝ) - j)) with hhk
    have hkn : n - (j : ℤ) ≤ n := by lia
    have hdesc : descendantsAtScale Q (n - (j : ℤ)) = D := by
      rw [descendantsAtScale_eq_descendantsAtDepth Q (show n - (j : ℤ) ≤ Q.scale from hkn), hD]
      congr 1
      change (n - (n - (j : ℤ))).toNat = j
      lia
    -- the bound on one subcube
    have hcube : ∀ P ∈ D, vecNormSq (cubeAverageVec P F) ≤
        2 * C₁ ^ 2 * (σ * Mj * (ν * volumeAverage (openCubeSet P)
            (fun y ↦ vecNormSq (u.grad y))) +
          (E * (1 + E)) ^ 2 * hk' ^ 2 * w ^ 4 *
            (fracSeminorm s (openCubeSet P) g).toReal ^ 2) ∧
        fracSeminorm s (openCubeSet P) g ≠ ∞ := by
      intro P hP
      have hPsub : openCubeSet P ⊆ openCubeSet Q := openCubeSet_subset_of_mem_descendantsAtDepth hP
      have hPsc : P.scale = n - j := by
        exact ((mem_descendantsAtScale_originCube_iff hkn P).1 (hdesc.symm ▸ hP)).1
      set z : Vec d := (3 : ℝ) ^ (n - (j : ℤ)) • fun i ↦ (P.index i : ℝ) with hz
      have hPz : rotCube (1 : Mat d) (0 + z) (n - j) = openCubeSet P := by
        have h : cube z (n - j) = openCubeSet P := by
          rw [openCubeSet_eq_cube P, hz, hPsc]
        rw [zero_add, rotCube, h]
        exact (Set.image_congr fun y _ ↦ Matrix.one_mulVec y).trans (Set.image_id _)
      have haP : IsUniformlyElliptic (openCubeSet P) a :=
        ⟨fun i i' ↦ (ha.1 i i').mono_measure (Measure.restrict_mono hPsub le_rfl),
          ha.2.imp fun lam h ↦ ⟨h.1, ae_restrict_of_ae_restrict_of_subset hPsub h.2⟩⟩
      have hgP : MemVectorL2 (openCubeSet P) g :=
        hg.mono_measure (Measure.restrict_mono hPsub le_rfl)
      have hPt : volume (openCubeSet P) ≠ ∞ := (volume_openCubeSet_lt_top P).ne
      have hP0 : volume (openCubeSet P) ≠ 0 :=
        (isOpen_openCubeSet P).measure_ne_zero _ (by
          rw [← hPz]
          exact (rotCube_isDomain h1mem _ _).2.2)
      have hfinP : fracSeminorm s (openCubeSet P) g ≠ ∞ := by
        have h : fracSeminorm s (openCubeSet P) g ^ 2 ≠ ∞ := by
          rw [hfrac2]
          refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hP0) (ne_top_of_le_ne_top hkt ?_)
          exact (lintegral_mono fun x ↦ lintegral_mono_set hPsub).trans (lintegral_mono_set hPsub)
        exact fun h' ↦ h (by rw [h', ENNReal.top_pow two_ne_zero])
      refine ⟨?_, hfinP⟩
      set uP := u.restrict (isOpen_openCubeSet P) hPsub with huP
      have huPsol := isDivFormWeakSolutionOn_restrict (isOpen_openCubeSet P) hPsub hu
      have haP' : IsUniformlyElliptic (rotCube 1 (0 + z) (n - j)) a := hPz.symm ▸ haP
      have hstep : ∀ (V : Set (Vec d)), rotCube (1 : Mat d) (0 + z) (n - j) = V →
          ∀ (hV : V = openCubeSet P),
          vecNorm (volumeAverageVec (openCubeSet P) F) ≤
            C₁ * Real.sqrt σ * Real.sqrt (coarseJ (openCubeSet P) a σ) *
                (Real.sqrt ν * Real.sqrt (volumeAverage (openCubeSet P)
                  fun y ↦ vecNormSq (u.grad y))) +
              C₁ * homogErrorS (s / 8) 1 (0 + z) (n - j) a σ *
                (1 + homogErrorS (s / 8) 1 (0 + z) (n - j) a σ) *
                (hk' * (fracSeminorm s (openCubeSet P) g).toReal) := by
        intro V hV1 hV2
        have h := Hc 1 h1mem (0 + z) (n - j) a haP' ν hν
          (by rw [hPz]; exact ae_restrict_of_ae_restrict_of_subset hPsub has) σ hσ g
          (by rw [hPz]; exact hgP) (by rw [hPz]; exact hfinP)
        rw [hPz] at h
        have h' := h uP huPsol
        have hcast : (((n - (j : ℤ) : ℤ)) : ℝ) = (n : ℝ) - j := by push_cast; ring
        rw [hcast, ← hhk] at h'
        exact h'
      have h := hstep _ rfl hPz
      have hEP : homogErrorS (s / 8) 1 (0 + z) (n - j) a σ ≤ (3 : ℝ) ^ (s * j / 8) * E := by
        have hz' : P.index ∈ cellIndex d (n - j) n :=
          ((mem_descendantsAtScale_originCube_iff hkn P).1 (hdesc.symm ▸ hP)).2
        have h' := homogErrorS_subcube_le h1mem haQ hs8' hσ j hz'
        refine h'.trans_eq ?_
        rw [← hE, show s / 8 * (j : ℝ) = s * j / 8 by ring]
      have hEP0 : 0 ≤ homogErrorS (s / 8) 1 (0 + z) (n - j) a σ := homogErrorS_nonneg hs8' ..
      set EP := homogErrorS (s / 8) 1 (0 + z) (n - j) a σ
      have hw1 : 1 ≤ w := Real.one_le_rpow (by norm_num)
        (by have := mul_nonneg hs.le (Nat.cast_nonneg (α := ℝ) j); linarith)
      have hw8 : (3 : ℝ) ^ (s * j / 8) * (3 : ℝ) ^ (s * j / 8) = w := by
        rw [hw, ← Real.rpow_add three_pos]
        congr 1
        ring
      have hEPw : EP * (1 + EP) ≤ w ^ 2 * (E * (1 + E)) := by
        set v : ℝ := (3 : ℝ) ^ (s * j / 8) with hv
        have hv1 : 1 ≤ v := Real.one_le_rpow (by norm_num)
          (by have := mul_nonneg hs.le (Nat.cast_nonneg (α := ℝ) j); linarith)
        have h1 : EP * (1 + EP) ≤ (v * E) * (v * (1 + E)) :=
          mul_le_mul hEP (by nlinarith only [hEP, hv1]) (by linarith) (by positivity)
        have h2 : v ^ 2 ≤ w ^ 2 := by
          rw [← hw8, sq v]
          exact le_self_pow₀ (one_le_mul_of_one_le_of_one_le hv1 hv1) two_ne_zero
        calc EP * (1 + EP) ≤ v ^ 2 * (E * (1 + E)) := h1.trans_eq (by ring)
          _ ≤ w ^ 2 * (E * (1 + E)) :=
              mul_le_mul_of_nonneg_right h2 (mul_nonneg hE0 (by linarith))
      have hJ : coarseJ (openCubeSet P) a σ ≤ Mj := by
        have hfinset : (triadicSubcubes (1 : Mat d) 0 n (n - j)).Finite := by
          refine ((finite_cellIndex_of_le hkn).image fun z : Fin d → ℤ ↦
            rotCube (1 : Mat d) (0 + (3 : ℝ) ^ (n - (j : ℤ)) • fun i ↦ (z i : ℝ))
              (n - j)).subset ?_
          rintro _ ⟨z', hz', rfl⟩
          exact ⟨z', hz', rfl⟩
        refine le_csSup (hfinset.image _).bddAbove ⟨openCubeSet P, ?_, rfl⟩
        refine ⟨P.index, ((mem_descendantsAtScale_originCube_iff hkn P).1 (hdesc.symm ▸ hP)).2, ?_⟩
        exact hPz.symm
      have hJ0 : 0 ≤ coarseJ (openCubeSet P) a σ := coarseJ_nonneg ..
      set A := volumeAverage (openCubeSet P) fun y ↦ vecNormSq (u.grad y) with hA
      have hA0 : 0 ≤ A := mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
        (integral_nonneg fun _ ↦ vecNormSq_nonneg _)
      set HP := (fracSeminorm s (openCubeSet P) g).toReal
      have hHP0 : 0 ≤ HP := ENNReal.toReal_nonneg
      have hhk0 : 0 ≤ hk' := Real.rpow_nonneg three_pos.le _
      set T1 := Real.sqrt σ * Real.sqrt Mj * (Real.sqrt ν * Real.sqrt A) with hT1
      set T2 := (E * (1 + E)) * hk' * w ^ 2 * HP with hT2
      have hmain : vecNorm (volumeAverageVec (openCubeSet P) F) ≤ C₁ * (T1 + T2) := by
        refine h.trans ?_
        rw [mul_add C₁ T1]
        refine add_le_add ?_ ?_
        · rw [hT1, mul_assoc C₁, mul_assoc C₁]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hJ) (Real.sqrt_nonneg _))
            (by positivity)) hC₁.le
        · rw [hT2, mul_assoc C₁ EP, mul_assoc C₁]
          refine mul_le_mul_of_nonneg_left ?_ hC₁.le
          refine (mul_le_mul_of_nonneg_right hEPw (mul_nonneg hhk0 hHP0)).trans_eq ?_
          ring
      have hnorm : vecNormSq (cubeAverageVec P F) =
          vecNorm (volumeAverageVec (openCubeSet P) F) ^ 2 := by
        rw [volumeAverageVec_openCubeSet_eq_cubeAverageVec, vecNorm,
          EuclideanSpace.norm_sq_eq]
        simp [vecNormSq, vecDot, sq]
      have hMj0 : 0 ≤ Mj := hJ0.trans hJ
      have hsq1 : T1 ^ 2 = σ * Mj * (ν * A) := by
        rw [hT1, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hσ.le, Real.sq_sqrt hMj0,
          Real.sq_sqrt hν.le, Real.sq_sqrt hA0]
      have hsq2 : T2 ^ 2 = (E * (1 + E)) ^ 2 * hk' ^ 2 * w ^ 4 * HP ^ 2 := by
        rw [hT2]
        ring
      rw [hnorm, ← hsq1, ← hsq2]
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hmain 2
      refine h1.trans ?_
      rw [mul_pow]
      nlinarith only [mul_nonneg (sq_nonneg C₁) (sq_nonneg (T1 - T2))]
    -- averaging over the subcubes
    have hPvol : ∀ P ∈ D, (volume (openCubeSet P)).toReal * D.card =
        (volume (openCubeSet Q)).toReal := by
      intro P hP
      have hPsc : P.scale = n - j :=
        ((mem_descendantsAtScale_originCube_iff hkn P).1 (hdesc.symm ▸ hP)).1
      have hP' : (volume (openCubeSet P)).toReal = ((3 : ℝ) ^ (n - (j : ℤ))) ^ d := by
        rw [volume_openCubeSet_toReal, cubeVolume, cubeScaleFactor, hPsc]
      have hcardD : (D.card : ℝ) = ((3 : ℝ) ^ j) ^ d := by
        rw [hD, descendantsAtDepth_card]
        push_cast
        rw [← pow_mul, ← pow_mul, mul_comm]
      rw [hP', hvolQ, hcardD, ← mul_pow]
      congr 1
      rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast,
        div_mul_cancel₀ _ (by positivity)]
    set V := (volume (openCubeSet Q)).toReal with hV
    have hV0 : 0 < V := ENNReal.toReal_pos hQ0 hQt
    have hsumA : (D.card : ℝ)⁻¹ * ∑ P ∈ D, volumeAverage (openCubeSet P)
          (fun y ↦ vecNormSq (u.grad y)) ≤
        volumeAverage (openCubeSet Q) fun y ↦ vecNormSq (u.grad y) := by
      have h1 : ∀ P ∈ D, volumeAverage (openCubeSet P) (fun y ↦ vecNormSq (u.grad y)) =
          (D.card : ℝ) * V⁻¹ * ∫ y in openCubeSet P, vecNormSq (u.grad y) := by
        intro P hP
        have hP' := hPvol P hP
        have hP0 : (volume (openCubeSet P)).toReal ≠ 0 := fun h ↦ by
          rw [h, zero_mul] at hP'
          exact hV0.ne hP'
        rw [volumeAverage, ← hP', mul_inv, mul_left_comm (D.card : ℝ),
          mul_inv_cancel₀ hcard.ne', mul_one]
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, ← mul_assoc, ← mul_assoc,
        inv_mul_cancel₀ hcard.ne', one_mul, volumeAverage, ← hV]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hV0.le)
      have hint : ∀ P ∈ D, Integrable (fun y ↦ vecNormSq (u.grad y))
          (volume.restrict (openCubeSet P)) := fun P hP ↦ hg2.mono_measure
        (Measure.restrict_mono (openCubeSet_subset_of_mem_descendantsAtDepth hP) le_rfl)
      have h := sum_setLIntegral_descendants_le Q j e
      rw [heQ, Finset.sum_congr rfl fun P hP ↦ (ofReal_integral_eq_lintegral_ofReal (hint P hP)
          (.of_forall fun _ ↦ vecNormSq_nonneg _)).symm,
        ← ENNReal.ofReal_sum_of_nonneg fun P _ ↦ integral_nonneg fun _ ↦ vecNormSq_nonneg _]
        at h
      exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ vecNormSq_nonneg _)).1 h
    have hsumG : (D.card : ℝ)⁻¹ * ∑ P ∈ D, (fracSeminorm s (openCubeSet P) g).toReal ^ 2 ≤
        (fracSeminorm s (openCubeSet Q) g).toReal ^ 2 := by
      have h1 : ∀ P ∈ D, fracSeminorm s (openCubeSet P) g ^ 2 ≤
          (D.card : ℝ≥0∞) * (volume (openCubeSet Q))⁻¹ * ∫⁻ x in openCubeSet P, k x := by
        intro P hP
        have hPsub : openCubeSet P ⊆ openCubeSet Q :=
          openCubeSet_subset_of_mem_descendantsAtDepth hP
        have hPt : volume (openCubeSet P) ≠ ∞ := (volume_openCubeSet_lt_top P).ne
        have hinv : (volume (openCubeSet P))⁻¹ =
            (D.card : ℝ≥0∞) * (volume (openCubeSet Q))⁻¹ := by
          have h : volume (openCubeSet Q) = volume (openCubeSet P) * D.card := by
            rw [← ENNReal.ofReal_toReal hQt, ← ENNReal.ofReal_toReal hPt, ← hV, ← hPvol P hP,
              ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_natCast]
          have hc0 : (D.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.cast_pos.1 hcard).ne'
          rw [h, ENNReal.mul_inv (.inr (ENNReal.natCast_ne_top _)) (.inr hc0), mul_left_comm,
            ENNReal.mul_inv_cancel hc0 (ENNReal.natCast_ne_top _), mul_one]
        rw [hfrac2, hinv]
        exact mul_le_mul_right (lintegral_mono fun x ↦ lintegral_mono_set hPsub) _
      have h2 : ∑ P ∈ D, fracSeminorm s (openCubeSet P) g ^ 2 ≤
          (D.card : ℝ≥0∞) * fracSeminorm s (openCubeSet Q) g ^ 2 := by
        refine (Finset.sum_le_sum h1).trans ?_
        rw [← Finset.mul_sum, mul_assoc]
        refine mul_le_mul_right ?_ _
        rw [hfrac2 (openCubeSet Q)]
        exact mul_le_mul_right (sum_setLIntegral_descendants_le Q j k) _
      have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.pow_ne_top hfin)) h2
      rw [ENNReal.toReal_sum fun P hP ↦ ENNReal.pow_ne_top (hcube P hP).2, ENNReal.toReal_mul,
        ENNReal.toReal_natCast] at h3
      simp only [ENNReal.toReal_pow] at h3
      rwa [inv_mul_le_iff₀ hcard]
    -- the level
    have hMj0 : 0 ≤ Mj := Real.sSup_nonneg (by rintro _ ⟨P, _, rfl⟩; exact coarseJ_nonneg ..)
    have havg : cubeBesovNegativeVectorDepthAverage Q F j ≤
        2 * C₁ ^ 2 * (σ * Mj * X ^ 2 + (E * (1 + E)) ^ 2 * hk' ^ 2 * w ^ 4 *
          (fracSeminorm s (openCubeSet Q) g).toReal ^ 2) := by
      have h0 : cubeBesovNegativeVectorDepthAverage Q F j =
          (D.card : ℝ)⁻¹ * ∑ P ∈ D, vecNormSq (cubeAverageVec P F) := rfl
      rw [h0]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun P hP ↦ (hcube P hP).1)
        (inv_nonneg.2 hcard.le)).trans ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [mul_add, mul_left_comm _ (σ * Mj), mul_left_comm _ ((E * (1 + E)) ^ 2 * hk' ^ 2 * w ^ 4),
        mul_left_comm _ ν]
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hσ.le hMj0))
        (mul_le_mul_of_nonneg_left hsumG (by positivity))
      have h0 : 0 ≤ volumeAverage (openCubeSet Q) fun y ↦ vecNormSq (u.grad y) :=
        mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
          (integral_nonneg fun _ ↦ vecNormSq_nonneg _)
      rw [hX, mul_pow, Real.sq_sqrt hν.le, Real.sq_sqrt h0]
      exact mul_le_mul_of_nonneg_left hsumA hν.le
    have hdepth : cubeBesovNegativeVectorDepthSeminorm Q (3 / 32) F j ^ 2 =
        (3 : ℝ) ^ (-(3 / 16 : ℝ) * j) * cubeBesovNegativeVectorDepthAverage Q F j := by
      rw [cubeBesovNegativeVectorDepthSeminorm, mul_pow,
        Real.sq_sqrt (cubeBesovNegativeVectorDepthAverage_nonneg _ _ _), Real.rpow_eq_pow,
        ← Real.rpow_mul_natCast three_pos.le]
      congr 2
      push_cast
      ring
    have h3j : (0 : ℝ) ≤ (3 : ℝ) ^ (-(3 / 16 : ℝ) * j) := Real.rpow_nonneg three_pos.le _
    rw [hdepth]
    refine (mul_le_mul_of_nonneg_left havg h3j).trans ?_
    set G := (fracSeminorm s (openCubeSet Q) g).toReal with hG
    set q : ℝ := (3 : ℝ) ^ (-(3 / 16 : ℝ) * j) with hq
    have hHG : H = (3 : ℝ) ^ (s * n) * G := rfl
    -- the forcing term carries one spare factor `q`
    have h8 : (E * (1 + E)) ^ 2 * (hk' ^ 2 * w ^ 4 * G ^ 2) * q ≤
        (E * (1 + E) * H) ^ 2 * q := by
      refine mul_le_mul_of_nonneg_right ?_ h3j
      have hweight' : hk' ^ 2 * w ^ 4 ≤ ((3 : ℝ) ^ (s * n)) ^ 2 := by
        rw [hhk, hw, ← Real.rpow_mul_natCast three_pos.le, ← Real.rpow_mul_natCast three_pos.le,
          ← Real.rpow_mul_natCast three_pos.le, ← Real.rpow_add three_pos]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have := mul_nonneg hs.le (Nat.cast_nonneg (α := ℝ) j)
        push_cast
        nlinarith only [this]
      rw [mul_pow (E * (1 + E)), hHG, mul_pow ((3 : ℝ) ^ (s * n))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hweight' (sq_nonneg _))
        (sq_nonneg _)
    have h9 := mul_le_mul_of_nonneg_left h8 (show (0 : ℝ) ≤ 2 * C₁ ^ 2 by positivity)
    linear_combination h9
  -- summing the levels
  have hsum := hasSum_homogErrorS_sq h1mem haQ (s := 3 / 32) (by norm_num) hσ
  set M : ℕ → ℝ := fun j ↦ sSup ((fun P ↦ coarseJ P a σ) '' triadicSubcubes 1 0 n (n - j))
    with hM
  have hM0 : ∀ j, 0 ≤ M j := fun j ↦
    Real.sSup_nonneg (by rintro _ ⟨P, _, rfl⟩; exact coarseJ_nonneg ..)
  have hterm : ∀ j : ℕ, (1 - (3 : ℝ) ^ (-(2 * (3 / 32) : ℝ))) *
      (3 : ℝ) ^ (-(2 * (3 / 32) : ℝ) * j) * M j =
      c⁻¹ * ((3 : ℝ) ^ (-(3 / 16 : ℝ) * j) * M j) := fun j ↦ by
    rw [hc, inv_inv, show -(2 * (3 / 32) : ℝ) = -(3 / 16) by norm_num, mul_assoc]
  have hMsum : ∑ j ∈ Finset.range (N + 1), (3 : ℝ) ^ (-(3 / 16 : ℝ) * j) * M j ≤ c * E16 ^ 2 := by
    have h := hsum.summable.sum_le_tsum (Finset.range (N + 1)) fun j _ ↦ by
      rw [hterm]
      exact mul_nonneg (inv_nonneg.2 hc0.le)
        (mul_nonneg (Real.rpow_nonneg three_pos.le _) (hM0 j))
    rw [hsum.tsum_eq, Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum,
      inv_mul_le_iff₀ hc0] at h
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (homogErrorS_nonneg (by norm_num) ..)
      (homogErrorS_antitone (by norm_num) (by norm_num) ..) 2) hc0.le)
  have htotal : ∑ j ∈ Finset.range (N + 1),
      cubeBesovNegativeVectorDepthSeminorm Q (3 / 32) F j ^ 2 ≤
      (Real.sqrt (2 * c) * C₁ * (E16 * Real.sqrt σ * X + E * (1 + E) * H)) ^ 2 := by
    refine (Finset.sum_le_sum fun j _ ↦ hlevel j).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left hMsum (show 0 ≤ σ * X ^ 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_left (sum_geometric_le (N + 1))
      (sq_nonneg (E * (1 + E) * H))
    rw [← hc] at h2
    refine (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)).trans ?_
    have h3 : 0 ≤ (E16 * Real.sqrt σ * X) * (E * (1 + E) * H) := by positivity
    have h4 : (Real.sqrt (2 * c) * C₁ * (E16 * Real.sqrt σ * X + E * (1 + E) * H)) ^ 2 =
        2 * c * C₁ ^ 2 * (E16 * Real.sqrt σ * X + E * (1 + E) * H) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have h5 : (E16 * Real.sqrt σ * X) ^ 2 + (E * (1 + E) * H) ^ 2 ≤
        (E16 * Real.sqrt σ * X + E * (1 + E) * H) ^ 2 := by
      linear_combination (2 : ℝ) * h3
    have h6 : σ * X ^ 2 * (c * E16 ^ 2) = c * (E16 * Real.sqrt σ * X) ^ 2 := by
      rw [show (E16 * Real.sqrt σ * X) ^ 2 = E16 ^ 2 * Real.sqrt σ ^ 2 * X ^ 2 by ring,
        Real.sq_sqrt hσ.le]
      ring
    rw [h4, h6]
    have h7 := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ 2 * c * C₁ ^ 2 by positivity)
    linear_combination h7
  unfold cubeBesovNegativeVectorPartialSeminormTwo
  exact (Real.sqrt_le_left (by positivity)).2 htotal

end AnomalousScaling
