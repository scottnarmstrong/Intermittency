module

public import AZCondensed.Prelim.Fractional.Besov
public import AZCondensed.Prelim.Fractional.Norms
public import Homogenization.Sobolev.Fractional.EuclideanWspLocalization
public import Homogenization.Sobolev.H1.Definitions
import AZCondensed.Prelim.Necas.LocalPairing
import AZCondensed.Prelim.Necas2.DualPoisson
import AZCondensed.Prelim.Cubes.Geometry
import Homogenization.PDE.DirichletRHS
import Homogenization.Geometry.TriadicCubeTranslation
import Homogenization.Book.Ch01.Theorems.NormScaling
import Homogenization.Deterministic.CoarseCaccioppoli.EnergyBridge.DescendantSummation.Averages
import Homogenization.Sobolev.Foundations.HodgeCubeBridge
import Homogenization.Sobolev.PotentialSolenoidalL2Realization
import Homogenization.Deterministic.ConstantCoefficientDirichletBesov.PublicTheorems
import Mathlib.Analysis.MeanInequalities
import Algsuperdiff.Section5.Support.CubeCarrier

/-! # Full Poisson pairing across a cube partition. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support (normalizedL2On)
open Algsuperdiff.Section5.Support (cubeSetAt_eq_translateSet isOpenBoundedConvexDomain_cubeSetAt)
open scoped ENNReal Pointwise

namespace AZCondensed.Necas

open AZCondensed.Prelim

variable {d : ℕ}

/-- The square mean of the scale-normalized negative Besov norms in (3.8). -/
@[expose] noncomputable def poissonBesovBudget (z : Vec d) (k L : ℤ)
    (F : Vec d → Vec d) : ℝ≥0∞ :=
  (descendantsENNAverage (originCube d k) (k - L).toNat (fun R ↦
    (ENNReal.ofReal ((3 : ℝ) ^ (-(L : ℝ) / 4)) *
      besovNegNorm (1 / 4) (triadicCubeShift R + z) L F) ^ 2)) ^ (1 / 2 : ℝ)

/-- Existence of the zero-trace solution of the Poisson equation with divergence data. -/
theorem exists_poisson_divergence [NeZero d] (z : Vec d) (k : ℤ)
    (F : Vec d → Vec d) (hF : MemVectorL2 (cube z k) F) :
    ∃ v : H10Function (cube z k), ∀ w : H10Function (cube z k),
      (∫ x in cube z k, vecDot (v.grad x) (w.grad x)) =
        ∫ x in cube z k, vecDot (F x) (w.grad x) := by
  let U := cube z k
  have hU : IsOpenBoundedConvexDomain U := isOpenBoundedConvexDomain_cubeSetAt z k
  have : IsFiniteMeasure (volumeMeasureOn U) := hU.isFiniteMeasure_restrict_volume
  obtain ⟨v, hv⟩ :=
    exists_isZeroTraceDirichletRhsWeakSolution_of_potentialZeroTraceClosureRealization
      hF (PotentialSolenoidalL2Data.hasPotentialZeroTraceClosureRealization_of_isOpenBoundedConvexDomain hU)
      (Algsuperdiff.Section5.Support.cubeSetAt_nonempty z k) (isEllipticFieldOn_identityCoeffField (d := d) hU.isOpen.measurableSet)
  refine ⟨v, fun w ↦ ?_⟩
  simpa only [matVecMul_identityCoeffField] using hv w

private theorem avg_mul_le (Q : TriadicCube d) (n : ℕ)
    (a b : TriadicCube d → ℝ≥0∞) :
    descendantsENNAverage Q n (fun R ↦ a R * b R) ≤
      (descendantsENNAverage Q n (fun R ↦ a R ^ 2)) ^ (1 / 2 : ℝ) *
      (descendantsENNAverage Q n (fun R ↦ b R ^ 2)) ^ (1 / 2 : ℝ) := by
  unfold descendantsENNAverage
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [mul_mul_mul_comm, ← ENNReal.rpow_add_of_nonneg (1 / 2) (1 / 2) (by norm_num) (by norm_num),
    show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
  refine mul_le_mul' le_rfl ?_
  simpa only [ENNReal.rpow_two] using
    (ENNReal.inner_le_Lp_mul_Lq (s := descendantsAtDepth Q n) a b Real.HolderConjugate.two_two)

private theorem norm_lintegral (z : Vec d) (R : TriadicCube d) (f : Vec d → ℝ≥0∞) :
    (volume (translateSet z (openCubeSet R)))⁻¹ *
      (∫⁻ y in translateSet z (openCubeSet R), f y) =
      ∫⁻ y, f (y + z) ∂normalizedCubeMeasure R := by
  rw [volume_translateSet_eq, normalizedCubeMeasure, lintegral_smul_measure,
    cubeMeasure, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet,
    (measurePreserving_addRight_restrict_translateSet z (openCubeSet R)).lintegral_comp_emb
      (Homeomorph.addRight z).measurableEmbedding f]
  congr 1
  rw [← ENNReal.ofReal_toReal (volume_openCubeSet_lt_top R).ne, volume_openCubeSet_toReal,
    ENNReal.ofReal_inv_of_pos (cubeVolume_pos R)]

private theorem l2_sq_eq_lintegral (U : Set (Vec d)) (g : Vec d → Vec d)
    (hg : MemVectorL2 U g) (h0 : volume U ≠ 0) (ht : volume U ≠ ∞) :
    ENNReal.ofReal (normalizedL2On U (fun y ↦ euclideanNorm (g y))) ^ 2 =
      (volume U)⁻¹ * ∫⁻ y in U, ENNReal.ofReal (vecNormSq (g y)) := by
  have hI : IntegrableOn (fun y ↦ vecNormSq (g y)) U := integrableOn_vecDot_of_memVectorL2 hg hg
  unfold normalizedL2On volumeAverage
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
  simp_rw [euclideanNorm_sq]
  rw [Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      (integral_nonneg fun y ↦ vecNormSq_nonneg (g y))),
    ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg),
    ofReal_integral_eq_lintegral_ofReal hI
      (Filter.Eventually.of_forall fun y ↦ vecNormSq_nonneg (g y))]
  congr 1
  rw [ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos h0 ht), ENNReal.ofReal_toReal ht]

private theorem mixed_restriction (z : Vec d) (Q : TriadicCube d) (n : ℕ) (L : ℤ)
    (g : Vec d → Vec d) (hg : MemVectorL2 (translateSet z (openCubeSet Q)) g) :
    (descendantsENNAverage Q n (fun R ↦
      fracFullNorm L (translateSet z (openCubeSet R)) g ^ 2)) ^ (1 / 2 : ℝ) ≤
      fracFullNorm L (translateSet z (openCubeSet Q)) g := by
  let U (R : TriadicCube d) := translateSet z (openCubeSet R)
  let a (R : TriadicCube d) := ENNReal.ofReal (normalizedL2On (U R) (fun y ↦ euclideanNorm (g y)))
  let b (R : TriadicCube d) := ENNReal.ofReal ((3 : ℝ) ^ ((L : ℝ) / 4)) * fracSeminorm (1 / 4) (U R) g
  have hsub (R : TriadicCube d) (hR : R ∈ descendantsAtDepth Q n) : U R ⊆ U Q := by
    rintro y ⟨x, hx, rfl⟩
    exact ⟨x, openCubeSet_subset_of_mem_descendantsAtDepth hR hx, rfl⟩
  have hsq (R : TriadicCube d) (h : MemVectorL2 (U R) g) :
      a R ^ 2 = ∫⁻ y, ENNReal.ofReal (vecNormSq (g (y + z))) ∂normalizedCubeMeasure R := by
    rw [l2_sq_eq_lintegral _ _ h, norm_lintegral]
    · dsimp [U]; rw [volume_translateSet_eq]
      exact (ENNReal.toReal_ne_zero.1 (by rw [volume_openCubeSet_toReal]; exact (cubeVolume_pos R).ne')).1
    · dsimp [U]; rw [volume_translateSet_eq]
      exact (volume_openCubeSet_lt_top R).ne
  have hL : descendantsENNAverage Q n (fun R ↦ a R ^ 2) = a Q ^ 2 := by
    calc
      _ = descendantsENNAverage Q n (fun R ↦
          ∫⁻ y, ENNReal.ofReal (vecNormSq (g (y + z))) ∂normalizedCubeMeasure R) := by
        unfold descendantsENNAverage
        congr 1
        exact Finset.sum_congr rfl fun R hR ↦ hsq R (hg.mono_measure (Measure.restrict_mono_set _ (hsub R hR)))
      _ = _ := by rw [descendantsENNAverage_lintegral_normalizedCubeMeasure_eq, hsq Q hg]
  let K := fun y w ↦ ENNReal.ofReal (vecNormSq (g y - g w)) *
    ENNReal.ofReal (euclideanDist y w) ^ (-((d : ℝ) + 2 * (1 / 4)))
  have hb (R : TriadicCube d) : b R ^ 2 = ENNReal.ofReal ((3 : ℝ) ^ ((L : ℝ) / 4)) ^ 2 *
      (∫⁻ y, (∫⁻ w in U R, K (y + z) w) ∂normalizedCubeMeasure R) := by
    dsimp [b]
    rw [mul_pow, fracSeminorm, show (1 / 2 : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num,
      ENNReal.rpow_inv_natCast_pow (by decide), norm_lintegral]
  have hS : descendantsENNAverage Q n (fun R ↦ b R ^ 2) ≤ b Q ^ 2 := by
    simp_rw [hb]
    unfold descendantsENNAverage
    rw [← Finset.mul_sum, mul_left_comm, ← descendantsENNAverage,
      ← descendantsENNAverage_lintegral_normalizedCubeMeasure_eq Q n (fun y ↦ ∫⁻ w in U Q, K (y + z) w)]
    unfold descendantsENNAverage
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl
      (Finset.sum_le_sum fun R hR ↦ lintegral_mono fun y ↦ lintegral_mono_set (hsub R hR)))
  change (descendantsENNAverage Q n (fun R ↦ (a R + b R) ^ 2)) ^ (1 / 2 : ℝ) ≤ a Q + b Q
  have hM : (descendantsENNAverage Q n (fun R ↦ (a R + b R) ^ 2)) ^ (1 / 2 : ℝ) ≤
      (descendantsENNAverage Q n (fun R ↦ a R ^ 2)) ^ (1 / 2 : ℝ) +
      (descendantsENNAverage Q n (fun R ↦ b R ^ 2)) ^ (1 / 2 : ℝ) := by
    unfold descendantsENNAverage
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rw [← mul_add]
    refine mul_le_mul' le_rfl ?_
    simpa only [ENNReal.rpow_two] using
      (ENNReal.Lp_add_le (descendantsAtDepth Q n) a b (p := 2) (by norm_num))
  have hroot (r : ℝ≥0∞) : (r ^ 2) ^ (1 / 2 : ℝ) = r := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [hL, hroot] at hM
  exact hM.trans (add_le_add le_rfl ((ENNReal.rpow_le_rpow hS (by norm_num)).trans_eq (hroot _)))

private theorem avg_pairing_bound (z : Vec d) (k L : ℤ) (hL : L ≤ k)
    (F G : Vec d → Vec d) (hF : MemVectorL2 (cube z k) F) (hG : MemVectorL2 (cube z k) G)
    (hGfin : fracSeminorm (1 / 4) (cube z k) G ≠ ∞)
    (C : ℝ)
    (hpair : ∀ (y : Vec d), MemVectorL2 (cube y L) F → MemVectorL2 (cube y L) G →
      fracSeminorm (1 / 4) (cube y L) G ≠ ∞ →
      ENNReal.ofReal |volumeAverage (cube y L) (fun x ↦ vecDot (F x) (G x))| ≤
        ENNReal.ofReal C * ENNReal.ofReal ((3 : ℝ) ^ (-(L : ℝ) / 4)) *
          besovNegNorm (1 / 4) y L F * fracFullNorm L (cube y L) G) :
    ENNReal.ofReal |volumeAverage (cube z k) (fun x ↦ vecDot (F x) (G x))| ≤
      ENNReal.ofReal C * poissonBesovBudget z k L F * fracFullNorm L (cube z k) G := by
  let Q := originCube d k
  let n := (k - L).toNat
  let U (R : TriadicCube d) := translateSet z (openCubeSet R)
  have hQ : cube z k = U Q := cubeSetAt_eq_translateSet z k
  have hsub (R : TriadicCube d) (hR : R ∈ descendantsAtDepth Q n) : U R ⊆ cube z k := by
    rw [hQ]
    rintro y ⟨x, hx, rfl⟩
    exact ⟨x, openCubeSet_subset_of_mem_descendantsAtDepth hR hx, rfl⟩
  have hU (R : TriadicCube d) (hR : R ∈ descendantsAtDepth Q n) : U R = cube (triadicCubeShift R + z) L := by
    have hs := scale_eq_sub_of_mem_descendantsAtDepth hR
    change R.scale = k - (n : ℤ) at hs
    have hs' : R.scale = L := by dsimp [n] at hs; omega
    change translateSet z (openCubeSet R) = Algsuperdiff.Section5.Support.cubeSetAt (triadicCubeShift R + z) L
    rw [cubeSetAt_eq_translateSet, ← hs', ← translateSet_translateSet,
      ← openCubeSet_eq_translateSet_originCube_of_triadicCube]
  let a (R : TriadicCube d) := ENNReal.ofReal ((3 : ℝ) ^ (-(L : ℝ) / 4)) *
    besovNegNorm (1 / 4) (triadicCubeShift R + z) L F
  let b (R : TriadicCube d) := fracFullNorm L (U R) G
  have hGQ : MemVectorL2 (U Q) G := hQ ▸ hG
  have hb := mixed_restriction z Q n L G hGQ
  change (descendantsENNAverage Q n (fun R ↦ b R ^ 2)) ^ (1 / 2 : ℝ) ≤ fracFullNorm L (U Q) G at hb
  rw [← hQ] at hb
  have hfin : fracFullNorm L (cube z k) G ≠ ∞ := by
    unfold fracFullNorm
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hGfin⟩
  have hlocal (R : TriadicCube d) (hR : R ∈ descendantsAtDepth Q n) :
      ENNReal.ofReal |volumeAverage (U R) (fun x ↦ vecDot (F x) (G x))| ≤
        ENNReal.ofReal C * (a R * b R) := by
    have hbr : b R ≠ ∞ := by
      intro he
      have hsum : ∑ S ∈ descendantsAtDepth Q n, b S ^ 2 = ∞ := by
        apply top_le_iff.mp
        have h := Finset.single_le_sum (f := fun S ↦ b S ^ 2) (fun _ _ ↦ zero_le) hR
        rw [he, ENNReal.top_pow (by decide : (2 : ℕ) ≠ 0)] at h
        exact h
      change (descendantsENNAverage Q n (fun R ↦ b R ^ 2)) ^ (1 / 2 : ℝ) ≤ _ at hb
      rw [descendantsENNAverage, hsum, ENNReal.mul_top (by simp), ENNReal.top_rpow_of_pos (by norm_num)] at hb
      exact hfin (top_le_iff.mp hb)
    have hsemi : fracSeminorm (1 / 4) (U R) G ≠ ∞ := by
      intro he
      apply hbr
      unfold b fracFullNorm
      rw [he, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne', add_top]
    have hF' := hF.mono_measure (Measure.restrict_mono_set _ (hsub R hR))
    have hG' := hG.mono_measure (Measure.restrict_mono_set _ (hsub R hR))
    rw [hU R hR] at hF' hG' hsemi ⊢
    have h := hpair _ hF' hG' hsemi
    dsimp [a, b]
    rw [hU R hR]
    exact h.trans_eq (by ac_rfl)
  let f := fun x ↦ vecDot (F x) (G x)
  let f' := fun x ↦ f (x + z)
  have havg (R : TriadicCube d) :
      volumeAverage (U R) f = cubeAverage R f' := by
    rw [Homogenization.Book.Ch01.volumeAverage_translateSet_eq_comp_addRight]
    simp [cubeAverage, volumeAverage, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet,
      volume_openCubeSet_eq_volume_cubeSet, f']
  have hf : IntegrableOn f' (cubeSet Q) := by
    rw [IntegrableOn, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
    have hi := integrableOn_vecDot_of_memVectorL2 hF hG
    rw [hQ] at hi
    exact (measurePreserving_addRight_restrict_translateSet z (openCubeSet Q)).integrable_comp_of_integrable hi
  have hA := abs_cubeAverage_le_descendantsAverage_abs_cubeAverage_of_integrableOn Q n f' hf
  have hA' : ENNReal.ofReal |volumeAverage (cube z k) f| ≤
      descendantsENNAverage Q n (fun R ↦ ENNReal.ofReal |volumeAverage (U R) f|) := by
    rw [hQ, havg]
    refine (ENNReal.ofReal_le_ofReal hA).trans_eq ?_
    unfold descendantsAverage descendantsENNAverage
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos
      (Nat.cast_pos.2 (Finset.card_pos.2 (descendantsAtDepth_nonempty Q n))),
      ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
    simp_rw [havg]
  refine hA'.trans ?_
  calc
    _ ≤ descendantsENNAverage Q n (fun R ↦ ENNReal.ofReal C * (a R * b R)) := by
      unfold descendantsENNAverage
      exact mul_le_mul' le_rfl (Finset.sum_le_sum hlocal)
    _ = ENNReal.ofReal C * descendantsENNAverage Q n (fun R ↦ a R * b R) := by
      unfold descendantsENNAverage
      rw [← Finset.mul_sum, mul_left_comm]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul' le_rfl ((avg_mul_le Q n a b).trans (mul_le_mul' le_rfl hb))

/-- Equation (3.8). The normalized Poisson pairing is controlled by the centered mixed norm and the
square-mean of the scale-normalized negative Besov norms. -/
theorem exists_abs_poisson_pairing_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (k L : ℤ), L ≤ k →
      ∀ (F φ : Vec d → Vec d) (v : H10Function (cube z k)),
        MemVectorL2 (cube z k) F → MemVectorL2 (cube z k) φ →
        fracSeminorm (1 / 4) (cube z k) φ ≠ ∞ →
        (∀ w : H10Function (cube z k),
          (∫ x in cube z k, vecDot (v.grad x) (w.grad x)) =
            ∫ x in cube z k, vecDot (F x) (w.grad x)) →
        ENNReal.ofReal |volumeAverage (cube z k) (fun x ↦ vecDot (v.grad x) (φ x))| ≤
          ENNReal.ofReal C * fracFullNorm L (cube z k) (fun x ↦ φ x - volumeAverageVec (cube z k) φ) *
            poissonBesovBudget z k L F := by
  obtain ⟨C, hC, hc⟩ := exists_abs_local_pairing_le d
  obtain ⟨D, hD, hd⟩ := exists_dual_poisson_fractional_bound d
  refine ⟨C * D, mul_pos hC hD, ?_⟩
  intro z k L hL F φ v hF hφ hsemi hv
  obtain ⟨ψ, hψ⟩ := exists_poisson_divergence z k φ hφ
  obtain ⟨he₁, he₂, hbound, hfin⟩ := hd z k L hL F φ v ψ hF hφ hsemi hv hψ
  rw [he₁, he₂]
  have h := avg_pairing_bound z k L hL F ψ.grad hF ψ.toH1Function.grad_memVectorL2 hfin C
    (fun y hf hg hs ↦ hc y L F ψ.grad hf hg hs)
  refine h.trans ((mul_le_mul' le_rfl hbound).trans_eq ?_)
  rw [ENNReal.ofReal_mul hC.le]
  ac_rfl

end AZCondensed.Necas
