module

public import AnomalousScaling.TwoLevel.Defs.Error
public import AnomalousScaling.Prelim.Defs.Size
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.Section4.Support.NormalizedL2
public import Algsuperdiff.Section4.Support.AffineExcess
import AnomalousScaling.TwoLevel.Descent.Harmonic
import AnomalousScaling.TwoLevel.ChainA.Boxes
import AnomalousScaling.TwoLevel.IterSeq.Basic
import AnomalousScaling.TwoLevel.Defs.ShellBand
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Prelim.HomogDet.HarmonicApprox
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.TwoLevel.Defs.Pythagoras
import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.LocalStability.Chain.OneCube
import AnomalousScaling.LocalStability.Pair.Dual
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import Algsuperdiff.Section4.Provider.ExcessDecay.AntisymmetricShift
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepWeylRepresentative
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepOddValue

/-!
# The deterministic part of the descent from the child to the grandchild

The proof of AZ Lemma `l.two.descent` (`sections/09-two-levels.tex:329-352`) for a fixed
realization: one step of excess decay on the cubes `V_l = z + □_l` through the harmonic
approximation, the iteration of Lemma `l.two.chain`(a) after normalization by `𝔡`, volume
comparison from the child off the good event, and the forced Caccioppoli inequality for the
energies. The comparison errors are `ℰ_{1/32}(V_l; L)`.

Here the harmonic approximation (ABK26 Lemma 2.9 type) replaces the combination of Lemma
`l.two.chain`(c) with the Caccioppoli inequality, and the iteration rate is `ϑ = 3^{-4/5}`.
-/

public section

open MeasureTheory Homogenization InnerProductSpace
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg vecNorm_sq_eq_vecNormSq)
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

/-- The field `a_L - (k_L - k_l)_{z+□_l}` of the comparison on `z + □_l`. -/
private theorem descent_shifted_field [NeZero d] (M : ABKModel d) (ω : ℤ → ShellField d)
    (z : Vec d) (l L : ℤ) :
    ∃ H : Mat d, matTranspose H = -H ∧
      IsUniformlyElliptic (cube z l) (fun y ↦ coeffField M.nu L ω y - H) ∧
      (∀ y ζ, vecDot ζ (matVecMul (coeffField M.nu L ω y - H) ζ) = M.nu * vecNormSq ζ) ∧
      (l ≤ L → ∀ s, homogErrorS s 1 z l (fun y ↦ coeffField M.nu L ω y - H) (sigmaBar M l) =
        cubeError M s z l L ω) := by
  set H : Mat d := volumeAverageMat (cube z l) (shellBand ω l L) with hHdef
  have hH : matTranspose H = -H := by
    ext i j
    have hsk y : shellBand ω l L y j i = -shellBand ω l L y i j :=
      congrFun (congrFun (matTranspose_shellBand ω l L y) i) j
    change volumeAverage (cube z l) (fun y ↦ shellBand ω l L y j i) =
      -volumeAverage (cube z l) (fun y ↦ shellBand ω l L y i j)
    simp only [volumeAverage, hsk, integral_neg, mul_neg]
  have hnH : matTranspose (-H) = -(-H) := by
    rw [show matTranspose (-H) = -matTranspose H from Matrix.transpose_neg H, hH]
  have : IsFiniteMeasure (volume.restrict (cube z l)) :=
    isFiniteMeasure_restrict.2 (compare_cube_domain z l).2.2.1
  refine ⟨H, hH, ?_, fun y ζ ↦ ?_, fun hl s ↦ ?_⟩
  · have h : IsUniformlyElliptic (cube z l) (coeffField M.nu L ω) :=
      coeffField_isUniformlyElliptic M.nu_pos L ω
        (compare_cube_domain z l).1.isBoundedDomain.isBounded
    simpa only [sub_eq_add_neg] using h.add_constant_skew hnH
  · have hsymm : symmPart (coeffField M.nu L ω y - H) = M.nu • (1 : Mat d) := by
      refine (symmPart_sub_const_of_skew hH _).trans ?_
      ext i j
      simp only [symmPart, coeffField_add_swap, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [← vecDot_matVecMul_symmPart, hsymm,
      show matVecMul (M.nu • (1 : Mat d)) ζ = M.nu • ζ from matVecMul_scalarMatrix M.nu ζ]
    exact dotProduct_smul M.nu ζ ζ
  · simp only [cubeError, ite_eq_left hl, min_eq_left hl, ← hHdef]

/-- The two relations between the oscillation, the excess and the slope of the fit on a cube. -/
private theorem descent_fit {z : Vec d} {l : ℤ} {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (cube z l))) :
    let ξ := affineSlope (cube z l) (isBox_cube z l).affineDomain (hf.toLp f)
    affineExcessScaled l (cube z l) f ≤ cubeOscillation (cube z l) l f ∧
      vecNorm ξ ≤ 14 * cubeOscillation (cube z l) l f ∧
      cubeOscillation (cube z l) l f ≤ affineExcessScaled l (cube z l) f + vecNorm ξ := by
  intro ξ
  obtain ⟨c, hmin⟩ := affineMinimizer_toLp (isBox_cube z l).affineDomain hf
  obtain ⟨hbelow, habove⟩ := two_pyth (isBox_cube z l) hf hmin
  have hE : 0 ≤ affineExcessScaled l (cube z l) f :=
    mul_nonneg (zpow_nonneg three_pos.le _) (affineExcessRaw_nonneg _ _)
  have hM : 0 ≤ cubeOscillation (cube z l) l f :=
    mul_nonneg (zpow_nonneg three_pos.le _) (normalizedL2On_nonneg _ _)
  rw [← vecNorm_sq_eq_vecNormSq] at hbelow habove
  change _ + vecNorm ξ ^ 2 / 192 ≤ _ at hbelow
  change _ ≤ _ + vecNorm ξ ^ 2 / 12 at habove
  have hξ := vecNorm_nonneg ξ
  refine ⟨?_, ?_, ?_⟩
  · exact le_of_sq_le_sq (by nlinarith only [hbelow, sq_nonneg (vecNorm ξ)]) hM
  · refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) hM)
    nlinarith only [hbelow, sq_nonneg (affineExcessScaled l (cube z l) f),
      sq_nonneg (cubeOscillation (cube z l) l f)]
  · refine le_of_sq_le_sq ?_ (add_nonneg hE hξ)
    nlinarith only [habove, sq_nonneg (vecNorm ξ), mul_nonneg hE hξ]

/-- A forcing with finite Hölder seminorm on a cube is square integrable there. -/
private theorem descent_memL2 {w : Vec d} {L : ℤ} {g : Vec d → Vec d}
    (hg : holderHalfSeminorm (cube w L) g ≠ ∞) : MemVectorL2 (cube w L) g := by
  have hlt : holderHalfSeminorm (cube w L) g < ∞ := hg.lt_top
  rw [holderHalfSeminorm, iInf_lt_iff] at hlt
  obtain ⟨g', hg'⟩ := hlt
  rw [iInf_lt_iff] at hg'
  obtain ⟨hae, hsup⟩ := hg'
  set H := (holderHalfSup (cube w L) g').toReal with hH
  have h : MemVectorL2 (cube w L) g' := by
    refine LocalStability.memVectorL2_cube_of_holderHalf (H := H) fun y hy x hx ↦ ?_
    rcases eq_or_ne y x with rfl | hne
    · have h0 : vecNorm (0 : Vec d) = 0 := by simp [vecNorm]
      rw [sub_self, sub_self, h0, Real.zero_rpow (by norm_num), mul_zero]
    have hpos : 0 < vecNorm (y - x) := by
      refine (vecNorm_nonneg _).lt_of_ne fun h ↦ hne (sub_eq_zero.1 ?_)
      have h' : vecNormSq (y - x) = 0 := by rw [← vecNorm_sq_eq_vecNormSq, ← h]; ring
      exact (dotProduct_self_eq_zero).1 h'
    have hle : ENNReal.ofReal (vecNorm (g' y - g' x) / vecNorm (y - x) ^ (1 / 2 : ℝ)) ≤
        holderHalfSup (cube w L) g' :=
      le_iSup₂_of_le y hy (le_iSup₂_of_le x hx le_rfl)
    have h' := (ENNReal.ofReal_le_iff_le_toReal hsup.ne).1 hle
    rwa [div_le_iff₀ (Real.rpow_pos_of_pos hpos _)] at h'
  exact MemLp.ae_eq (f := g') (by
    filter_upwards [hae] with y hy
    exact hy) h

/-- The geometric bound for the forcing contributions along the chain. -/
private theorem descent_geom_sum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {a L : ℤ}
    (I : Finset ℤ) (hI : ∀ l ∈ I, a ≤ L - l) (ha : 0 ≤ a) :
    ∑ l ∈ I, q ^ (L - l) ≤ (1 - q)⁻¹ := by
  have hinj : Set.InjOn (fun l : ℤ ↦ (L - l).toNat) I := by
    intro x hx y hy h
    have h1 := hI x hx
    have h2 := hI y hy
    simp only at h
    omega
  have hsum : ∑ l ∈ I, q ^ (L - l) = ∑ n ∈ I.image (fun l ↦ (L - l).toNat), q ^ n := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have h1 := hI l hl
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  rw [hsum, ← tsum_geometric_of_lt_one hq0 hq1]
  exact (summable_geometric_of_lt_one hq0 hq1).sum_le_tsum _ fun n _ ↦ pow_nonneg hq0 n

/-- One step of excess decay on `z + □_l` for a forced solution (`09:333-338`). -/
private theorem descent_one_step (d : ℕ) [NeZero d] :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ b₀ : ℕ, 3 ≤ b₀ ∧ ∀ b : ℕ, b₀ ≤ b → ∃ B : ℝ, 0 ≤ B ∧
      ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (z : Vec d) (l L : ℤ), l ≤ L →
      cubeError M (1 / 32) z l L ω ≤ 1 / 256 →
      ∀ g : Vec d → Vec d, MemVectorL2 (cube z l) g → fracSeminorm (1 / 4) (cube z l) g ≠ ∞ →
      ∀ f : H1Function (cube z l),
        IsDivFormWeakSolutionOn (coeffField M.nu L ω) (cube z l) f g →
        affineExcessScaled (l - b) (cube z (l - b)) f.toFun ≤
          A * (3 : ℝ) ^ (-(b : ℤ)) * affineExcessScaled l (cube z l) f.toFun +
            B * (cubeError M (1 / 32) z l L ω * cubeOscillation (cube z l) l f.toFun +
              (sigmaBar M l)⁻¹ * ((3 : ℝ) ^ ((1 / 4 : ℝ) * l) *
                (fracSeminorm (1 / 4) (cube z l) g).toReal)) := by
  obtain ⟨C, hC, k₀, hstep⟩ := exists_descent_excess_step d
  obtain ⟨K, hK, happrox⟩ := exists_harmonicApprox_rotCube d
  set V : ℝ := (3 : ℝ) ^ (2 : ℤ) * Real.sqrt (((3 : ℝ) ^ 2) ^ d) with hV
  have hV0 : 0 ≤ V := by positivity
  refine ⟨C * 9 * V, by positivity, max k₀ 1 + 2, by omega, fun b hb ↦ ?_⟩
  set k : ℕ := b - 2 with hk
  set P : ℝ := C + (3 : ℝ) ^ k * Real.sqrt (((3 : ℝ) ^ k) ^ d) with hP
  have hP0 : 0 ≤ P := by positivity
  refine ⟨P * 9 * K * 4 ^ 6, by positivity, fun M ω z l L hlL hE g hg hfin f hf ↦ ?_⟩
  obtain ⟨H, hH, hell, -, herr⟩ := descent_shifted_field M ω z l L
  set a : CoeffField d := fun y ↦ coeffField M.nu L ω y - H with ha
  set ε := cubeError M (1 / 32) z l L ω with hε
  have hone : rotCube (1 : Mat d) z l = cube z l := compare_rotCube_one z l
  have hsol : IsDivFormWeakSolutionOn a (cube z l) f g :=
    isDivFormWeakSolutionOn_sub_const_of_skew hH hf
  have herr' : homogError ((1 / 4 : ℝ) / 8) .infinity (.finite 2) 1 z l a (sigmaBar M l) = ε := by
    rw [show (1 / 4 : ℝ) / 8 = 1 / 32 by norm_num]
    exact herr hlL _
  have hσ : 0 < sigmaBar M l := (Annealed.sigmaBar M l).2
  have key := happrox 1 (one_mem _) z l a
  rw [hone] at key
  obtain ⟨v, hv, hdist⟩ := key hell (sigmaBar M l) hσ (1 / 4) (by norm_num) le_rfl g hg hfin f
    hsol (by rw [herr']; exact hE.trans_eq (by norm_num))
  specialize hdist (volumeAverage (cube z l) f.toFun)
  rw [herr'] at hdist
  have h0cube : openCubeSet (originCube d (l - 2)) = cube 0 (l - 2) := (cube_zero_eq _).symm
  obtain ⟨vc, hvc, hvae⟩ := exists_harmonicRepresentative_full
    (isOpen_openCubeSet (originCube d (l - 2))) hv
  set F : Vec d → ℝ := fun y ↦ f.toFun (y + z) with hF
  have hmv (y : Vec d) : matVecMul (1 : Mat d) (y + z) = y + z := Matrix.one_mulVec _
  simp only [hmv] at hdist
  have hsubz : cube z (l - 2) ⊆ cube z l := compare_cube_mono z (by omega)
  have hFmem : MemLp F 2 (volume.restrict (cube 0 (l - 2))) := by
    have hpre := preimage_rigid_rotCube (one_mem (Matrix.orthogonalGroup (Fin d) ℝ)) z 0 (l - 2)
    rw [add_zero, compare_rotCube_one] at hpre
    simp only [hmv] at hpre
    rw [← hpre]
    exact (f.memL2.mono_measure (Measure.restrict_mono hsubz le_rfl)).comp_measurePreserving
      ((measurePreserving_add_right volume z).restrict_preimage
        (isBox_cube z (l - 2)).measurableSet)
  have haeq0 : (fun y ↦ F y - v.toFun y)
      =ᵐ[volume.restrict (openCubeSet (originCube d (l - 2)))] fun y ↦ F y - vc y := by
    filter_upwards [ae_restrict_of_ae hvae,
      ae_restrict_mem (isOpen_openCubeSet (originCube d (l - 2))).measurableSet] with y hy hyW
    rw [hy, Set.indicator_of_mem hyW]
  have hvmem : MemLp v.toFun 2 (volume.restrict (cube 0 (l - 2))) := h0cube ▸ v.memL2
  have hFv : MemLp (fun y ↦ F y - vc y) 2 (volume.restrict (cube 0 (l - 2))) :=
    (hFmem.sub hvmem).ae_eq (by rw [← h0cube]; exact haeq0)
  have h := hstep 0 (l - 2) k (by omega) F vc (h0cube ▸ hvc) hFmem hFv
  have hj : l - 2 - (k : ℤ) = l - b := by omega
  rw [hj] at h
  have htr (j : ℤ) : affineExcessScaled j (cube 0 j) F = affineExcessScaled j (cube z j) f.toFun :=
    congrArg ((3 : ℝ) ^ (-j) * ·) (descent_excess_translate z j f.toFun)
  rw [htr, htr] at h
  have hvol : affineExcessScaled (l - 2) (cube z (l - 2)) f.toFun ≤
      V * affineExcessScaled l (cube z l) f.toFun := by
    refine (excess_le_of_subset_box (isBox_cube z l) (isBox_cube z (l - 2)) hsubz
      f.memL2).trans_eq ?_
    rw [chain_volume_cube, chain_volume_cube, ← div_pow,
      ← zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), sub_sub_cancel, hV]
    rfl
  have h3k : (3 : ℝ) ^ (-(k : ℤ)) = 9 * (3 : ℝ) ^ (-(b : ℤ)) := by
    rw [show -(k : ℤ) = 2 + -(b : ℤ) by omega, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num
  have h3l : (3 : ℝ) ^ (-(l - 2)) = 9 * (3 : ℝ) ^ (-l) := by
    rw [show -(l - 2) = 2 + -l by ring, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num
  set G := (3 : ℝ) ^ ((1 / 4 : ℝ) * l) * (fracSeminorm (1 / 4) (cube z l) g).toReal with hG
  have hG0 : 0 ≤ G := mul_nonneg (Real.rpow_nonneg three_pos.le _) ENNReal.toReal_nonneg
  have hMo : 0 ≤ cubeOscillation (cube z l) l f.toFun :=
    mul_nonneg (zpow_nonneg three_pos.le _) (normalizedL2On_nonneg _ _)
  have hε0 : 0 ≤ ε := by
    rw [← herr']
    exact homogErrorS_nonneg (by norm_num) 1 z l a _
  have hd2 : (3 : ℝ) ^ (-l) * normalizedL2On (cube 0 (l - 2)) (fun y ↦ F y - vc y) ≤
      K * 4 ^ 6 * (ε * cubeOscillation (cube z l) l f.toFun + (sigmaBar M l)⁻¹ * G) := by
    have hneg (n : ℕ) : (1 / 4 : ℝ) ^ (-(n : ℝ)) = 4 ^ n := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow, inv_inv]
    have h4 : (1 / 4 : ℝ) ^ (-4 : ℝ) = 4 ^ 4 := by exact_mod_cast hneg 4
    have h6 : (1 / 4 : ℝ) ^ (-6 : ℝ) = 4 ^ 6 := by exact_mod_cast hneg 6
    have hcongr : normalizedL2On (cube 0 (l - 2)) (fun y ↦ F y - vc y) =
        normalizedL2On (openCubeSet (originCube d (l - 2))) (fun y ↦ F y - v.toFun y) :=
      (congrArg (fun U ↦ normalizedL2On U (fun y ↦ F y - vc y)) h0cube.symm).trans
        (normalizedL2On_congr_ae haeq0).symm
    rw [hcongr]
    rw [h4, h6] at hdist
    refine hdist.trans ?_
    change K * (4 ^ 4 * ε * cubeOscillation (cube z l) l f.toFun +
      4 ^ 6 * (sigmaBar M l)⁻¹ * G) ≤ _
    rw [mul_assoc K (4 ^ 6)]
    refine mul_le_mul_of_nonneg_left ?_ hK.le
    have h1 : 0 ≤ ε * cubeOscillation (cube z l) l f.toFun := mul_nonneg hε0 hMo
    linear_combination (4 ^ 6 - 4 ^ 4 : ℝ) * h1
  refine h.trans (add_le_add ?_ ?_)
  · rw [h3k]
    refine (mul_le_mul_of_nonneg_left hvol (by positivity)).trans_eq ?_
    ring
  · rw [h3l]
    refine (mul_le_mul_of_nonneg_left (show 9 * (3 : ℝ) ^ (-l) *
      normalizedL2On (cube 0 (l - 2)) (fun y ↦ F y - vc y) ≤
        9 * (K * 4 ^ 6 * (ε * cubeOscillation (cube z l) l f.toFun + (sigmaBar M l)⁻¹ * G)) by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hd2 (by norm_num)) hP0).trans_eq ?_
    ring

/-- **The descent for one realization** (AZ Lemma `l.two.descent`, `09:329-352`). With
`ε_l = ℰ_{1/32}(z+□_l; L)`, `S = ∑_{L' ≤ l < L} ε_l` and `T` the volume factor on the bad event
`{S > t}`: the oscillations and energies on `V_l`, `L' ≤ l ≤ L-3`, are at most
`C Λ (1+S)^6 (1+T) 𝔡`, and `E(f, V_{L'}) ≤ C (ϑ^{L-L'} + ∑ ϑ^{l-L'} ε_l + T) 𝔡` with
`ϑ = 3^{-4/5}`. -/
theorem exists_descent_deterministic (d : ℕ) [NeZero d] :
    ∃ t C : ℝ, 0 < t ∧ 1 ≤ C ∧ ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (w z : Vec d)
      (L' L : ℤ) (γ σc Λ : ℝ), γ ≤ 1 / 256 → L' < L → (∀ l ≤ L - 1, cube z l ⊆ cube w L) →
      0 < σc → 1 ≤ Λ → (∀ l, L' ≤ l → l ≤ L - 1 → sigmaBar M l ≤ Λ ^ 2 * σc) →
      ∀ (f : H1Function (cube w L)) (g₀ : Vec d → Vec d) (𝔡 : ℝ), 0 < 𝔡 →
      cubeOscillation (cube w L) L f.toFun ≤ 𝔡 →
      IsDivFormWeakSolutionOn (coeffField M.nu L ω) (cube w L) f g₀ →
      (∀ (x : Vec d) (l : ℤ), cube x l ⊆ cube w L → l ≤ L →
        sizeDelta (sigmaBar M) l (cube x l) g₀ ≤
          ENNReal.ofReal (𝔡 * (3 : ℝ) ^ (-((7 / 8 - γ) * ((L - l : ℤ) : ℝ))))) →
      let ε := fun l ↦ cubeError M (1 / 32) z l L ω
      let S := ∑ l ∈ Finset.Ico L' L, ε l
      let T := if t < S then (3 : ℝ) ^ (((L : ℝ) - L') * ((d : ℝ) + 2) / 2) else 0
      (∀ l, L' ≤ l → l ≤ L - 3 →
        cubeOscillation (cube z l) l f.toFun + σc ^ (-(1 / 2 : ℝ)) * Real.sqrt M.nu *
            normalizedL2On (cube z l) (fun y ↦ vecNorm (f.grad y)) ≤
          C * Λ * (1 + S) ^ 6 * (1 + T) * 𝔡) ∧
      affineExcessScaled L' (cube z L') f.toFun ≤
        C * (((3 : ℝ) ^ (-(4 / 5) : ℝ)) ^ (L - L') +
          (∑ l ∈ Finset.Ico L' L, ((3 : ℝ) ^ (-(4 / 5) : ℝ)) ^ (l - L') * ε l) + T) * 𝔡 := by
  set θ : ℝ := (3 : ℝ) ^ (-(4 / 5) : ℝ) with hθ
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos three_pos _
  have hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  obtain ⟨A, hA, b₀, hb₀, hstep⟩ := descent_one_step d
  -- the number of scales in one step of the iteration
  have h35 : (1 : ℝ) < (3 : ℝ) ^ (1 / 5 : ℝ) :=
    Real.one_lt_rpow (by norm_num) (by norm_num)
  obtain ⟨b₁, hb₁⟩ := pow_unbounded_of_one_lt (2 * A) h35
  set b : ℕ := max b₀ b₁ with hb
  have hAb : A * (3 : ℝ) ^ (-(b : ℤ)) ≤ θ ^ b / 2 := by
    have h1 : 2 * A ≤ ((3 : ℝ) ^ (1 / 5 : ℝ)) ^ b :=
      hb₁.le.trans (pow_le_pow_right₀ h35.le (le_max_right _ _))
    have h2 : θ ^ b = ((3 : ℝ) ^ (1 / 5 : ℝ)) ^ b * (3 : ℝ) ^ (-(b : ℤ)) := by
      rw [hθ, ← Real.rpow_intCast, ← Real.rpow_mul_natCast (by norm_num),
        ← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_add three_pos]
      congr 1
      push_cast
      ring
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_right h1 (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (-(b : ℤ)))
    linarith only [h3]
  obtain ⟨B, hB, hstep⟩ := hstep b (le_max_left _ _)
  obtain ⟨Cf, hCf, hfrac⟩ := fracSeminorm_le_holderHalfSeminorm d
  obtain ⟨Ce, hCe, henergy⟩ := LocalStability.exists_chain_energy_le_oscillation d
  set B' : ℝ := max 1 (B * (1 + Cf)) with hB'
  have hB'1 : 1 ≤ B' := le_max_left _ _
  have hB'0 : 0 < B' := one_pos.trans_le hB'1
  set t : ℝ := min (1 / 256) (θ ^ b / (2 * B')) with ht
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos (pow_pos hθ0 _) (by positivity))
  obtain ⟨C', hC', hiter⟩ := exists_iterSeq_bound b (by omega) θ hθ0 hθ1
    (3 * Real.sqrt (12 ^ d)) (42 * Real.sqrt (12 ^ d))
  have hC'0 : 0 < C' := one_pos.trans_le hC'
  set q : ℝ := (3 : ℝ) ^ (-(1 / 20) : ℝ) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos three_pos _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  set G : ℝ := (1 - q)⁻¹ with hG
  have hG0 : 0 < G := inv_pos.2 (sub_pos.2 hq1)
  set W : ℝ := (3 : ℝ) ^ (((d : ℝ) + 2) / 2) with hW
  have hW0 : 0 < W := Real.rpow_pos_of_pos three_pos _
  set ς₀ : ℝ := B' * (t + G) with hς₀
  have hς₀0 : 0 ≤ ς₀ := mul_nonneg hB'0.le (add_nonneg ht0.le hG0.le)
  set P₀ : ℝ := C' * (1 + 15 * W) * Real.exp (C' * ς₀) with hP₀
  have hP₀0 : 0 < P₀ := by positivity
  set CM : ℝ := C' * (W + P₀ * ς₀) + P₀ + 1 with hCM
  have hCM1 : 1 ≤ CM := by
    have : 0 ≤ C' * (W + P₀ * ς₀) := mul_nonneg hC'0.le (add_nonneg hW0.le
      (mul_nonneg hP₀0.le hς₀0))
    linarith only [this, hP₀0, hCM]
  set CE : ℝ := C' * (W / θ + P₀ * B' * (1 + G)) + 1 with hCE
  have hCE0 : 0 ≤ C' * (W / θ + P₀ * B' * (1 + G)) :=
    mul_nonneg hC'0.le (add_nonneg (div_nonneg hW0.le hθ0.le)
      (mul_nonneg (mul_nonneg hP₀0.le hB'0.le) (by linarith only [hG0])))
  set C : ℝ := CE + CM + Ce * (CM + Cf) with hC
  have hCeCf : 0 ≤ Ce * (CM + Cf) := mul_nonneg hCe.le (by linarith only [hCM1, hCf])
  have hCC : 1 ≤ C := by linarith only [hCM1, hCE0, hCE, hC, hCeCf]
  refine ⟨t, C, ht0, hCC, fun M ω w z L' L γ σc Λ hγ hL hsubW hσc hΛ hratio f g₀ 𝔡 h𝔡 hosc
    hsol hsize ↦ ?_⟩
  intro ε S T
  have hε0 (l : ℤ) : 0 ≤ ε l := by
    have : NeZero d := inferInstance
    exact homogErrorS_nonneg (by norm_num) ..
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun l _ ↦ hε0 l
  have hT0 : 0 ≤ T := by
    dsimp only [T]
    split_ifs
    exacts [Real.rpow_nonneg three_pos.le _, le_rfl]
  have hσ (l : ℤ) : 0 < sigmaBar M l := (Annealed.sigmaBar M l).2
  set ρ : ℝ := 7 / 8 - γ with hρ
  have hρ0 : 0 ≤ ρ := by linarith only [hρ, hγ]
  -- the forcing
  have hgW : holderHalfSeminorm (cube w L) g₀ ≠ ∞ := by
    intro h
    have h' := hsize w L Set.Subset.rfl le_rfl
    rw [sizeDelta, h, ENNReal.mul_top (ENNReal.ofReal_pos.2
      (mul_pos (inv_pos.2 (hσ L)) (Real.rpow_pos_of_pos three_pos _))).ne'] at h'
    exact ENNReal.ofReal_ne_top (top_le_iff.1 h')
  have hgL2 := descent_memL2 hgW
  have hforce (l : ℤ) (hl : l ≤ L - 1) (s : ℝ) (hs : 0 < s) (hs4 : s ≤ 1 / 4) :
      fracSeminorm s (cube z l) g₀ ≠ ∞ ∧
        (sigmaBar M l)⁻¹ * ((3 : ℝ) ^ (s * l) * (fracSeminorm s (cube z l) g₀).toReal) ≤
          Cf * (𝔡 * (3 : ℝ) ^ (-(ρ * ((L - l : ℤ) : ℝ)))) := by
    set X := 𝔡 * (3 : ℝ) ^ (-(ρ * ((L - l : ℤ) : ℝ))) with hX
    have hX0 : 0 ≤ X := mul_nonneg h𝔡.le (Real.rpow_nonneg three_pos.le _)
    have hsz := hsize z l (hsubW l hl) (by omega)
    set K := (sigmaBar M l)⁻¹ * (3 : ℝ) ^ ((l : ℝ) / 2) with hK
    have hK0 : 0 < K := mul_pos (inv_pos.2 (hσ l)) (Real.rpow_pos_of_pos three_pos _)
    have hh : holderHalfSeminorm (cube z l) g₀ ≤ ENNReal.ofReal (X / K) := by
      rw [ENNReal.ofReal_div_of_pos hK0, ENNReal.le_div_iff_mul_le
        (.inl (ENNReal.ofReal_pos.2 hK0).ne') (.inl ENNReal.ofReal_ne_top), mul_comm]
      exact hsz
    have h := hfrac s ⟨hs, hs4⟩ 1 (one_mem _) z l g₀
    rw [compare_rotCube_one] at h
    have h' : fracSeminorm s (cube z l) g₀ ≤
        ENNReal.ofReal (Cf * (3 : ℝ) ^ ((1 / 2 - s) * (l : ℝ)) * (X / K)) := by
      refine h.trans ((mul_le_mul_right hh _).trans_eq (ENNReal.ofReal_mul ?_).symm)
      exact mul_nonneg hCf.le (Real.rpow_nonneg three_pos.le _)
    refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top h', ?_⟩
    have h'' := ENNReal.toReal_le_of_le_ofReal (mul_nonneg
      (mul_nonneg hCf.le (Real.rpow_nonneg three_pos.le _)) (div_nonneg hX0 hK0.le)) h'
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h''
      (Real.rpow_nonneg three_pos.le _)) (inv_nonneg.2 (hσ l).le)).trans_eq ?_
    have h3 : (3 : ℝ) ^ (s * l) * (3 : ℝ) ^ ((1 / 2 - s) * (l : ℝ)) = (3 : ℝ) ^ ((l : ℝ) / 2) := by
      rw [← Real.rpow_add three_pos]
      congr 1
      ring
    have h30 : (3 : ℝ) ^ ((l : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos three_pos _).ne'
    have hσ0 := (hσ l).ne'
    calc _ = (sigmaBar M l)⁻¹ * (Cf * ((3 : ℝ) ^ (s * l) * (3 : ℝ) ^ ((1 / 2 - s) * (l : ℝ))) *
          (X / K)) := by ring
      _ = Cf * X := by
        rw [h3, hK]
        field_simp
  -- the oscillation on the cubes of the chain
  have hmemW := f.memL2
  have hsubL (l : ℤ) (hl : l ≤ L - 1) : cube z l ⊆ cube w L := hsubW l hl
  have hmem (l : ℤ) (hl : l ≤ L - 1) : MemLp f.toFun 2 (volume.restrict (cube z l)) :=
    hmemW.mono_measure (Measure.restrict_mono (hsubL l hl) le_rfl)
  have hvolW (l : ℤ) (hl : l ≤ L - 1) : cubeOscillation (cube z l) l f.toFun ≤
      (3 : ℝ) ^ (((L : ℝ) - l) * ((d : ℝ) + 2) / 2) * 𝔡 := by
    have hs : rotCube (1 : Mat d) z l ⊆ rotCube (1 : Mat d) w L := by
      simpa only [compare_rotCube_one] using hsubL l hl
    have h := cubeOscillation_le_of_subset (one_mem _) (one_mem _) hs
      (by simpa only [compare_rotCube_one] using hmemW)
    simp only [compare_rotCube_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left hosc (Real.rpow_nonneg three_pos.le _))
  set E : ℤ → ℝ := fun l ↦ affineExcessScaled l (cube z l) f.toFun with hEdef
  have hEnn (l : ℤ) : 0 ≤ E l :=
    mul_nonneg (zpow_nonneg three_pos.le _) (affineExcessRaw_nonneg _ _)
  have htopW : cubeOscillation (cube z (L - 1)) (L - 1) f.toFun ≤ W * 𝔡 := by
    refine (hvolW (L - 1) le_rfl).trans_eq ?_
    rw [hW]
    congr 2
    push_cast
    ring
  -- the good event: iteration
  have hgood : S ≤ t →
      (∀ l, L' ≤ l → l ≤ L - 1 → cubeOscillation (cube z l) l f.toFun ≤ CM * 𝔡) ∧
      E L' ≤ CE * (θ ^ (L - L') + ∑ l ∈ Finset.Ico L' L, θ ^ (l - L') * ε l) * 𝔡 := by
    intro hS
    set ξ : ℤ → EuclideanSpace ℝ (Fin d) := fun l ↦
      if hl : l ≤ L - 1 then
        WithLp.toLp 2 (affineSlope (cube z l) (isBox_cube z l).affineDomain
          ((hmem l hl).toLp f.toFun))
      else 0 with hξ
    have hξn (l : ℤ) (hl : l ≤ L - 1) : ‖ξ l‖ = vecNorm (affineSlope (cube z l)
        (isBox_cube z l).affineDomain ((hmem l hl).toLp f.toFun)) := by
      simp only [hξ, dite_eq_left hl]
      rfl
    set e : ℤ → ℝ := fun l ↦ B' * (ε l + (3 : ℝ) ^ (-(ρ * ((L - l : ℤ) : ℝ)))) with he
    have he0 (l : ℤ) : 0 ≤ e l :=
      mul_nonneg hB'0.le (add_nonneg (hε0 l) (Real.rpow_nonneg three_pos.le _))
    have hIcc (l : ℤ) (hl : l ∈ Finset.Icc (L' + b) (L - 1)) : l ∈ Finset.Ico L' L := by
      rw [Finset.mem_Icc] at hl
      rw [Finset.mem_Ico]
      omega
    have hsubIcc : Finset.Icc (L' + (b : ℤ)) (L - 1) ⊆ Finset.Ico L' L := hIcc
    have h := hiter (V := EuclideanSpace ℝ (Fin d)) L' (L - 1) (by omega)
      (fun l ↦ E l / 𝔡) e (fun l ↦ 𝔡⁻¹ • ξ l)
      (fun l _ ↦ div_nonneg (hEnn l) h𝔡.le) (fun l _ ↦ he0 l) ?_ ?_ ?_
    rotate_left
    · intro l hl
      rw [Finset.mem_Ioc] at hl
      have hl1 : l - 1 ≤ L - 1 := by omega
      have hn : cube z (l - 1) ⊆ cube z l := compare_cube_mono z (by omega)
      have hadj := adjacent_box_affineSlope_sub_le (isBox_cube z l) (isBox_cube z (l - 1)) hn
        (hmem l hl.2)
      have hsub' : ‖ξ (l - 1) - ξ l‖ ≤ 42 * Real.sqrt (12 ^ d) * E l := by
        simp only [hξ, dite_eq_left hl1, dite_eq_left hl.2]
        exact hadj
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h𝔡.le), inv_mul_eq_div,
        ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hsub' h𝔡.le
    · intro l hl
      rw [Finset.mem_Ioc] at hl
      have hn : cube z (l - 1) ⊆ cube z l := compare_cube_mono z (by omega)
      have hv := excess_le_of_subset_box (isBox_cube z l) (isBox_cube z (l - 1)) hn (hmem l hl.2)
      have hfac : (3 : ℝ) ^ (l - (l - 1)) *
          Real.sqrt ((volume (cube z l)).toReal / (volume (cube z (l - 1))).toReal) ≤
          3 * Real.sqrt (12 ^ d) := by
        rw [chain_volume_cube, chain_volume_cube, ← div_pow,
          ← zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), sub_sub_cancel, zpow_one]
        exact mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (pow_le_pow_left₀ (by norm_num) (by norm_num) d)) (by norm_num)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (hv.trans (mul_le_mul_of_nonneg_right hfac (hEnn l))) h𝔡.le
    · intro l hl
      have hlI := Finset.mem_Ico.1 (hsubIcc hl)
      rw [Finset.mem_Icc] at hl
      have hl1 : l ≤ L - 1 := by omega
      have hεt : ε l ≤ t := (Finset.single_le_sum (fun k _ ↦ hε0 k)
        (Finset.mem_Ico.2 hlI)).trans hS
      have hsub := hsubL l hl1
      have hopen := (compare_cube_domain z l).1.isOpen
      have hg2 : MemVectorL2 (cube z l) g₀ :=
        MemLp.mono_measure (p := 2) (Measure.restrict_mono hsub le_rfl) hgL2
      obtain ⟨hfin, hfb⟩ := hforce l hl1 (1 / 4) (by norm_num) le_rfl
      have h1 := hstep M ω z l L (by omega) (hεt.trans (min_le_left _ _)) g₀ hg2 hfin
        (f.restrict hopen hsub) (isDivFormWeakSolutionOn_restrict hopen hsub hsol)
      change E (l - b) ≤ A * (3 : ℝ) ^ (-(b : ℤ)) * E l +
        B * (ε l * cubeOscillation (cube z l) l f.toFun + _) at h1
      obtain ⟨-, -, hM⟩ := descent_fit (hmem l hl1)
      rw [← hξn l hl1] at hM
      change cubeOscillation (cube z l) l f.toFun ≤ E l + ‖ξ l‖ at hM
      set X := (3 : ℝ) ^ (-(ρ * ((L - l : ℤ) : ℝ))) with hX
      have hX0 : 0 ≤ X := Real.rpow_nonneg three_pos.le _
      have hBB : B ≤ B' := (le_mul_of_one_le_right hB (by linarith only [hCf])).trans
        (le_max_right _ _)
      have hBC : B * Cf ≤ B' := (mul_le_mul_of_nonneg_left (by linarith) hB).trans
        (le_max_right _ _)
      have hBt : B' * ε l ≤ θ ^ b / 2 := by
        have h2 := hεt.trans (min_le_right _ _)
        rw [le_div_iff₀ (by positivity)] at h2
        linarith only [h2]
      have h2 : E (l - b) ≤ θ ^ b * E l + B' * ε l * ‖ξ l‖ + B' * X * 𝔡 := by
        have hEl := hEnn l
        have h3 : B * (ε l * cubeOscillation (cube z l) l f.toFun) ≤
            B' * ε l * (E l + ‖ξ l‖) := by
          rw [← mul_assoc]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hBB (hε0 l)) hM
            (mul_nonneg (zpow_nonneg three_pos.le _) (normalizedL2On_nonneg _ _))
            (mul_nonneg hB'0.le (hε0 l))
        have h4 := (mul_le_mul_of_nonneg_left hfb hB).trans
          (show B * (Cf * (𝔡 * X)) ≤ B' * X * 𝔡 by
            have := mul_le_mul_of_nonneg_right hBC (mul_nonneg h𝔡.le hX0)
            linear_combination this)
        have h5 := mul_le_mul_of_nonneg_right hAb hEl
        have h6 := mul_le_mul_of_nonneg_right hBt hEl
        rw [mul_add B] at h1
        linear_combination h1 + h3 + h4 + h5 + h6
      have hn : ‖𝔡⁻¹ • ξ l‖ = ‖ξ l‖ / 𝔡 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h𝔡.le), inv_mul_eq_div]
      rw [hn, div_le_iff₀ h𝔡]
      refine h2.trans ?_
      have hexp : (θ ^ b * (E l / 𝔡) + e l * (1 + ‖ξ l‖ / 𝔡)) * 𝔡 =
          θ ^ b * E l + e l * (𝔡 + ‖ξ l‖) := by
        field_simp
      rw [hexp]
      have h7 : 0 ≤ B' * ε l * 𝔡 := mul_nonneg (mul_nonneg hB'0.le (hε0 l)) h𝔡.le
      have h8 : 0 ≤ B' * X * ‖ξ l‖ := mul_nonneg (mul_nonneg hB'0.le hX0) (norm_nonneg _)
      change _ ≤ θ ^ b * E l + B' * (ε l + X) * (𝔡 + ‖ξ l‖)
      linear_combination h7 + h8
    obtain ⟨hslope, hlow, hsumE⟩ := h
    -- the size of the coefficients
    have hdecayq (l : ℤ) (hl : l ≤ L) : (3 : ℝ) ^ (-(ρ * ((L - l : ℤ) : ℝ))) ≤
        θ ^ (L - l) * q ^ (L - l) := by
      have hn : (0 : ℝ) ≤ ((L - l : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.2 hl
      rw [← mul_zpow, hθ, hq, ← Real.rpow_add three_pos, ← Real.rpow_mul_intCast (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have h1 : (4 / 5 + 1 / 20 : ℝ) ≤ ρ := by linarith only [hρ, hγ]
      have h2 := mul_le_mul_of_nonneg_right h1 hn
      linear_combination h2
    have hgeom (I : Finset ℤ) (hI : I ⊆ Finset.Ico L' L) : ∑ l ∈ I, q ^ (L - l) ≤ G :=
      descent_geom_sum hq0.le hq1 I (a := 1)
        (fun l hl ↦ by have := Finset.mem_Ico.1 (hI hl); omega) zero_le_one
    set ς := ∑ l ∈ Finset.Icc (L' + (b : ℤ)) (L - 1), e l with hς
    have hς0 : 0 ≤ ς := Finset.sum_nonneg fun l _ ↦ he0 l
    have hςb : ς ≤ ς₀ := by
      have h1 : ∑ l ∈ Finset.Icc (L' + (b : ℤ)) (L - 1), ε l ≤ t :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsubIcc fun l _ _ ↦ hε0 l).trans hS
      have h2 : ∑ l ∈ Finset.Icc (L' + (b : ℤ)) (L - 1),
          (3 : ℝ) ^ (-(ρ * ((L - l : ℤ) : ℝ))) ≤ G := by
        refine (Finset.sum_le_sum fun l hl ↦ ?_).trans (hgeom _ hsubIcc)
        have hlL := (Finset.mem_Ico.1 (hsubIcc hl)).2
        have hn : (0 : ℝ) ≤ ((L - l : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.2 hlL.le
        rw [hq, ← Real.rpow_mul_intCast (by norm_num)]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have h3 := mul_le_mul_of_nonneg_right (show (1 / 20 : ℝ) ≤ ρ by linarith only [hρ, hγ]) hn
        linear_combination h3
      rw [hς, he, ← Finset.mul_sum, Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) hB'0.le
    have htopfit := descent_fit (hmem (L - 1) le_rfl)
    have htopE : E (L - 1) / 𝔡 ≤ W := (div_le_iff₀ h𝔡).2 (htopfit.1.trans htopW)
    have htopξ : ‖𝔡⁻¹ • ξ (L - 1)‖ ≤ 14 * W := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h𝔡.le), inv_mul_eq_div, div_le_iff₀ h𝔡,
        hξn _ le_rfl, mul_assoc]
      exact htopfit.2.1.trans (mul_le_mul_of_nonneg_left htopW (by norm_num))
    set P := C' * (1 + ‖𝔡⁻¹ • ξ (L - 1)‖ + E (L - 1) / 𝔡) * Real.exp (C' * ς) with hP
    have hP0 : 0 ≤ P := by
      have := div_nonneg (hEnn (L - 1)) h𝔡.le
      positivity
    have hPb : P ≤ P₀ := by
      have h1 : 1 + ‖𝔡⁻¹ • ξ (L - 1)‖ + E (L - 1) / 𝔡 ≤ 1 + 15 * W := by
        linarith only [htopE, htopξ]
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hC'0.le)
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hςb hC'0.le)) (Real.exp_nonneg _)
        (mul_nonneg hC'0.le (by linarith only [hW0]))
    constructor
    · intro l hl hl1
      have hlmem : l ∈ Finset.Icc L' (L - 1) := Finset.mem_Icc.2 ⟨hl, hl1⟩
      have h1 := hslope l hlmem
      have h2 : E l / 𝔡 ≤ C' * (W + P₀ * ς₀) := by
        refine (Finset.single_le_sum (f := fun k ↦ E k / 𝔡)
          (fun k _ ↦ div_nonneg (hEnn k) h𝔡.le) hlmem).trans ?_
        refine (le_add_of_nonneg_right (norm_nonneg _)).trans (hsumE.trans ?_)
        exact mul_le_mul_of_nonneg_left
          (add_le_add htopE (mul_le_mul hPb hςb hς0 hP₀0.le)) hC'0.le
      have h3 : ‖ξ l‖ / 𝔡 ≤ P₀ := by
        have h4 : ‖𝔡⁻¹ • ξ l‖ = ‖ξ l‖ / 𝔡 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h𝔡.le), inv_mul_eq_div]
        rw [← h4]
        exact (le_add_of_nonneg_left zero_le_one).trans (h1.trans hPb)
      obtain ⟨-, -, hM⟩ := descent_fit (hmem l hl1)
      rw [← hξn l hl1] at hM
      change cubeOscillation (cube z l) l f.toFun ≤ E l + ‖ξ l‖ at hM
      rw [div_le_iff₀ h𝔡] at h2 h3
      refine hM.trans ((add_le_add h2 h3).trans ?_)
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by rw [hCM]; linarith only) h𝔡.le
    · have hsum : ∑ l ∈ Finset.Icc (L' + (b : ℤ)) (L - 1), θ ^ (l - L') * e l ≤
          B' * ((∑ l ∈ Finset.Ico L' L, θ ^ (l - L') * ε l) + G * θ ^ (L - L')) := by
        have h1 : ∑ l ∈ Finset.Icc (L' + (b : ℤ)) (L - 1), θ ^ (l - L') * ε l ≤
            ∑ l ∈ Finset.Ico L' L, θ ^ (l - L') * ε l :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubIcc fun l _ _ ↦
            mul_nonneg (zpow_nonneg hθ0.le _) (hε0 l)
        have h2 : ∑ l ∈ Finset.Icc (L' + (b : ℤ)) (L - 1),
            θ ^ (l - L') * (3 : ℝ) ^ (-(ρ * ((L - l : ℤ) : ℝ))) ≤ G * θ ^ (L - L') := by
          refine (Finset.sum_le_sum (g := fun l ↦ θ ^ (L - L') * q ^ (L - l))
            fun l hl ↦ ?_).trans ?_
          · have hlL := (Finset.mem_Ico.1 (hsubIcc hl)).2
            refine (mul_le_mul_of_nonneg_left (hdecayq l hlL.le)
              (zpow_nonneg hθ0.le _)).trans_eq ?_
            rw [← mul_assoc, ← zpow_add₀ hθ0.ne']
            congr 2
            ring
          · rw [← Finset.mul_sum, mul_comm G]
            exact mul_le_mul_of_nonneg_left (hgeom _ hsubIcc) (zpow_nonneg hθ0.le _)
        have heq : ∑ l ∈ Finset.Icc (L' + (b : ℤ)) (L - 1), θ ^ (l - L') * e l =
            B' * (∑ l ∈ Finset.Icc (L' + (b : ℤ)) (L - 1), θ ^ (l - L') * ε l +
              ∑ l ∈ Finset.Icc (L' + (b : ℤ)) (L - 1),
                θ ^ (l - L') * (3 : ℝ) ^ (-(ρ * ((L - l : ℤ) : ℝ)))) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by rw [he]; ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) hB'0.le
      set Sθ := ∑ l ∈ Finset.Ico L' L, θ ^ (l - L') * ε l with hSθ
      have hSθ0 : 0 ≤ Sθ := Finset.sum_nonneg fun l _ ↦
        mul_nonneg (zpow_nonneg hθ0.le _) (hε0 l)
      set Θ := θ ^ (L - L') with hΘ
      have hΘ0 : 0 ≤ Θ := zpow_nonneg hθ0.le _
      have hpow : θ ^ (L - 1 - L') = Θ / θ := by
        rw [hΘ, show L - 1 - L' = L - L' - 1 by ring, zpow_sub_one₀ hθ0.ne', div_eq_mul_inv]
      have h1 : E L' / 𝔡 ≤ C' * (Θ / θ * W + P₀ * (B' * (Sθ + G * Θ))) := by
        refine hlow.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC'0.le)
        · rw [hpow]
          exact mul_le_mul_of_nonneg_left htopE (div_nonneg hΘ0 hθ0.le)
        · exact mul_le_mul hPb hsum (Finset.sum_nonneg fun l _ ↦
            mul_nonneg (zpow_nonneg hθ0.le _) (he0 l)) hP₀0.le
      rw [div_le_iff₀ h𝔡] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ h𝔡.le)
      have h2 : 0 ≤ C' * (W / θ) * Sθ :=
        mul_nonneg (mul_nonneg hC'0.le (div_nonneg hW0.le hθ0.le)) hSθ0
      have h3 : 0 ≤ C' * (P₀ * B') * Sθ * G :=
        mul_nonneg (mul_nonneg (mul_nonneg hC'0.le (mul_nonneg hP₀0.le hB'0.le)) hSθ0) hG0.le
      have h4 : 0 ≤ C' * (P₀ * B') * Θ :=
        mul_nonneg (mul_nonneg hC'0.le (mul_nonneg hP₀0.le hB'0.le)) hΘ0
      rw [hCE]
      have hexp : (C' * (W / θ + P₀ * B' * (1 + G)) + 1) * (Θ + Sθ) =
          C' * (Θ / θ * W + P₀ * (B' * (Sθ + G * Θ))) +
            (C' * (W / θ) * Sθ + C' * (P₀ * B') * Sθ * G + C' * (P₀ * B') * Θ + (Θ + Sθ)) := by
        ring
      rw [hexp]
      exact le_add_of_nonneg_right (by linarith only [h2, h3, h4, hΘ0, hSθ0])
  -- both events
  have hcapW (l : ℤ) (hl : L' ≤ l) :
      (3 : ℝ) ^ (((L : ℝ) - l) * ((d : ℝ) + 2) / 2) ≤
        (3 : ℝ) ^ (((L : ℝ) - L') * ((d : ℝ) + 2) / 2) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have h1 : (L' : ℝ) ≤ l := by exact_mod_cast hl
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (sub_le_sub_left h1 _) (by positivity)) (by norm_num)
  have hM (l : ℤ) (hl : L' ≤ l) (hl1 : l ≤ L - 1) :
      cubeOscillation (cube z l) l f.toFun ≤ CM * (1 + T) * 𝔡 := by
    by_cases hS : S ≤ t
    · refine ((hgood hS).1 l hl hl1).trans (mul_le_mul_of_nonneg_right ?_ h𝔡.le)
      exact le_mul_of_one_le_right (zero_le_one.trans hCM1) (le_add_of_nonneg_right hT0)
    · have hT : T = (3 : ℝ) ^ (((L : ℝ) - L') * ((d : ℝ) + 2) / 2) :=
        ite_eq_left (lt_of_not_ge hS)
      refine (hvolW l hl1).trans (mul_le_mul_of_nonneg_right ?_ h𝔡.le)
      refine (hcapW l hl).trans (hT ▸ ?_)
      exact (le_add_of_nonneg_left zero_le_one).trans
        (le_mul_of_one_le_left (add_nonneg zero_le_one hT0) hCM1)
  constructor
  · intro l hl hl3
    have hl2 : l + 2 ≤ L - 1 := by omega
    have h1 := hM l hl (by omega)
    have hsub := hsubL (l + 2) hl2
    have hopen := (compare_cube_domain z (l + 2)).1.isOpen
    obtain ⟨H, hH, hell, hform, herr⟩ := descent_shifted_field M ω z (l + 2) L
    have h2 := henergy z (l + 2) (fun y ↦ coeffField M.nu L ω y - H)
    rw [compare_rotCube_one] at h2
    have hg2 : MemVectorL2 (cube z (l + 2)) g₀ :=
      MemLp.mono_measure (p := 2) (Measure.restrict_mono hsub le_rfl) hgL2
    obtain ⟨hfin, hfb⟩ := hforce (l + 2) hl2 (1 / 8) (by norm_num) (by norm_num)
    have h3 := h2 hell (sigmaBar M (l + 2)) (hσ _) g₀ hg2 hfin (f.restrict hopen hsub)
      (isDivFormWeakSolutionOn_sub_const_of_skew hH
        (isDivFormWeakSolutionOn_restrict hopen hsub hsol))
    rw [herr (by omega), show l + 2 - 2 = l by ring] at h3
    change Real.sqrt (volumeAverage (cube z l) fun x ↦ vecDot (f.grad x)
        (matVecMul (coeffField M.nu L ω x - H) (f.grad x))) ≤
      Ce * (1 + ε (l + 2)) ^ 6 * Real.sqrt (sigmaBar M (l + 2)) *
        (cubeOscillation (cube z (l + 2)) (l + 2) f.toFun +
          (sigmaBar M (l + 2))⁻¹ * ((3 : ℝ) ^ ((1 / 8 : ℝ) * ((l + 2 : ℤ) : ℝ)) *
            (fracSeminorm (1 / 8) (cube z (l + 2)) g₀).toReal)) at h3
    have hlhs : Real.sqrt (volumeAverage (cube z l) fun x ↦ vecDot (f.grad x)
        (matVecMul (coeffField M.nu L ω x - H) (f.grad x))) =
        Real.sqrt M.nu * normalizedL2On (cube z l) (fun y ↦ vecNorm (f.grad y)) := by
      simp only [hform, normalizedL2On, vecNorm_sq_eq_vecNormSq]
      rw [← Real.sqrt_mul M.nu_pos.le]
      congr 1
      simp only [volumeAverage, integral_const_mul]
      ring
    rw [hlhs] at h3
    have hforc1 : (sigmaBar M (l + 2))⁻¹ * ((3 : ℝ) ^ ((1 / 8 : ℝ) * ((l + 2 : ℤ) : ℝ)) *
        (fracSeminorm (1 / 8) (cube z (l + 2)) g₀).toReal) ≤ Cf * 𝔡 := by
      refine hfb.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right h𝔡.le ?_) hCf.le)
      refine Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.2
        (mul_nonneg hρ0 ?_))
      exact_mod_cast (show (0 : ℤ) ≤ L - (l + 2) by omega)
    have hεS : ε (l + 2) ≤ S :=
      Finset.single_le_sum (f := ε) (fun k _ ↦ hε0 k) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
    have h4 := hM (l + 2) (by omega) hl2
    set N := normalizedL2On (cube z l) (fun y ↦ vecNorm (f.grad y)) with hN
    have hsum : cubeOscillation (cube z (l + 2)) (l + 2) f.toFun +
        (sigmaBar M (l + 2))⁻¹ * ((3 : ℝ) ^ ((1 / 8 : ℝ) * ((l + 2 : ℤ) : ℝ)) *
          (fracSeminorm (1 / 8) (cube z (l + 2)) g₀).toReal) ≤ (CM + Cf) * (1 + T) * 𝔡 := by
      refine (add_le_add h4 hforc1).trans ?_
      have h5 : 0 ≤ Cf * T * 𝔡 := mul_nonneg (mul_nonneg hCf.le hT0) h𝔡.le
      linear_combination h5
    have h6 : Real.sqrt M.nu * N ≤ Ce * (1 + S) ^ 6 * Real.sqrt (sigmaBar M (l + 2)) *
        ((CM + Cf) * (1 + T) * 𝔡) := by
      refine h3.trans (mul_le_mul ?_ hsum (add_nonneg
        (mul_nonneg (zpow_nonneg three_pos.le _) (normalizedL2On_nonneg _ _))
        (mul_nonneg (inv_nonneg.2 (hσ _).le) (mul_nonneg (Real.rpow_nonneg three_pos.le _)
          ENNReal.toReal_nonneg))) (by positivity))
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hCe.le) (Real.sqrt_nonneg _)
      exact pow_le_pow_left₀ (add_nonneg zero_le_one (hε0 _)) (add_le_add le_rfl hεS) 6
    have hσr : σc ^ (-(1 / 2 : ℝ)) * Real.sqrt (sigmaBar M (l + 2)) ≤ Λ := by
      have h7 := Real.sqrt_le_sqrt (hratio (l + 2) (by omega) hl2)
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (zero_le_one.trans hΛ)] at h7
      rw [Real.rpow_neg hσc.le, ← Real.sqrt_eq_rpow,
        inv_mul_le_iff₀ (Real.sqrt_pos.2 hσc), mul_comm]
      exact h7
    have h8 : σc ^ (-(1 / 2 : ℝ)) * Real.sqrt M.nu * N ≤
        Λ * (Ce * (1 + S) ^ 6 * ((CM + Cf) * (1 + T) * 𝔡)) := by
      rw [mul_assoc]
      refine (mul_le_mul_of_nonneg_left h6 (Real.rpow_nonneg hσc.le _)).trans ?_
      have h9 : 0 ≤ Ce * (1 + S) ^ 6 * ((CM + Cf) * (1 + T) * 𝔡) := by
        have : 0 ≤ CM + Cf := by linarith only [hCM1, hCf]
        positivity
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right hσr h9)
      ring
    refine (add_le_add h1 h8).trans ?_
    have hS6 : 1 ≤ (1 + S) ^ 6 := one_le_pow₀ (le_add_of_nonneg_right hS0)
    have hΛS : 1 ≤ Λ * (1 + S) ^ 6 := one_le_mul_of_one_le_of_one_le hΛ hS6
    have hY : 0 ≤ (1 + T) * 𝔡 := mul_nonneg (add_nonneg zero_le_one hT0) h𝔡.le
    have h10 : CM * (1 + T) * 𝔡 ≤ CM * (Λ * (1 + S) ^ 6) * ((1 + T) * 𝔡) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (zero_le_one.trans hCM1) hΛS) hY
    refine (add_le_add h10 le_rfl).trans ?_
    have h11 : CM + Ce * (CM + Cf) ≤ C := by linarith only [hC, hCE0, hCE]
    have h12 := mul_le_mul_of_nonneg_right h11
      (mul_nonneg (zero_le_one.trans hΛS) hY)
    linear_combination h12
  · have hCEC : CE ≤ C := by linarith only [hC, hCeCf, hCM1]
    set Sθ := ∑ l ∈ Finset.Ico L' L, θ ^ (l - L') * ε l with hSθ
    have hSθ0 : 0 ≤ Sθ := Finset.sum_nonneg fun l _ ↦ mul_nonneg (zpow_nonneg hθ0.le _) (hε0 l)
    have hΘ0 : 0 ≤ θ ^ (L - L') := zpow_nonneg hθ0.le _
    by_cases hS : S ≤ t
    · refine (hgood hS).2.trans (mul_le_mul_of_nonneg_right ?_ h𝔡.le)
      exact mul_le_mul hCEC (le_add_of_nonneg_right hT0) (add_nonneg hΘ0 hSθ0)
        (zero_le_one.trans hCC)
    · have hT : T = (3 : ℝ) ^ (((L : ℝ) - L') * ((d : ℝ) + 2) / 2) :=
        ite_eq_left (lt_of_not_ge hS)
      have hL1 : L' ≤ L - 1 := by omega
      refine (descent_fit (hmem L' hL1)).1.trans ((hvolW L' hL1).trans
        (mul_le_mul_of_nonneg_right ?_ h𝔡.le))
      rw [← hT]
      exact (le_add_of_nonneg_left (add_nonneg hΘ0 hSθ0)).trans
        (le_mul_of_one_le_left (add_nonneg (add_nonneg hΘ0 hSθ0) hT0) hCC)

end AnomalousScaling.TwoLevel
