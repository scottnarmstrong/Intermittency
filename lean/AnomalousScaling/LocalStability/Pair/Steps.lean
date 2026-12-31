module

public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.Section4.Support.NormalizedL2
import AnomalousScaling.Prelim.Shared.Ellipticity
import AnomalousScaling.LocalStability.Pair.Dual
import AnomalousScaling.Prelim.Compare.Flux
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Compare.Pairing
import AnomalousScaling.Prelim.HomogDet.Caccioppoli
import AnomalousScaling.Prelim.HomogDet.Energy
import AnomalousScaling.Prelim.HomogJ.Flux
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.Prelim.Pullback.Solution
import Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence.CoarseGaugeCoeffField
import Algsuperdiff.Section4.Provider.ExcessDecay.AntisymmetricShift
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderFreezing

/-!
# Steps 1 and 2 of the pairing on a Whitney cube

AZ `sections/12-local-stability.tex:170-187`, for a field `a` on `81Q = c + □_{l+4}` whose
symmetric part is `ν I`, and constant skew matrices `H`, `H'` with the errors at the index
`1/16` of `a - H` on `9Q = c + □_{l+2}` and of `a - H'` on `81Q` at most `e`. Step 1
(`locPair_energy_le`) bounds the energy on `9Q`; Step 2 (`exists_pairing_flux_defect_le`) pairs
`(a - H - σ I) ∇F` with a Hölder field, and also bounds `∇F` in the negative norm, which Step 3
uses. The bound `D` stands for `δ_{l+4}(81Q; g)`: `3^{(l+4)/2} [g]_{C^{0,1/2}(81Q)} ≤ σ D`.
-/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg)
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn normalizedL2On)
open Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence
  (vecDot_matVecMul_self_eq_zero_of_transpose_eq_neg)
open Algsuperdiff.Section4.Provider.ExcessDecay
  (isDivFormWeakSolutionOn_sub_const_of_skew isDivFormWeakSolutionOn_restrict)
open scoped ENNReal Pointwise

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

private theorem locPair_rotCube_mono (c : Vec d) {k m : ℤ} (h : k ≤ m) :
    rotCube (1 : Mat d) c k ⊆ rotCube 1 c m := by
  have h0 : openCubeSet (originCube d k) ⊆ openCubeSet (originCube d m) := by
    intro y hy
    rw [mem_openCubeSet_originCube_iff] at hy ⊢
    have h3 : (3 : ℝ) ^ k ≤ (3 : ℝ) ^ m := zpow_le_zpow_right₀ (by norm_num) h
    exact fun i ↦ ⟨by linarith [(hy i).1], by linarith [(hy i).2]⟩
  rw [compare_rotCube_one, compare_rotCube_one]
  exact Set.vadd_set_mono h0

private theorem locPair_isFiniteMeasure (c : Vec d) (k : ℤ) :
    IsFiniteMeasure (volume.restrict (rotCube (1 : Mat d) c k)) :=
  isFiniteMeasure_restrict.2 (rotCube_isDomain (one_mem _) c k).2.1.measure_lt_top.ne

/-- A constant skew matrix does not change the symmetric part. -/
private theorem locPair_energy_sub_skew {A H : Mat d} (hH : matTranspose H = -H) (ζ : Vec d) :
    vecDot ζ (matVecMul (A - H) ζ) = vecDot ζ (matVecMul A ζ) := by
  rw [sub_matVecMul]
  have h : vecDot ζ (matVecMul A ζ - matVecMul H ζ) =
      vecDot ζ (matVecMul A ζ) - vecDot ζ (matVecMul H ζ) := by
    simp only [vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [h, vecDot_matVecMul_self_eq_zero_of_transpose_eq_neg hH, sub_zero]

private theorem locPair_isUniformlyElliptic_sub {U : Set (Vec d)} [IsFiniteMeasure
    (volume.restrict U)] {a : CoeffField d} (ha : IsUniformlyElliptic U a) {H : Mat d}
    (hH : matTranspose H = -H) : IsUniformlyElliptic U (fun x ↦ a x - H) := by
  have h : matTranspose (-H) = - -H := by
    change (-H).transpose = - -H
    rw [Matrix.transpose_neg]
    exact congrArg Neg.neg hH
  simpa only [sub_eq_add_neg] using ha.add_constant_skew h

/-- `(e.loc.ellip)` at the indices of the source, with `r = 1/16`. -/
private theorem locPair_ellipticity [NeZero d] {τ q σ e : ℝ}
    (h : q = 2 ∧ (1 / 16 : ℝ) ≤ τ ∨ q = 1 ∧ 2 * (1 / 16 : ℝ) ≤ τ) (hσ : 0 < σ) (c : Vec d)
    (k : ℤ) (b : CoeffField d) (he : homogErrorS (1 / 16) 1 c k b σ ≤ e) :
    0 < lowerEllipticity τ (.finite q) 1 c k b ∧
      0 ≤ upperEllipticity τ (.finite q) 1 c k b ∧
      upperEllipticity τ (.finite q) 1 c k b ≤ 4 * (1 + e) ^ 2 * σ ∧
      (lowerEllipticity τ (.finite q) 1 c k b)⁻¹ ≤ 4 * (1 + e) ^ 2 / σ := by
  have hτ : 0 < τ := by rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> linarith
  have hq : (Book.Ch02.MultiscaleExponent.finite q).IsAdmissible := by
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num [Book.Ch02.MultiscaleExponent.IsAdmissible]
  have hlam : 0 < lowerEllipticity τ (.finite q) 1 c k b := Book.Ch02.lambdaSq_pos _ _ hτ hq
  have hLam : 0 ≤ upperEllipticity τ (.finite q) 1 c k b := Book.Ch02.LambdaSq_nonneg _ _ hτ hq
  have h4 := ellipticity_le_of_homogErrorS (by norm_num : (0 : ℝ) < 1 / 16) hσ h 1 c k b
  have he0 : 0 ≤ homogErrorS (1 / 16) 1 c k b σ := homogErrorS_nonneg (by norm_num) ..
  have hsq : 4 * (1 + homogErrorS (1 / 16) 1 c k b σ) ^ 2 ≤ 4 * (1 + e) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by norm_num)
  have h5 := h4.trans hsq
  have h1 : 0 ≤ σ⁻¹ * upperEllipticity τ (.finite q) 1 c k b :=
    mul_nonneg (inv_nonneg.2 hσ.le) hLam
  have h2 : 0 ≤ σ * (lowerEllipticity τ (.finite q) 1 c k b)⁻¹ :=
    mul_nonneg hσ.le (inv_nonneg.2 hlam.le)
  refine ⟨hlam, hLam, ?_, ?_⟩
  · rw [mul_comm _ σ, ← inv_mul_le_iff₀ hσ]
    linarith
  · rw [le_div_iff₀ hσ, mul_comm]
    linarith

/-- The forcing: `3^{sk} 𝔥_s(g;V) ≤ C 3^{(l+4)/2} [g]_{C^{0,1/2}(81Q)} ≤ C σ D` on a cube `V` of
scale `k ≤ l + 4` inside `81Q`, for `s ≤ 1/4`. -/
private theorem locPair_forcing (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : Vec d) (l k : ℤ) (s σ D : ℝ), 0 < s → s ≤ 1 / 4 → k ≤ l + 4 →
      0 ≤ σ → 0 ≤ D → ∀ g : Vec d → Vec d,
      holderHalfSeminorm (rotCube 1 c (l + 4)) g ≤
        ENNReal.ofReal (σ * D * (3 : ℝ) ^ (-(((l : ℝ) + 4) / 2))) →
      fracSeminorm s (rotCube 1 c k) g ≠ ∞ ∧
        (3 : ℝ) ^ (s * (k : ℝ)) * (fracSeminorm s (rotCube 1 c k) g).toReal ≤ C * (σ * D) := by
  obtain ⟨C, hC, h⟩ := fracSeminorm_le_holderHalfSeminorm d
  refine ⟨C, hC, fun c l k s σ D hs hs4 hk hσ hD g hg ↦ ?_⟩
  set P := σ * D * (3 : ℝ) ^ (-(((l : ℝ) + 4) / 2)) with hP
  have hP0 : 0 ≤ P := by positivity
  have h1 : fracSeminorm s (rotCube 1 c k) g ≤
      ENNReal.ofReal (C * (3 : ℝ) ^ ((1 / 2 - s) * (k : ℝ)) * P) := by
    refine (h s ⟨hs, hs4⟩ 1 (one_mem _) c k g).trans ?_
    refine le_of_le_of_eq (mul_le_mul_right
      ((holderHalfSeminorm_mono (locPair_rotCube_mono c hk) g).trans hg) _)
      (ENNReal.ofReal_mul (by positivity)).symm
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1, ?_⟩
  refine (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (by positivity) h1)
    (by positivity)).trans ?_
  have h3 : (3 : ℝ) ^ (s * (k : ℝ)) * (3 : ℝ) ^ ((1 / 2 - s) * (k : ℝ)) *
      (3 : ℝ) ^ (-(((l : ℝ) + 4) / 2)) ≤ 1 := by
    rw [← Real.rpow_add three_pos, ← Real.rpow_add three_pos]
    refine Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) ?_
    have : (k : ℝ) ≤ (l : ℝ) + 4 := by exact_mod_cast hk
    linarith
  calc _ = C * (σ * D) * ((3 : ℝ) ^ (s * (k : ℝ)) * (3 : ℝ) ^ ((1 / 2 - s) * (k : ℝ)) *
          (3 : ℝ) ^ (-(((l : ℝ) + 4) / 2))) := by rw [hP]; ring
    _ ≤ C * (σ * D) * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = C * (σ * D) := mul_one _

/-- **Step 1** (`12:170-175`): `ν^{1/2} ‖∇F‖_{L̲²(9Q)} ≤ C (1+e)^7 σ^{1/2} (M(81Q;F) + D)`. -/
private theorem locPair_energy_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : Vec d) (l : ℤ) (a : CoeffField d) (ν : ℝ),
      IsUniformlyElliptic (rotCube 1 c (l + 4)) a →
      (∀ y ζ, vecDot ζ (matVecMul (a y) ζ) = ν * vecNormSq ζ) →
      ∀ H' : Mat d, matTranspose H' = -H' → ∀ σ σ' e : ℝ, 0 < σ → σ / 2 ≤ σ' → σ' ≤ 3 * σ →
      homogErrorS (1 / 16) 1 c (l + 4) (fun y ↦ a y - H') σ' ≤ e →
      ∀ (g : Vec d → Vec d) (D : ℝ), MemVectorL2 (rotCube 1 c (l + 4)) g → 0 ≤ D →
      holderHalfSeminorm (rotCube 1 c (l + 4)) g ≤
        ENNReal.ofReal (σ * D * (3 : ℝ) ^ (-(((l : ℝ) + 4) / 2))) →
      ∀ F : H1Function (rotCube 1 c (l + 4)),
      IsDivFormWeakSolutionOn a (rotCube 1 c (l + 4)) F g →
      Real.sqrt (ν * volumeAverage (rotCube 1 c (l + 2)) fun y ↦ vecNormSq (F.grad y)) ≤
        C * (1 + e) ^ 7 * Real.sqrt σ *
          (cubeOscillation (rotCube 1 c (l + 4)) (l + 4) F.toFun + D) := by
  obtain ⟨C₁, hC₁, hcacc⟩ := exists_caccioppoli_forced_rotCube d
  obtain ⟨C₂, hC₂, hforce⟩ := locPair_forcing d
  set K₀ : ℝ := (C₁ / (1 - 1 / 2 - 1 / 8)) ^ (2 + 4 * (1 / 2 : ℝ) / (1 - 1 / 2 - 1 / 8)) with hK₀
  have hK₀0 : 0 < K₀ := Real.rpow_pos_of_pos (div_pos hC₁ (by norm_num)) _
  set T : ℝ := (1 - 2 * (1 / 8 : ℝ))⁻¹ * (1 / 8 : ℝ) ^ (-11 : ℝ) with hT
  have hT0 : 0 < T := mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  set K : ℝ := K₀ * 4096 * (12 + 8 * T * C₂ ^ 2) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨Real.sqrt K, Real.sqrt_pos.2 hK0,
    fun c l a ν ha hsym H' hH' σ σ' e hσ hσ1 hσ2 he g D hg hD hgH F hF ↦ ?_⟩
  have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have := locPair_isFiniteMeasure c (l + 4)
  have : IsFiniteMeasure (volumeMeasureOn (rotCube 1 c (l + 4))) :=
    locPair_isFiniteMeasure c (l + 4)
  set b : CoeffField d := fun y ↦ a y - H' with hb
  have hσ' : 0 < σ' := by linarith
  have he0 : 0 ≤ e := (homogErrorS_nonneg (by norm_num) ..).trans he
  set gbar := volumeAverageVec (rotCube 1 c (l + 4)) g with hgbar
  set u := F.addConst (-volumeAverage (rotCube 1 c (l + 4)) F.toFun) with hu
  have hug : u.grad = F.grad := funext fun y ↦ H1Function.grad_addConst _ _ y
  have hsol : IsDivFormWeakSolutionOn b (rotCube 1 c (l + 4)) u fun y ↦ g y - gbar := by
    intro φ
    rw [hug, hb]
    exact Algsuperdiff.Section4.Provider.Schauder.isDivFormWeakSolutionOn_sub_const hg gbar
      (isDivFormWeakSolutionOn_sub_const_of_skew hH' hF) φ
  have hfr : fracSeminorm (2 * (1 / 8)) (rotCube 1 c (l + 4)) (fun y ↦ g y - gbar) =
      fracSeminorm (1 / 4) (rotCube 1 c (l + 4)) g := by
    rw [show (2 * (1 / 8) : ℝ) = 1 / 4 by norm_num]
    simp only [fracSeminorm, sub_sub_sub_cancel_right]
  obtain ⟨hfin, hG⟩ := hforce c l (l + 4) (1 / 4) σ D (by norm_num) le_rfl le_rfl hσ.le hD g hgH
  have htr := localizedZeroTraceFunctionOn_rotCube h1 c (z := 0) (l := l + 4) (by
    rw [cube_zero_eq, cube_zero_eq]
    intro y hy
    rw [mem_openCubeSet_originCube_iff] at hy ⊢
    have h3 : (3 : ℝ) ^ (l + 4 - 1) ≤ (3 : ℝ) ^ (l + 4) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact fun i ↦ ⟨by linarith [(hy i).1], by linarith [(hy i).2]⟩) u
  have h0mem : (0 : Vec d) ∈ openCubeSet (originCube d (l + 4)) := by
    rw [mem_openCubeSet_originCube_iff]
    have : (0 : ℝ) < (3 : ℝ) ^ (l + 4) := zpow_pos three_pos _
    exact fun i ↦ ⟨by simp only [Pi.zero_apply]; linarith,
      by simp only [Pi.zero_apply]; linarith⟩
  have h := hcacc 1 h1 c (l + 4) b (locPair_isUniformlyElliptic_sub ha hH') (1 / 2) (1 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun y ↦ g y - gbar) (hg.sub (memLp_const gbar)) (by rw [hfr]; exact hfin) 0 h0mem u
    hsol htr
  have hcore : rotCube 1 c (l + 4) ∩ rotCube 1 (c + 0) (l + 4 - 2) = rotCube 1 c (l + 2) := by
    rw [add_zero, show l + 4 - 2 = l + 2 by ring]
    exact Set.inter_eq_right.2 (locPair_rotCube_mono c (by omega))
  have henergy : volumeAverage (rotCube 1 c (l + 2))
        (fun y ↦ vecDot (u.grad y) (matVecMul (b y) (u.grad y))) =
      ν * volumeAverage (rotCube 1 c (l + 2)) (fun y ↦ vecNormSq (F.grad y)) := by
    simp only [hug, hb, locPair_energy_sub_skew hH', hsym, volumeAverage, integral_const_mul]
    ring
  set M := cubeOscillation (rotCube 1 c (l + 4)) (l + 4) F.toFun with hM
  have hM0 : 0 ≤ M := mul_nonneg (zpow_nonneg (by norm_num) _) (Real.sqrt_nonneg _)
  have hL2 : (3 : ℝ) ^ (-2 * (((l + 4 : ℤ)) : ℝ)) *
      volumeAverage (rotCube 1 c (l + 4)) (fun y ↦ u.toFun y ^ 2) = M ^ 2 := by
    have hfun : u.toFun = fun y ↦
        F.toFun y - volumeAverage (rotCube 1 c (l + 4)) F.toFun :=
      funext fun y ↦ (H1Function.addConst_apply _ _ y).trans (sub_eq_add_neg _ _).symm
    rw [hM, cubeOscillation, mul_pow, Algsuperdiff.Section4.Support.normalizedL2On_sq, hfun,
      ← Real.rpow_intCast, ← Real.rpow_mul_natCast three_pos.le]
    congr 2
    push_cast
    ring
  rw [hcore, henergy, hfr] at h
  obtain ⟨hlam, -, -, hlaminv⟩ := locPair_ellipticity (τ := 1 / 8) (q := 1)
    (Or.inr ⟨rfl, by norm_num⟩) hσ' c (l + 4) b he
  obtain ⟨-, hLam0, hLam, -⟩ := locPair_ellipticity (τ := 1 / 2) (q := 1)
    (Or.inr ⟨rfl, by norm_num⟩) hσ' c (l + 4) b he
  set lam := lowerEllipticity (1 / 8) (.finite 1) 1 c (l + 4) b with hlamdef
  set Lam := upperEllipticity (1 / 2) (.finite 1) 1 c (l + 4) b with hLamdef
  set G := (3 : ℝ) ^ (2 * (1 / 8) * (((l + 4 : ℤ)) : ℝ)) *
    (fracSeminorm (1 / 4) (rotCube 1 c (l + 4)) g).toReal with hGdef
  have hG0 : 0 ≤ G := mul_nonneg (Real.rpow_nonneg three_pos.le _) ENNReal.toReal_nonneg
  have hGle : G ≤ C₂ * (σ * D) := by
    rw [hGdef, show (2 * (1 / 8) : ℝ) = 1 / 4 by norm_num]
    exact hG
  -- the contrast
  set Θ := Lam / lam with hΘ
  have hΘ0 : 0 ≤ Θ := div_nonneg hLam0 hlam.le
  set Θ₀ : ℝ := 16 * (1 + e) ^ 4 with hΘ₀
  have hΘ₀1 : 1 ≤ Θ₀ := by
    have : 1 ≤ (1 + e) ^ 4 := one_le_pow₀ (by linarith)
    linarith
  have hΘle : Θ ≤ Θ₀ := by
    rw [hΘ, div_eq_mul_inv]
    refine (mul_le_mul hLam hlaminv (inv_nonneg.2 hlam.le) (by positivity)).trans_eq ?_
    rw [hΘ₀]
    field_simp
    ring
  have hpow : ∀ p : ℝ, 0 ≤ p → p ≤ 3 → Θ ^ p ≤ Θ₀ ^ 3 := fun p hp hp3 ↦ by
    refine (Real.rpow_le_rpow hΘ0 hΘle hp).trans ?_
    rw [← Real.rpow_natCast Θ₀ 3]
    exact Real.rpow_le_rpow_of_exponent_le hΘ₀1 (by exact_mod_cast hp3)
  have hsplit : Θ ^ ((1 - 1 / 8) / (1 - 1 / 2 - 1 / 8) : ℝ) * lam = Θ ^ (4 / 3 : ℝ) * Lam := by
    have hlamΘ : Θ * lam = Lam := div_mul_cancel₀ _ hlam.ne'
    rw [show ((1 - 1 / 8) / (1 - 1 / 2 - 1 / 8) : ℝ) = 4 / 3 + 1 by norm_num,
      Real.rpow_add_of_nonneg hΘ0 (by norm_num) zero_le_one, Real.rpow_one, mul_assoc, hlamΘ]
  set L2 := volumeAverage (rotCube 1 c (l + 4)) (fun y ↦ u.toFun y ^ 2) with hL2def
  set r := (3 : ℝ) ^ (-2 * (((l + 4 : ℤ)) : ℝ)) with hr
  have hmain : Θ ^ ((1 - 1 / 8) / (1 - 1 / 2 - 1 / 8) : ℝ) *
        (lam * r * L2 + (1 - 2 * (1 / 8))⁻¹ * (1 / 8 : ℝ) ^ (-11 : ℝ) * lam⁻¹ * G ^ 2) ≤
      4096 * (1 + e) ^ 14 * σ * (12 * M ^ 2 + 8 * T * C₂ ^ 2 * D ^ 2) := by
    have hfirst : Θ ^ ((1 - 1 / 8) / (1 - 1 / 2 - 1 / 8) : ℝ) * (lam * r * L2) ≤
        Θ₀ ^ 3 * (4 * (1 + e) ^ 2 * (3 * σ)) * M ^ 2 := by
      rw [mul_assoc lam, hL2, ← mul_assoc, hsplit]
      refine mul_le_mul_of_nonneg_right (mul_le_mul (hpow _ (by norm_num) (by norm_num))
        (hLam.trans (mul_le_mul_of_nonneg_left hσ2 (by positivity))) hLam0 (by positivity))
        (sq_nonneg _)
    have hsecond : Θ ^ ((1 - 1 / 8) / (1 - 1 / 2 - 1 / 8) : ℝ) *
          ((1 - 2 * (1 / 8))⁻¹ * (1 / 8 : ℝ) ^ (-11 : ℝ) * lam⁻¹ * G ^ 2) ≤
        Θ₀ ^ 3 * (T * (8 * (1 + e) ^ 2 / σ) * (C₂ * (σ * D)) ^ 2) := by
      rw [← hT]
      refine mul_le_mul (hpow _ (by norm_num) (by norm_num)) ?_
        (mul_nonneg (mul_nonneg hT0.le (inv_nonneg.2 hlam.le)) (sq_nonneg _)) (by positivity)
      refine mul_le_mul (mul_le_mul_of_nonneg_left (hlaminv.trans ?_) hT0.le)
        (pow_le_pow_left₀ hG0 hGle 2) (sq_nonneg _) (by positivity)
      rw [div_le_div_iff₀ hσ' hσ]
      nlinarith only [mul_le_mul_of_nonneg_left hσ1 (sq_nonneg (1 + e))]
    rw [mul_add]
    refine (add_le_add hfirst hsecond).trans ?_
    have h14 : (1 + e) ^ 14 = ((1 + e) ^ 4) ^ 3 * (1 + e) ^ 2 := by ring
    refine le_of_eq ?_
    rw [hΘ₀, h14]
    field_simp
    ring
  have hX : ν * volumeAverage (rotCube 1 c (l + 2)) (fun y ↦ vecNormSq (F.grad y)) ≤
      K * ((1 + e) ^ 7) ^ 2 * σ * (M + D) ^ 2 := by
    refine h.trans ?_
    rw [← hK₀, mul_assoc K₀]
    refine (mul_le_mul_of_nonneg_left hmain hK₀0.le).trans ?_
    have hsq : 12 * M ^ 2 + 8 * T * C₂ ^ 2 * D ^ 2 ≤
        (12 + 8 * T * C₂ ^ 2) * (M + D) ^ 2 := by
      have hTC : 0 ≤ 8 * T * C₂ ^ 2 := by positivity
      have hMD : M ^ 2 ≤ (M + D) ^ 2 := pow_le_pow_left₀ hM0 (by linarith) 2
      have hDM : D ^ 2 ≤ (M + D) ^ 2 := pow_le_pow_left₀ hD (by linarith) 2
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hMD (by norm_num))
        (mul_le_mul_of_nonneg_left hDM hTC)
    have h14 : (1 + e) ^ 14 = ((1 + e) ^ 7) ^ 2 := by ring
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by positivity))
      hK₀0.le).trans_eq ?_
    rw [h14, hK]
    ring
  refine (Real.sqrt_le_sqrt hX).trans_eq ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul hK0.le,
    Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]

private theorem locPair_integrable_dot {U : Set (Vec d)} {f g : Vec d → Vec d}
    (hf : MemVectorL2 U f) (hg : MemVectorL2 U g) :
    IntegrableOn (fun y ↦ vecDot (f y) (g y)) U :=
  integrable_finsetSum _ fun i _ ↦ (hf.eval i).integrable_mul (hg.eval i)

/-- **Step 2** (`12:177-187`), with the bound on `∇F` used in Step 3: on `9Q`,
`|⨍ G · (a - H - σ I) ∇F| ≤ C ⟨G⟩ σ (1+e)^8 (e M(81Q;F) + D)` and
`3^{-st} [∇F]_{B^{-1/8}_{2,2}(9Q)} ≤ C (1+e)^8 (M(81Q;F) + D)`. -/
theorem exists_pairing_flux_defect_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : Vec d) (l : ℤ) (a : CoeffField d) (ν : ℝ),
      IsUniformlyElliptic (rotCube 1 c (l + 4)) a →
      (∀ y ζ, vecDot ζ (matVecMul (a y) ζ) = ν * vecNormSq ζ) →
      ∀ H H' : Mat d, matTranspose H = -H → matTranspose H' = -H' →
      ∀ σ σ' e : ℝ, 0 < σ → σ / 2 ≤ σ' → σ' ≤ 3 * σ →
      homogErrorS (1 / 16) 1 c (l + 2) (fun y ↦ a y - H) σ ≤ e →
      homogErrorS (1 / 16) 1 c (l + 4) (fun y ↦ a y - H') σ' ≤ e →
      ∀ (g : Vec d → Vec d) (D : ℝ), MemVectorL2 (rotCube 1 c (l + 4)) g → 0 ≤ D →
      holderHalfSeminorm (rotCube 1 c (l + 4)) g ≤
        ENNReal.ofReal (σ * D * (3 : ℝ) ^ (-(((l : ℝ) + 4) / 2))) →
      ∀ F : H1Function (rotCube 1 c (l + 4)),
      IsDivFormWeakSolutionOn a (rotCube 1 c (l + 4)) F g →
      besovNegSeminorm (1 / 8) 1 c (l + 2) F.grad ≤ ENNReal.ofReal
        ((3 : ℝ) ^ ((1 / 8 : ℝ) * ((l + 2 : ℤ) : ℝ)) * (C * (1 + e) ^ 8 *
          (cubeOscillation (rotCube 1 c (l + 4)) (l + 4) F.toFun + D))) ∧
      ∀ (G : Vec d → Vec d) (A K : ℝ), 0 ≤ A → 0 ≤ K →
        (∀ y ∈ cube c (l + 2), vecNorm (G y) ≤ A) →
        (∀ y ∈ cube c (l + 2), ∀ z ∈ cube c (l + 2),
          vecNorm (G y - G z) ≤ K * vecNorm (y - z) ^ (1 / 2 : ℝ)) →
        MemVectorL2 (rotCube 1 c (l + 2)) G →
        |volumeAverage (rotCube 1 c (l + 2)) fun y ↦
            vecDot (G y) (matVecMul (a y - H) (F.grad y) - σ • F.grad y)| ≤
          C * (A + (3 : ℝ) ^ (((l + 2 : ℤ) : ℝ) / 2) * K) * σ * (1 + e) ^ 8 *
            (e * cubeOscillation (rotCube 1 c (l + 4)) (l + 4) F.toFun + D) := by
  obtain ⟨C₁, hC₁, hstep1⟩ := locPair_energy_le d
  obtain ⟨C₂, hC₂, hforce⟩ := locPair_forcing d
  obtain ⟨C₃, hC₃, henergy⟩ := exists_energy_forced_rotCube d
  obtain ⟨C₄, hC₄, hpoinc⟩ := exists_coarsePoincare_forced_rotCube d
  obtain ⟨C₅, hC₅, hdual⟩ := exists_abs_average_dot_le_holder d
  -- the constants: `X_f`, the two seminorms of `F_f`, that of `∇F` and the flux defect
  set s : ℝ := 1 / 8 with hs
  have hs0 : 0 < s := by norm_num [hs]
  have hs1 : s < 1 := by norm_num [hs]
  set k₁ : ℝ := C₃ * s ^ (-3 : ℝ) * 2 * C₂ with hk₁
  have hk₁0 : 0 < k₁ := by positivity
  set p₁ : ℝ := C₄ * s ^ (-(3 / 2) : ℝ) with hp₁
  set p₂ : ℝ := C₄ * s ^ (-3 : ℝ) with hp₂
  set p₃ : ℝ := C₄ * s ^ (-(9 / 2) : ℝ) with hp₃
  have hp₁0 : 0 < p₁ := by positivity
  have hp₂0 : 0 < p₂ := by positivity
  have hp₃0 : 0 < p₃ := by positivity
  set kg : ℝ := p₁ * 2 * k₁ + p₂ * 4 * C₂ with hkg
  set kf : ℝ := p₁ * 2 * k₁ + p₃ * 4 * C₂ with hkf
  set kF : ℝ := p₁ * 2 * C₁ + p₂ * 4 * C₂ with hkF
  set kd : ℝ := Real.sqrt (2 * (1 - (3 : ℝ) ^ (-(2 * s)))⁻¹) * (2 * (C₁ + k₁)) with hkd
  have hkg0 : 0 < kg := by positivity
  have hkf0 : 0 < kf := by positivity
  have hkF0 : 0 < kF := by positivity
  have hkd0 : 0 ≤ kd := by positivity
  set C : ℝ := kF + C₅ * (2 * kd + kf + kg) with hC
  have hC0 : 0 < C := by positivity
  refine ⟨C, hC0, fun c l a ν ha hsym H H' hH hH' σ σ' e hσ hσ1 hσ2 he he' g D hg hD hgH
    F hF ↦ ?_⟩
  have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have := locPair_isFiniteMeasure c (l + 2)
  have := locPair_isFiniteMeasure c (l + 4)
  have : IsFiniteMeasure (volumeMeasureOn (rotCube (1 : Mat d) c (l + 2))) :=
    locPair_isFiniteMeasure c (l + 2)
  have hUQ : (rotCube 1 c (l + 2)) ⊆ (rotCube 1 c (l + 4)) := locPair_rotCube_mono c (by omega)
  have hUdom := isOpenBoundedConvexDomain_rotCube h1 c (l + 2)
  set b : CoeffField d := fun y ↦ a y - H with hb
  have haU : IsUniformlyElliptic (rotCube 1 c (l + 2)) a := compare_isUniformlyElliptic_mono ha hUQ
  have hbU : IsUniformlyElliptic (rotCube 1 c (l + 2)) b := locPair_isUniformlyElliptic_sub haU hH
  have hbsym : ∀ y ζ, vecDot ζ (matVecMul (b y) ζ) = ν * vecNormSq ζ := fun y ζ ↦ by
    rw [hb, locPair_energy_sub_skew hH, hsym]
  have he0 : 0 ≤ e := (homogErrorS_nonneg (by norm_num) ..).trans he
  have h1e : 1 ≤ 1 + e := by linarith
  have hsσ : 0 < Real.sqrt σ := Real.sqrt_pos.2 hσ
  have hss : Real.sqrt σ * Real.sqrt σ = σ := Real.mul_self_sqrt hσ.le
  have hgU : MemVectorL2 (rotCube 1 c (l + 2)) g :=
    hg.mono_measure (Measure.restrict_mono hUQ le_rfl)
  set M := cubeOscillation (rotCube 1 c (l + 4)) (l + 4) F.toFun with hM
  have hM0 : 0 ≤ M := mul_nonneg (zpow_nonneg (by norm_num) _) (Real.sqrt_nonneg _)
  -- the forcing on `9Q`
  obtain ⟨hfin, hG⟩ := hforce c l (l + 2) s σ D hs0 (by norm_num [hs]) (by omega) hσ.le hD g hgH
  set Gs := (3 : ℝ) ^ (s * ((l + 2 : ℤ) : ℝ)) *
    (fracSeminorm s (rotCube 1 c (l + 2)) g).toReal with hGs
  have hGs0 : 0 ≤ Gs := mul_nonneg (Real.rpow_nonneg three_pos.le _) ENNReal.toReal_nonneg
  -- the functions `F`, `F_f` and `F_h` on `9Q`
  set FU := F.restrict hUdom.isOpen hUQ with hFU
  have hFUg : FU.grad = F.grad := rfl
  have hFUsol : IsDivFormWeakSolutionOn b (rotCube 1 c (l + 2)) FU g :=
    isDivFormWeakSolutionOn_restrict hUdom.isOpen hUQ
      (isDivFormWeakSolutionOn_sub_const_of_skew hH hF)
  obtain ⟨v, hv⟩ := compare_exists_dirichlet hUdom
    (by exact (rotCube_isDomain h1 c (l + 2)).2.2) hbU hgU
  set Ff := v.toH1Function with hFf
  set Fh := FU - Ff with hFh
  have hFhg : Fh.grad = fun y ↦ F.grad y - Ff.grad y := by rw [hFh, H1Function.sub_grad, hFUg]
  have hFL : MemVectorL2 (rotCube 1 c (l + 2)) F.grad := FU.grad_memVectorL2
  have hfL : MemVectorL2 (rotCube 1 c (l + 2)) Ff.grad := Ff.grad_memVectorL2
  have hhL : MemVectorL2 (rotCube 1 c (l + 2)) Fh.grad := Fh.grad_memVectorL2
  have hFhsol : IsDivFormWeakSolutionOn b (rotCube 1 c (l + 2)) Fh 0 := by
    intro φ
    have hφ := φ.toH1Function.grad_memVectorL2
    have hpt : ∀ y, vecDot (matVecMul (b y) (Fh.grad y)) (φ.toH1Function.grad y) =
        vecDot (matVecMul (b y) (F.grad y)) (φ.toH1Function.grad y) -
          vecDot (matVecMul (b y) (Ff.grad y)) (φ.toH1Function.grad y) := fun y ↦ by
      have hm : matVecMul (b y) (F.grad y - Ff.grad y) =
          matVecMul (b y) (F.grad y) - matVecMul (b y) (Ff.grad y) := Matrix.mulVec_sub _ _ _
      rw [hFhg]
      simp only [hm, vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    have h0 : ∫ y in rotCube 1 c (l + 2),
        vecDot ((0 : Vec d → Vec d) y) (φ.toH1Function.grad y) = 0 := by
      simp [vecDot]
    simp only [hpt]
    rw [integral_sub (locPair_integrable_dot (compare_memVectorL2_flux hbU hFL) hφ)
      (locPair_integrable_dot (compare_memVectorL2_flux hbU hfL) hφ), h0, neg_zero, sub_eq_zero]
    exact (hFUsol φ).trans (hv φ).symm
  -- energies
  have hen : ∀ w : H1Function (rotCube 1 c (l + 2)),
      volumeAverage (rotCube 1 c (l + 2)) (fun y ↦ vecDot (w.grad y) (matVecMul (b y) (w.grad y))) =
        ν * volumeAverage (rotCube 1 c (l + 2)) (fun y ↦ vecNormSq (w.grad y)) := fun w ↦ by
    simp only [hbsym, volumeAverage, integral_const_mul]
    ring
  set X := Real.sqrt (ν * volumeAverage (rotCube 1 c (l + 2)) fun y ↦ vecNormSq (F.grad y)) with hX
  set Xf := Real.sqrt (ν * volumeAverage (rotCube 1 c (l + 2)) fun y ↦ vecNormSq (Ff.grad y))
    with hXf
  have hX0 : 0 ≤ X := Real.sqrt_nonneg _
  have hXf0 : 0 ≤ Xf := Real.sqrt_nonneg _
  have hXle : X ≤ C₁ * (1 + e) ^ 7 * Real.sqrt σ * (M + D) :=
    hstep1 c l a ν ha hsym H' hH' σ σ' e hσ hσ1 hσ2 he' g D hg hD hgH F hF
  -- the ellipticity constants on `9Q`
  obtain ⟨hlam, hLam0, hLam, hlaminv⟩ := locPair_ellipticity (τ := s / 2) (q := 2)
    (Or.inl ⟨rfl, by norm_num [hs]⟩) hσ c (l + 2) b he
  set lam := lowerEllipticity (s / 2) (.finite 2) 1 c (l + 2) b with hlamdef
  set Lam := upperEllipticity (s / 2) (.finite 2) 1 c (l + 2) b with hLamdef
  have hlamh : lam ^ (-(1 / 2) : ℝ) ≤ 2 * (1 + e) / Real.sqrt σ := by
    rw [Real.rpow_neg hlam.le, ← Real.inv_rpow hlam.le, ← Real.sqrt_eq_rpow]
    refine (Real.sqrt_le_left (by positivity)).2 (hlaminv.trans_eq ?_)
    rw [div_pow, Real.sq_sqrt hσ.le]
    ring
  have hLamh : Lam ^ (1 / 2 : ℝ) ≤ 2 * (1 + e) * Real.sqrt σ := by
    rw [← Real.sqrt_eq_rpow]
    refine (Real.sqrt_le_left (by positivity)).2 (hLam.trans_eq ?_)
    rw [mul_pow, Real.sq_sqrt hσ.le]
    ring
  have hlamh0 : 0 ≤ lam ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hlam.le _
  have hLamh0 : 0 ≤ Lam ^ (1 / 2 : ℝ) := Real.rpow_nonneg hLam0 _
  -- (2.82) for `F_f`
  have hXfle : Xf ≤ k₁ * (1 + e) * Real.sqrt σ * D := by
    have h0g : (0 : H1Function (rotCube 1 c (l + 2))).grad = (0 : Vec d → Vec d) :=
      H1Function.zero_grad
    have h0fr : fracSeminorm s (rotCube 1 c (l + 2)) (0 : Vec d → Vec d) = 0 := by
      simp [fracSeminorm, vecNormSq, vecDot]
    have h0av : vecNorm (volumeAverageVec (rotCube 1 c (l + 2)) (0 : Vec d → Vec d)) = 0 := by
      have h : volumeAverageVec (rotCube 1 c (l + 2)) (0 : Vec d → Vec d) = 0 := by
        funext i
        simp [volumeAverageVec, volumeAverage]
      rw [h]
      simp [Homogenization.Book.Ch02.vecNorm]
    have h := (henergy 1 h1 c (l + 2) b hbU s hs0 hs1 g hgU hfin).1 Ff 0 hv
      (by rw [h0g, h0fr]; exact ENNReal.zero_ne_top)
      ⟨v, Filter.Eventually.of_forall fun y ↦ by simp [hFf]⟩
    rw [hen, ← hXf, h0g, h0fr, h0av, ← hlamdef, ← hGs] at h
    simp only [ENNReal.toReal_zero, mul_zero, add_zero] at h
    refine h.trans ?_
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hlamh (by positivity)) hG hGs0
      (by positivity)).trans_eq ?_
    rw [hk₁]
    field_simp
    rw [Real.sq_sqrt hσ.le]
  -- (2.79), (2.80) for `F_f` and `F`
  obtain ⟨hvg, hvf⟩ := hpoinc 1 h1 c (l + 2) b hbU s hs0 hs1 g hgU hfin Ff hv
  obtain ⟨hFg, -⟩ := hpoinc 1 h1 c (l + 2) b hbU s hs0 hs1 g hgU hfin FU hFUsol
  rw [hen, ← hXf, ← hlamdef, ← hGs, ← hp₁, ← hp₂] at hvg
  rw [hen, ← hXf, ← hlamdef, ← hLamdef, ← hGs, ← hp₁, ← hp₃] at hvf
  rw [hen, hFUg, ← hX, ← hlamdef, ← hGs, ← hp₁, ← hp₂] at hFg
  have hlam1 : lam⁻¹ * Gs ≤ 4 * C₂ * (1 + e) ^ 2 * D := by
    refine (mul_le_mul hlaminv hG hGs0 (by positivity)).trans_eq ?_
    field_simp
  have hhalfXf : lam ^ (-(1 / 2) : ℝ) * Xf ≤ 2 * k₁ * (1 + e) ^ 2 * D := by
    refine (mul_le_mul hlamh hXfle hXf0 (by positivity)).trans_eq ?_
    field_simp
  have hvg' : p₁ * lam ^ (-(1 / 2) : ℝ) * Xf + p₂ * lam⁻¹ * Gs ≤ kg * (1 + e) ^ 2 * D := by
    rw [mul_assoc, mul_assoc p₂]
    refine (add_le_add (mul_le_mul_of_nonneg_left hhalfXf hp₁0.le)
      (mul_le_mul_of_nonneg_left hlam1 hp₂0.le)).trans_eq ?_
    rw [hkg]
    ring
  have hvf' : p₁ * Lam ^ (1 / 2 : ℝ) * Xf + p₃ * Lam ^ (1 / 2 : ℝ) * lam ^ (-(1 / 2) : ℝ) * Gs ≤
      kf * (1 + e) ^ 2 * σ * D := by
    have hA : Lam ^ (1 / 2 : ℝ) * Xf ≤ 2 * k₁ * (1 + e) ^ 2 * σ * D := by
      refine (mul_le_mul hLamh hXfle hXf0 (by positivity)).trans_eq ?_
      linear_combination (2 * k₁ * (1 + e) ^ 2 * D) * hss
    have hB : Lam ^ (1 / 2 : ℝ) * lam ^ (-(1 / 2) : ℝ) * Gs ≤ 4 * C₂ * (1 + e) ^ 2 * σ * D := by
      refine (mul_le_mul (mul_le_mul hLamh hlamh hlamh0 (by positivity)) hG hGs0
        (by positivity)).trans_eq ?_
      field_simp
      ring
    have h := add_le_add (mul_le_mul_of_nonneg_left hA hp₁0.le)
      (mul_le_mul_of_nonneg_left hB hp₃0.le)
    refine le_of_eq_of_le (by ring) (h.trans_eq ?_)
    rw [hkf]
    ring
  have hMD : 0 ≤ M + D := add_nonneg hM0 hD
  have hFg' : p₁ * lam ^ (-(1 / 2) : ℝ) * X + p₂ * lam⁻¹ * Gs ≤ kF * (1 + e) ^ 8 * (M + D) := by
    have hA : lam ^ (-(1 / 2) : ℝ) * X ≤ 2 * C₁ * (1 + e) ^ 8 * (M + D) := by
      refine (mul_le_mul hlamh hXle hX0 (by positivity)).trans_eq ?_
      field_simp
    have hB : lam⁻¹ * Gs ≤ 4 * C₂ * (1 + e) ^ 8 * (M + D) := by
      refine hlam1.trans (mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ h1e (by norm_num)) (by positivity)) (le_add_of_nonneg_left hM0)
        hD (by positivity))
    rw [mul_assoc, mul_assoc p₂]
    refine (add_le_add (mul_le_mul_of_nonneg_left hA hp₁0.le)
      (mul_le_mul_of_nonneg_left hB hp₂0.le)).trans_eq ?_
    rw [hkF]
    ring
  have hkFC : kF ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨hFg.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hFg'.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkFC (by positivity)) hMD))
    (by positivity))), fun G A K hA hK hGA hGK hGmem ↦ ?_⟩
  -- (2.78) for `F_h`
  have hXh : Real.sqrt (ν * volumeAverage (rotCube 1 c (l + 2))
      fun y ↦ vecNormSq (Fh.grad y)) ≤ 2 * (X + Xf) := by
    have hν : 0 ≤ ν := by
      obtain ⟨lam0, hlam0, hco⟩ := haU.2
      have : (ae (volume.restrict (rotCube 1 c (l + 2)))).NeBot := by
        rw [ae_neBot, Ne, Measure.restrict_eq_zero]
        exact (hUdom.isOpen.measure_pos volume
          (by exact (rotCube_isDomain h1 c (l + 2)).2.2)).ne'
      obtain ⟨y, hy⟩ := hco.exists
      have h := hy (Pi.single 0 1)
      have hn : vecNormSq (Pi.single 0 1 : Vec d) = 1 := by
        simp [vecNormSq, vecDot, Pi.single_apply]
      rw [hsym, hn, mul_one, mul_one] at h
      exact hlam0.le.trans h
    have hsqint : ∀ w : Vec d → Vec d, MemVectorL2 (rotCube 1 c (l + 2)) w →
        IntegrableOn (fun y ↦ vecNormSq (w y)) (rotCube 1 c (l + 2)) :=
      fun w hw ↦ locPair_integrable_dot hw hw
    have hpt : ∀ y, vecNormSq (Fh.grad y) ≤
        2 * vecNormSq (F.grad y) + 2 * vecNormSq (Ff.grad y) := fun y ↦ by
      simp only [hFhg, vecNormSq, vecDot, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ by
        nlinarith only [sq_nonneg (F.grad y i + Ff.grad y i)]
    have hint : volumeAverage (rotCube 1 c (l + 2)) (fun y ↦ vecNormSq (Fh.grad y)) ≤
        2 * volumeAverage (rotCube 1 c (l + 2)) (fun y ↦ vecNormSq (F.grad y)) +
          2 * volumeAverage (rotCube 1 c (l + 2)) (fun y ↦ vecNormSq (Ff.grad y)) := by
      have h := integral_mono (hsqint _ hhL)
        (((hsqint _ hFL).const_mul 2).add ((hsqint _ hfL).const_mul 2)) hpt
      simp only [Pi.add_apply] at h
      rw [integral_add ((hsqint _ hFL).const_mul 2) ((hsqint _ hfL).const_mul 2),
        integral_const_mul, integral_const_mul] at h
      unfold volumeAverage
      refine (mul_le_mul_of_nonneg_left h (inv_nonneg.2 ENNReal.toReal_nonneg)).trans_eq ?_
      ring
    have h0 : ∀ w : Vec d → Vec d,
        0 ≤ volumeAverage (rotCube 1 c (l + 2)) (fun y ↦ vecNormSq (w y)) := fun w ↦
      mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg fun y ↦ vecNormSq_nonneg _)
    refine (Real.sqrt_le_left (by positivity)).2 ?_
    have hXsq : X ^ 2 = ν * volumeAverage (rotCube 1 c (l + 2)) fun y ↦ vecNormSq (F.grad y) :=
      Real.sq_sqrt (mul_nonneg hν (h0 _))
    have hXfsq : Xf ^ 2 = ν * volumeAverage (rotCube 1 c (l + 2)) fun y ↦ vecNormSq (Ff.grad y) :=
      Real.sq_sqrt (mul_nonneg hν (h0 _))
    refine (mul_le_mul_of_nonneg_left hint hν).trans ?_
    nlinarith only [hXsq, hXfsq, mul_nonneg hX0 hXf0, sq_nonneg X, sq_nonneg Xf]
  have hflux := besovNegSeminorm_fluxDefect_le h1 hbU hs0 hσ Fh hFhsol
  rw [hen] at hflux
  have herr : homogErrorS s 1 c (l + 2) b σ ≤ e :=
    (homogErrorS_antitone (by norm_num) (by norm_num [hs]) ..).trans he
  have herr0 : 0 ≤ homogErrorS s 1 c (l + 2) b σ := homogErrorS_nonneg hs0 ..
  have hXsum : X + Xf ≤ (C₁ + k₁) * (1 + e) ^ 7 * Real.sqrt σ * (M + D) := by
    have h : Xf ≤ k₁ * (1 + e) ^ 7 * Real.sqrt σ * (M + D) := by
      refine hXfle.trans (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_self_pow₀ h1e (by norm_num)) hk₁0.le) hsσ.le) (le_add_of_nonneg_left hM0) hD
        (by positivity))
    refine (add_le_add hXle h).trans_eq ?_
    ring
  have hflux' : besovNegSeminorm s 1 c (l + 2)
        (fun y ↦ matVecMul (b y) (Fh.grad y) - σ • Fh.grad y) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (s * ((l + 2 : ℤ) : ℝ)) *
        (kd * σ * (1 + e) ^ 7 * e * (M + D))) := by
    refine hflux.trans (ENNReal.ofReal_le_ofReal ?_)
    have hsq : Real.sqrt (2 * σ * (1 - (3 : ℝ) ^ (-(2 * s)))⁻¹) =
        Real.sqrt (2 * (1 - (3 : ℝ) ^ (-(2 * s)))⁻¹) * Real.sqrt σ := by
      rw [mul_right_comm]
      refine Real.sqrt_mul (mul_nonneg zero_le_two (inv_nonneg.2 (sub_nonneg.2
        (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith))))) _
    have hXh' := hXh.trans (mul_le_mul_of_nonneg_left hXsum zero_le_two)
    rw [hsq]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left herr (by positivity)) hXh'
      (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
    rw [hkd]
    linear_combination (Real.sqrt (2 * (1 - (3 : ℝ) ^ (-(2 * s)))⁻¹) *
      (3 : ℝ) ^ (s * ((l + 2 : ℤ) : ℝ)) * e * (2 * (C₁ + k₁)) * (1 + e) ^ 7 * (M + D)) * hss
  -- the duality on the three pieces
  set W := A + (3 : ℝ) ^ (((l + 2 : ℤ) : ℝ) / 2) * K with hW
  have hW0 : 0 ≤ W := by positivity
  have hpair : ∀ (f : Vec d → Vec d) (B : ℝ), 0 ≤ B → MemVectorL2 (rotCube 1 c (l + 2)) f →
      besovNegSeminorm s 1 c (l + 2) f ≤
        ENNReal.ofReal ((3 : ℝ) ^ (s * ((l + 2 : ℤ) : ℝ)) * B) →
      |volumeAverage (rotCube 1 c (l + 2)) fun y ↦ vecDot (G y) (f y)| ≤ C₅ * W * B :=
    fun f B hB hf hfB ↦ by
    rw [compare_rotCube_one] at hf ⊢
    exact hdual c (l + 2) G f A K B hA hK hB hGA hGK hf hfB
  have hb1 : MemVectorL2 (rotCube 1 c (l + 2))
      fun y ↦ matVecMul (b y) (Fh.grad y) - σ • Fh.grad y :=
    (compare_memVectorL2_flux hbU hhL).sub (hhL.const_smul σ)
  have hb2 : MemVectorL2 (rotCube 1 c (l + 2)) fun y ↦ matVecMul (b y) (Ff.grad y) :=
    compare_memVectorL2_flux hbU hfL
  have P1 := hpair _ (kd * σ * (1 + e) ^ 7 * e * (M + D)) (by positivity) hb1 hflux'
  have P2 := hpair _ (kf * (1 + e) ^ 2 * σ * D) (by positivity) hb2
    (hvf.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hvf' (by positivity))))
  have P3 := hpair _ (kg * (1 + e) ^ 2 * D) (by positivity) hfL
    (hvg.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hvg' (by positivity))))
  have hsplit : volumeAverage (rotCube 1 c (l + 2)) (fun y ↦
        vecDot (G y) (matVecMul (a y - H) (F.grad y) - σ • F.grad y)) =
      volumeAverage (rotCube 1 c (l + 2))
          (fun y ↦ vecDot (G y) (matVecMul (b y) (Fh.grad y) - σ • Fh.grad y)) +
        volumeAverage (rotCube 1 c (l + 2)) (fun y ↦ vecDot (G y) (matVecMul (b y) (Ff.grad y))) -
        σ * volumeAverage (rotCube 1 c (l + 2)) (fun y ↦ vecDot (G y) (Ff.grad y)) := by
    have hpt : ∀ y, vecDot (G y) (matVecMul (a y - H) (F.grad y) - σ • F.grad y) =
        vecDot (G y) (matVecMul (b y) (Fh.grad y) - σ • Fh.grad y) +
          vecDot (G y) (matVecMul (b y) (Ff.grad y)) -
          σ * vecDot (G y) (Ff.grad y) := fun y ↦ by
      have hm : matVecMul (b y) (F.grad y - Ff.grad y) =
          matVecMul (b y) (F.grad y) - matVecMul (b y) (Ff.grad y) := Matrix.mulVec_sub _ _ _
      rw [show a y - H = b y from rfl, hFhg]
      simp only [hm, vecDot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have i1 := locPair_integrable_dot hGmem hb1
    have i2 := locPair_integrable_dot hGmem hb2
    have i3 := (locPair_integrable_dot hGmem hfL).const_mul σ
    simp only [volumeAverage, hpt]
    have i12 : Integrable (fun y ↦
        vecDot (G y) (matVecMul (b y) (Fh.grad y) - σ • Fh.grad y) +
          vecDot (G y) (matVecMul (b y) (Ff.grad y)))
        (volume.restrict (rotCube 1 c (l + 2))) := i1.add i2
    rw [integral_sub i12 i3, integral_add i1 i2, integral_const_mul]
    ring
  rw [hsplit]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos hσ]
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add P1 P2))
    (mul_le_mul_of_nonneg_left P3 hσ.le)).trans ?_
  -- collect
  set Z := e * M + D with hZ
  have hZ0 : 0 ≤ Z := add_nonneg (mul_nonneg he0 hM0) hD
  have h28 : (1 + e) ^ 2 ≤ (1 + e) ^ 8 := pow_le_pow_right₀ h1e (by norm_num)
  have hDZ : D ≤ Z := le_add_of_nonneg_left (mul_nonneg he0 hM0)
  have hB1 : (1 + e) ^ 7 * (e * (M + D)) ≤ 2 * ((1 + e) ^ 8 * Z) := by
    have h : e * (M + D) ≤ (1 + e) * Z := by
      have h0 : 0 ≤ e * (e * M) := mul_nonneg he0 (mul_nonneg he0 hM0)
      rw [hZ]
      nlinarith only [h0, hD, he0, mul_nonneg he0 hD, mul_nonneg he0 hM0]
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
    have h8 : (1 + e) ^ 7 * ((1 + e) * Z) = (1 + e) ^ 8 * Z := by ring
    have : 0 ≤ (1 + e) ^ 8 * Z := by positivity
    linarith
  have hB2 : (1 + e) ^ 2 * D ≤ (1 + e) ^ 8 * Z := mul_le_mul h28 hDZ hD (by positivity)
  have hfinal : kd * ((1 + e) ^ 7 * (e * (M + D))) + kf * ((1 + e) ^ 2 * D) +
      kg * ((1 + e) ^ 2 * D) ≤ (2 * kd + kf + kg) * ((1 + e) ^ 8 * Z) := by
    refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hB1 hkd0)
      (mul_le_mul_of_nonneg_left hB2 hkf0.le))
      (mul_le_mul_of_nonneg_left hB2 hkg0.le)).trans_eq ?_
    ring
  have hCle : C₅ * (2 * kd + kf + kg) ≤ C := le_add_of_nonneg_left hkF0.le
  calc _ = C₅ * W * σ * (kd * ((1 + e) ^ 7 * (e * (M + D))) + kf * ((1 + e) ^ 2 * D) +
          kg * ((1 + e) ^ 2 * D)) := by ring
    _ ≤ C₅ * W * σ * ((2 * kd + kf + kg) * ((1 + e) ^ 8 * Z)) :=
      mul_le_mul_of_nonneg_left hfinal (by positivity)
    _ = C₅ * (2 * kd + kf + kg) * (W * σ * (1 + e) ^ 8 * Z) := by ring
    _ ≤ C * (W * σ * (1 + e) ^ 8 * Z) := mul_le_mul_of_nonneg_right hCle (by positivity)
    _ = _ := by ring

end AnomalousScaling.LocalStability
