module

public import IntermittentField.Exponents.Replacement.Bilinear.Pair
public import IntermittentField.Exponents.Replacement.Local.Flux
public import IntermittentField.Exponents.Replacement.Local.Poincare
import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.Prelim.HomogDet.CompareNorms
import AnomalousScaling.Prelim.Compare.Flux
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Exports.ABKInputsP3

/-!
# The per-cube bilinear bound of Lemma 8.3, Step 1

On a cube `T = x + □_ℓ`, in original coordinates (08:119–128): for a solution `f`, a solution `g`, a smooth
vector field `b` with `|b| ≤ M` and Lipschitz constant `L`, and a constant `c`,
`|⨍_T b·a∇f (g-c)| ≤ C Z σ^{1/2} (ν⨍|∇f|²)^{1/2} (M 3^ℓ Z σ^{-1/2} (ν⨍|∇g|²)^{1/2} + (M + L 3^ℓ) ‖g - c‖)`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict)
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

theorem exrepl_matVecMul_one (v : Vec d) : matVecMul (1 : Mat d) v = v := Matrix.one_mulVec v

/-- Averages over `x + □_ℓ` are the averages over `□_ℓ` of the translated function. -/
theorem exrepl_bil_avg (x : Vec d) (ℓ : ℤ) (f : Vec d → ℝ) :
    volumeAverage (rotCube (1 : Mat d) x ℓ) f = cubeAverage (originCube d ℓ) fun y ↦ f (y + x) := by
  have h := volumeAverage_comp_rigid (one_mem _) x (rotCube (1 : Mat d) x ℓ) f
  rw [show (fun y ↦ matVecMul (1 : Mat d) (y + x)) ⁻¹' rotCube (1 : Mat d) x ℓ =
    openCubeSet (originCube d ℓ) by
      simpa only [add_zero, cube_zero_eq] using preimage_rigid_rotCube (one_mem _) x 0 ℓ] at h
  simp only [exrepl_matVecMul_one] at h
  rw [cubeAverage_eq_integral_normalizedCubeMeasure, integral_normalizedCubeMeasure_eq_volumeAverage]
  exact h.symm

private theorem exrepl_bil_cube_aux (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (ℓ : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (rotCube 1 x ℓ) a → ∀ ν : ℝ, 0 < ν →
      (∀ᵐ p ∂volume.restrict (rotCube 1 x ℓ), symmPart (a p) = ν • (1 : Mat d)) →
      ∀ σ Z : ℝ, 0 < σ → 1 + homogErrorS (1 / 32) 1 x ℓ a σ ≤ Z →
      ∀ f g : H1Function (rotCube 1 x ℓ),
      IsDivFormWeakSolutionOn a (rotCube 1 x ℓ) f 0 → IsDivFormWeakSolutionOn a (rotCube 1 x ℓ) g 0 →
      ∀ (b : Vec d → Vec d) (M L c : ℝ), 0 ≤ L → (∀ y, ‖b y‖ ≤ M) →
      (∀ y y', ‖b y - b y'‖ ≤ L * ‖y - y'‖) →
      |volumeAverage (rotCube 1 x ℓ) fun y ↦ vecDot (b y) (matVecMul (a y) (f.grad y)) * (g y - c)| ≤
        C * Z * √σ * √(ν * volumeAverage (rotCube 1 x ℓ) fun p ↦ vecNormSq (f.grad p)) *
          (M * (3 : ℝ) ^ ℓ * Z * (√σ)⁻¹ *
              √(ν * volumeAverage (rotCube 1 x ℓ) fun p ↦ vecNormSq (g.grad p)) +
            (M + L * (3 : ℝ) ^ ℓ) * √(volumeAverage (rotCube 1 x ℓ) fun y ↦ (g y - c) ^ 2)) := by
  obtain ⟨C₂, hC₂, H₂⟩ := exrepl_flux_projection d
  obtain ⟨C₃, hC₃, H₃⟩ := exrepl_poincare_projection d
  set K : ℝ := (3 : ℝ) ^ (1 / 4 : ℝ) * (1 - (3 : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ with hK
  have hK0 : 0 ≤ K := by
    have : (3 : ℝ) ^ (-(1 / 4 : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    have := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (1 / 4 : ℝ)
    exact mul_nonneg this.le (inv_nonneg.2 (by linarith))
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  refine ⟨d * C₂ * (1 + K + K * C₃), mul_pos (mul_pos hd hC₂)
    (by nlinarith [mul_nonneg hK0 hC₃.le]), ?_⟩
  intro x ℓ a ha ν hν hs σ Z hσ hZ f g hf hg b M L c hL0 hM hL
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hE0 : 0 ≤ homogErrorS (1 / 32) 1 x ℓ a σ := homogErrorS_nonneg (by norm_num) ..
  have hZ0 : 0 ≤ Z := by linarith only [hE0, hZ]
  set Df := ν * volumeAverage (rotCube 1 x ℓ) fun p ↦ vecNormSq (f.grad p) with hDf
  set Dg := ν * volumeAverage (rotCube 1 x ℓ) fun p ↦ vecNormSq (g.grad p) with hDg
  set Q := originCube d ℓ with hQ
  set g' := H1Function.rigidPull (R := 1) (one_mem _) x ℓ g with hg'
  set ψ : Vec d → ℝ := fun y ↦ g'.toFun y - c with hψ
  set G : Fin d → Vec d → ℝ := fun i y ↦
    rigidPullVec 1 x (fun p ↦ matVecMul (a p) (f.grad p)) y i with hG
  have hψL : MemLp ψ 2 (normalizedCubeMeasure Q) := (g'.memL2_normalizedCubeMeasure).sub (memLp_const c)
  have hGL : ∀ i, MemLp (G i) 2 (normalizedCubeMeasure Q) := by
    intro i
    have hwL : MemVectorL2 (rotCube 1 x ℓ) f.grad := MemLp.of_eval fun i ↦ f.gradMemL2 i
    exact memL2On_openCubeSet_normalizedCubeMeasure
      (MemLp.eval (memVectorL2_rigidPullVec (one_mem _) (compare_memVectorL2_flux ha hwL)) i)
  have hint : (fun y ↦ vecDot (b (y + x)) (matVecMul (a (y + x)) (f.grad (y + x))) *
      (g (y + x) - c)) = fun y ↦ ∑ i, b (y + x) i * ψ y * G i y := by
    funext y
    simp only [vecDot, Finset.sum_mul, hψ, hG, rigidPullVec, exrepl_matVecMul_one, hg',
      H1Function.rigidPull_toFun, matTranspose, Matrix.transpose_one]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [exrepl_bil_avg, hint]
  have hbi : ∀ i y, |b (y + x) i| ≤ M := fun i y ↦
    (Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm _ i).trans (hM _))
  have hLi : ∀ i y y', |b (y + x) i - b (y' + x) i| ≤ L * ‖y - y'‖ := fun i y y' ↦ by
    have := (norm_le_pi_norm (b (y + x) - b (y' + x)) i).trans (hL (y + x) (y' + x))
    simpa [Real.norm_eq_abs, add_sub_add_right_eq_sub] using this
  have hmem := fun i ↦ exrepl_bil_memLp Q hψL hL0 (hbi i) (hLi i)
  have hsum : cubeAverage Q (fun y ↦ ∑ i, b (y + x) i * ψ y * G i y) =
      ∑ i, cubeAverage Q (fun y ↦ b (y + x) i * ψ y * G i y) := by
    simp only [cubeAverage_eq_integral_normalizedCubeMeasure]
    exact integral_finsetSum _ fun i _ ↦ (hmem i).integrable_mul (hGL i)
  set A := C₃ * (3 : ℝ) ^ ℓ * Z * (√σ)⁻¹ * √Dg with hA
  set B := C₂ * Z * √σ * √Df with hB
  have hAj : ∀ j : ℕ, √(cubeBesovDepthAverage Q 2 ψ j) ≤ A * (3 : ℝ) ^ (-(3 / 4 : ℝ) * j) := fun j ↦ by
    have := H₃ x ℓ a ha ν hν hs 0 (by simp [matTranspose]) σ Z hσ
      (by simpa only [sub_zero] using hZ) g hg c j
    exact this.trans_eq (by rw [hA]; ring)
  have hBj : ∀ i, ∀ j : ℕ, √(cubeBesovCircDepthAverage Q 2 (G i) j) ≤
      B * (3 : ℝ) ^ ((1 / 4 : ℝ) * j) := fun i j ↦
    (Real.sqrt_le_sqrt (exrepl_circ_le_negVec Q _ i j)).trans
      ((H₂ x ℓ a ha ν hν hs σ Z hσ hZ f hf j).trans_eq (by rw [hB]; ring))
  have hn : cubeLpNorm Q 2 ψ = √(volumeAverage (rotCube 1 x ℓ) fun y ↦ (g y - c) ^ 2) := by
    rw [exrepl_bil_avg, ← Real.sqrt_sq (cubeLpNorm_nonneg _ _ _), exrepl_loc_sq_eq Q hψL,
      ← cubeAverage_eq_integral_normalizedCubeMeasure]
    simp only [hψ, hg', H1Function.rigidPull_toFun, exrepl_matVecMul_one]
    rfl
  have hpair := fun i ↦ exrepl_bil_pair Q hψL (hGL i) hL0 (hbi i) (hLi i) hAj (hBj i)
  have hsf : cubeScaleFactor Q = (3 : ℝ) ^ ℓ := cubeScaleFactor_originCube ℓ
  simp only [hsf] at hpair
  set n := cubeLpNorm Q 2 ψ with hnn
  rw [hsum, ← hn]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ hpair i).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    show (M * A + L * ((3 : ℝ) ^ ℓ * n)) * B * (3 : ℝ) ^ (1 / 4 : ℝ) *
      (1 - (3 : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ = (M * A + L * ((3 : ℝ) ^ ℓ * n)) * B * K by rw [hK]; ring]
  have hn0 : 0 ≤ n := cubeLpNorm_nonneg _ _ _
  have h3 : (0 : ℝ) < 3 ^ ℓ := zpow_pos (by norm_num) _
  have hX : 0 ≤ M * (3 : ℝ) ^ ℓ * Z * (√σ)⁻¹ * √Dg := by positivity
  have hpM : 0 ≤ M * n := mul_nonneg hM0 hn0
  have hpL : 0 ≤ L * (3 : ℝ) ^ ℓ * n := by positivity
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hin : M * n + K * (C₃ * (M * (3 : ℝ) ^ ℓ * Z * (√σ)⁻¹ * √Dg) + L * (3 : ℝ) ^ ℓ * n) ≤
      (1 + K + K * C₃) * (M * (3 : ℝ) ^ ℓ * Z * (√σ)⁻¹ * √Dg + (M + L * (3 : ℝ) ^ ℓ) * n) := by
    nlinarith [mul_nonneg hK0 hX, mul_nonneg hK0 hpM, mul_nonneg (mul_nonneg hK0 hC₃.le) hpM,
      mul_nonneg (mul_nonneg hK0 hC₃.le) hpL, mul_nonneg (mul_nonneg hK0 hC₃.le) hX]
  calc _ = d * B * (M * n + K * (C₃ * (M * (3 : ℝ) ^ ℓ * Z * (√σ)⁻¹ * √Dg) +
          L * (3 : ℝ) ^ ℓ * n)) := by rw [hA]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hin (by positivity)
    _ = _ := by rw [hB]; ring

/-- The per-cube estimate, for solutions on an open set `A` containing the cube `x + □_ℓ`. -/
theorem exrepl_bil_cube (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : Set (Vec d)}, IsOpen A → ∀ (x : Vec d) (ℓ : ℤ),
      rotCube (1 : Mat d) x ℓ ⊆ A → ∀ a : CoeffField d, IsUniformlyElliptic A a → ∀ ν : ℝ, 0 < ν →
      (∀ᵐ p ∂volume.restrict A, symmPart (a p) = ν • (1 : Mat d)) →
      ∀ σ Z : ℝ, 0 < σ → 1 + homogErrorS (1 / 32) 1 x ℓ a σ ≤ Z → ∀ f g : H1Function A,
      IsDivFormWeakSolutionOn a A f 0 → IsDivFormWeakSolutionOn a A g 0 →
      ∀ (b : Vec d → Vec d) (M L c : ℝ), 0 ≤ L → (∀ y, ‖b y‖ ≤ M) →
      (∀ y y', ‖b y - b y'‖ ≤ L * ‖y - y'‖) →
      |volumeAverage (rotCube 1 x ℓ) fun y ↦ vecDot (b y) (matVecMul (a y) (f.grad y)) * (g y - c)| ≤
        C * Z * √σ * √(ν * volumeAverage (rotCube 1 x ℓ) fun p ↦ vecNormSq (f.grad p)) *
          (M * (3 : ℝ) ^ ℓ * Z * (√σ)⁻¹ *
              √(ν * volumeAverage (rotCube 1 x ℓ) fun p ↦ vecNormSq (g.grad p)) +
            (M + L * (3 : ℝ) ^ ℓ) * √(volumeAverage (rotCube 1 x ℓ) fun y ↦ (g y - c) ^ 2)) := by
  obtain ⟨C, hC, H⟩ := exrepl_bil_cube_aux d
  refine ⟨C, hC, fun {A} hA x ℓ hsub a ha ν hν hs σ Z hσ hZ f g hf hg b M L c hL0 hM hL ↦ ?_⟩
  have hV : IsOpen (rotCube (1 : Mat d) x ℓ) := by
    rw [compare_rotCube_one]; exact (cube_isDomain x ℓ).1
  exact H x ℓ a (compare_isUniformlyElliptic_mono ha hsub) ν hν
    (ae_restrict_of_ae_restrict_of_subset hsub hs) σ Z hσ hZ (f.restrict hV hsub) (g.restrict hV hsub)
    (isDivFormWeakSolutionOn_restrict hV hsub hf) (isDivFormWeakSolutionOn_restrict hV hsub hg) b M L c
    hL0 hM hL

/-- Oscillation (e.ex.osc, 08:126): `‖g - (g)_T‖_{L̲²(T)} ≤ C 3^ℓ Z σ^{-1/2} (ν⨍_T|∇g|²)^{1/2}`. -/
theorem exrepl_bil_osc (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : Set (Vec d)}, IsOpen A → ∀ (x : Vec d) (ℓ : ℤ),
      rotCube (1 : Mat d) x ℓ ⊆ A → ∀ a : CoeffField d, IsUniformlyElliptic A a → ∀ ν : ℝ, 0 < ν →
      (∀ᵐ p ∂volume.restrict A, symmPart (a p) = ν • (1 : Mat d)) →
      ∀ σ Z : ℝ, 0 < σ → 1 + homogErrorS (1 / 32) 1 x ℓ a σ ≤ Z → ∀ g : H1Function A,
      IsDivFormWeakSolutionOn a A g 0 →
      Algsuperdiff.Section4.Support.normalizedL2On (rotCube 1 x ℓ)
          (fun y ↦ g y - volumeAverage (rotCube 1 x ℓ) g) ≤
        C * (3 : ℝ) ^ ℓ * Z * (√σ)⁻¹ *
          √(ν * volumeAverage (rotCube 1 x ℓ) fun p ↦ vecNormSq (g.grad p)) := by
  obtain ⟨C, hC, H⟩ := exproj_osc (d := d)
  refine ⟨√C, Real.sqrt_pos.2 hC, fun {A} hA x ℓ hsub a ha ν hν hs σ Z hσ hZ g hg ↦ ?_⟩
  have hV : IsOpen (rotCube (1 : Mat d) x ℓ) := by
    rw [compare_rotCube_one]; exact (cube_isDomain x ℓ).1
  have h := H x ℓ a (compare_isUniformlyElliptic_mono ha hsub) ν hν
    (ae_restrict_of_ae_restrict_of_subset hsub hs) 0 (by simp [matTranspose]) σ Z hσ
    (by simpa only [sub_zero] using hZ) (g.restrict hV hsub) (isDivFormWeakSolutionOn_restrict hV hsub hg)
  simp only [cubeOscillation] at h
  set D := ν * volumeAverage (rotCube (1 : Mat d) x ℓ) fun p ↦ vecNormSq (g.grad p) with hD
  set o := Algsuperdiff.Section4.Support.normalizedL2On (rotCube 1 x ℓ)
    (fun y ↦ g y - volumeAverage (rotCube 1 x ℓ) g) with ho
  have h' : σ * ((3 : ℝ) ^ (-ℓ) * o) ^ 2 ≤ C * Z ^ 2 * D := h
  have h3 : (0 : ℝ) < 3 ^ ℓ := zpow_pos (by norm_num) _
  have ho0 : 0 ≤ o := Real.sqrt_nonneg _
  have hD0 : 0 ≤ D := mul_nonneg hν.le (mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
    (integral_nonneg fun _ ↦ vecNormSq_nonneg _))
  have hZ0 : 0 ≤ Z := by
    have := homogErrorS_nonneg (by norm_num : (0 : ℝ) < 1 / 32) 1 x ℓ a σ
    linarith
  have hco0 : 0 ≤ (3 : ℝ) ^ (-ℓ) * o := by positivity
  have hr0 : 0 ≤ √C * Z * (√σ)⁻¹ * √D := by positivity
  have hco : (3 : ℝ) ^ (-ℓ) * o ≤ √C * Z * (√σ)⁻¹ * √D := by
    refine le_of_sq_le_sq ?_ hr0
    have hs : (0 : ℝ) < σ := hσ
    have : σ * ((3 : ℝ) ^ (-ℓ) * o) ^ 2 ≤ σ * (√C * Z * (√σ)⁻¹ * √D) ^ 2 := by
      refine h'.trans_eq ?_
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hC.le, Real.sq_sqrt hD0, inv_pow, Real.sq_sqrt hσ.le]
      field_simp
    exact le_of_mul_le_mul_left this hs
  have e : o = (3 : ℝ) ^ ℓ * ((3 : ℝ) ^ (-ℓ) * o) := by
    rw [← mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, one_mul]
  rw [e]
  calc _ ≤ (3 : ℝ) ^ ℓ * (√C * Z * (√σ)⁻¹ * √D) := mul_le_mul_of_nonneg_left hco h3.le
    _ = _ := by ring

end IntermittentField
