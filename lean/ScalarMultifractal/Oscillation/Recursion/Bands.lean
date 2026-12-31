module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import ScalarMultifractal.Oscillation.Window.Cell
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Exponents.Conventions.Frob.Jensen
import IntermittentField.Exponents.Oscillation.Sum.Linear
import IntermittentField.Exponents.Oscillation.Sum.Meas
import IntermittentField.Exponents.Projections.Face
import IntermittentField.Inviscid.Limit.Solution
import MatrixChaos.Noise.Moments3.Step
import ScalarMultifractal.Growth.Directions.Compact
import ScalarMultifractal.Growth.Holder.Main
import ScalarMultifractal.Growth.Short.Main
import AnomalousScaling.Frozen.Defs.blockLength
import ScalarMultifractal.Oscillation.Depth.CellSum
import ScalarMultifractal.Oscillation.Depth.GradBounds
import ScalarMultifractal.Oscillation.Depth.Moments

/-!
# The short and the far depths of the recursion

`sections/06-pressure.tex:121` (Step 3 of the proof of Proposition 6.5(a)). For cells `I` of scale `-m` contained in a
compact `K ⊆ D`, the weighted norm `(∑_I |I| 𝔼 L_j(I)^p)^{1/p}` is at most `A 3^{(d+P)j} 𝒮⁰_p(m)^{1/p}` (Lemma 6.4(a),
(c)), and at most `C 3^{(m+j)/2}` (Lemma 6.4(d)).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField
  ScalarMultifractal.Oscillation.Window
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace ScalarMultifractal.Oscillation.Recursion

variable {d : ℕ}

/-- `|𝔹_Q ξ|` is a.e. measurable for the cells `Q` of `D`. -/
theorem exists_aemeasurable_cellSlope (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ) (y : Fin d → ℤ), cube (latticePt n y) n ⊆ cube 0 0 → ∀ ξ : Vec d,
        AEMeasurable (fun ω ↦ ENNReal.ofReal (vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt n y) n ω) ξ)))
          M.P.toMeasure := by
  obtain ⟨γ₀, hγ₀, H⟩ := exosc_aemeasurable_cellMatrix d hd cstar hcstar
  refine ⟨γ₀, hγ₀, fun γ hγ hle M hM hrot n y hy ξ ↦ ?_⟩
  exact (H γ hγ hle M hM hrot n y hy (fun B ↦ vecNorm (matVecMul B ξ))
    (by unfold vecNorm matVecMul; fun_prop)).ennreal_ofReal

/-- **The short depths**: `(∑_I |I| 𝔼 L_j(I)^p)^{1/p} ≤ A 3^{(d+P)j} 𝒮⁰_p(m)^{1/p}` for cells `I ⊆ K` of scale `-m`. -/
theorem exists_short_band (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (P : ℝ) (hP : 1 ≤ P) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ K : Set (Vec d), IsCompact K → K ⊆ cube 0 0 →
      ∃ A : ℝ, 1 ≤ A ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ ξ : Vec d, vecNorm ξ = 1 → ∀ p ∈ Set.Icc 1 P, ∀ e' : Vec d, vecNorm e' = 1 →
      ∀ (m : ℕ) (hm : 2 ≤ (m : ℤ)) (j : ℕ) (S : Finset (Fin d → ℤ)),
        (∀ y ∈ S, y ∈ cellIndex d (-(m : ℤ)) 0 ∧ cube (latticePt (-(m : ℤ)) y) (-(m : ℤ)) ⊆ K) →
        (∑ y ∈ S, volume (cube (latticePt (-(m : ℤ)) y) (-(m : ℤ))) * ∫⁻ ω, cellMax y (-(m : ℤ)) (-((m : ℤ) + j))
            (fun c ↦ matVecMul (inviscidCellMatrix 0 c (-((m : ℤ) + j)) ω) ξ) ^ p ∂M.P.toMeasure) ^ (1 / p) ≤
          ENNReal.ofReal (A * (3 : ℝ) ^ ((d + P) * j)) * inviscidStructureFn M e' p m hm ^ (1 / p) := by
  obtain ⟨γ₁, hγ₁, H₁⟩ := exists_aemeasurable_cellSlope d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, H₂⟩ := Growth.exists_compact_sum_le d hd cstar hcstar P hP
  obtain ⟨γ₃, C, hγ₃, hC, H₃⟩ := Growth.exists_inviscidStructureFn_short_growth d hd cstar hcstar (5 / 6)
    (by norm_num) 1 P le_rfl hP
  refine ⟨min γ₁ (min γ₂ γ₃), by positivity, fun γ hγ hle K hK hKD ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨CK, hCK, H₂⟩ := H₂ γ hγ hle.2.1 K hK hKD
  obtain ⟨hexp, Cg, hCg, H₃⟩ := H₃ γ hγ hle.2.2
  refine ⟨max 1 (CK * Cg), le_max_left _ _, fun M hM hrot ξ hξ p hp e' he' m hm j S hS ↦ ?_⟩
  have hp0 : 0 < p := zero_lt_one.trans_le hp.1
  have hinv : 0 ≤ 1 / p := by positivity
  have hinv1 : 1 / p ≤ 1 := (div_le_one hp0).2 hp.1
  set r : ℝ := γ * growthExponent d p * (1 + C / blockLength (5 / 6) γ) with hr
  have hrP : r ≤ P := by linarith only [hexp p hp, hp.1, hp.2]
  set F := inviscidStructureFn M e' p m hm
  have hfrob (B : Mat d) : vecNorm (matVecMul B ξ) ≤ MatrixChaos.frobNorm B := by
    simpa only [matTranspose, Matrix.transpose_transpose, MatrixChaos.Noise.noise_frobNorm_transpose] using
      exconv_vecNorm_transpose_le_frobNorm (matTranspose B) hξ
  have hcell : ∀ y ∈ cellIndex d (-((m : ℤ) + j)) 0, cube (latticePt (-((m : ℤ) + j)) y) (-((m : ℤ) + j)) ⊆ cube 0 0 :=
    fun y hy ↦ by
      have := (cube_cellPartition (show -((m : ℤ) + j) ≤ 0 by omega) (0 : Vec d)).2.1 y hy
      rwa [zero_add] at this
  have hsum := Depth.sum_lintegral_iSup_rpow_le M.P.toMeasure hp0 m j hS
    (fun c ω ↦ ENNReal.ofReal (vecNorm (matVecMul (inviscidCellMatrix 0 c (-((m : ℤ) + j)) ω) ξ)))
    fun y hy _ ↦ H₁ γ hγ hle.1 M hM hrot _ y (hcell y hy) ξ
  have hfin : {y | y ∈ cellIndex d (-((m : ℤ) + j)) 0 ∧
      (cube (latticePt (-((m : ℤ) + j)) y) (-((m : ℤ) + j)) ∩ K).Nonempty}.Finite :=
    (finite_cellIndex d _ 0).subset fun _ h ↦ h.1
  have hB := (H₂ M hM hrot p hp.1 hp.2 e' he' ((m : ℤ) + j) (by omega)).2
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hsum hB
  have hle' : ∑ y ∈ hfin.toFinset, volume (cube (latticePt (-((m : ℤ) + j)) y) (-((m : ℤ) + j))) *
      ∫⁻ ω, ENNReal.ofReal (vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-((m : ℤ) + j)) y)
        (-((m : ℤ) + j)) ω) ξ)) ^ p ∂M.P.toMeasure ≤
      ENNReal.ofReal CK * (ENNReal.ofReal (Cg * (3 : ℝ) ^ (r * j)) * F) := by
    refine (Finset.sum_le_sum fun y _ ↦ mul_le_mul' le_rfl (lintegral_mono fun ω ↦ ?_)).trans
      (hB.trans (mul_le_mul' le_rfl (H₃ M hM hrot p hp e' he' m hm j)))
    rw [ENNReal.ofReal_rpow_of_nonneg (vecNorm_nonneg _) hp0.le]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (vecNorm_nonneg _) (hfrob _) hp0.le)
  set Y : ℝ := max 1 (CK * Cg) * (3 : ℝ) ^ ((d + P) * j) with hY
  have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
  have hY1 : 1 ≤ Y := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (Real.one_le_rpow (by norm_num) (by positivity))
  have hXY : (3 : ℝ) ^ (d * j) * (CK * (Cg * (3 : ℝ) ^ (r * j))) ≤ Y := by
    have h3 : (3 : ℝ) ^ (d * j) * (3 : ℝ) ^ (r * j) ≤ (3 : ℝ) ^ ((d + P) * j) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast
      linarith only [mul_le_mul_of_nonneg_right hrP hj0]
    calc _ = CK * Cg * ((3 : ℝ) ^ (d * j) * (3 : ℝ) ^ (r * j)) := by ring
      _ ≤ _ := mul_le_mul (le_max_right _ _) h3 (by positivity) (by positivity)
  have hmain : ∑ y ∈ S, volume (cube (latticePt (-(m : ℤ)) y) (-(m : ℤ))) * ∫⁻ ω, cellMax y (-(m : ℤ)) (-((m : ℤ) + j))
      (fun c ↦ matVecMul (inviscidCellMatrix 0 c (-((m : ℤ) + j)) ω) ξ) ^ p ∂M.P.toMeasure ≤ ENNReal.ofReal Y * F := by
    refine hsum.trans ((mul_le_mul' le_rfl hle').trans ?_)
    rw [← mul_assoc, ← mul_assoc, mul_assoc (ENNReal.ofReal _), ← ENNReal.ofReal_mul hCK.le,
      ← ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hXY) le_rfl
  refine (ENNReal.rpow_le_rpow hmain hinv).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hinv, ENNReal.ofReal_rpow_of_nonneg (by positivity) hinv]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  exact (Real.rpow_le_rpow_of_exponent_le hY1 hinv1).trans_eq (Real.rpow_one Y)

/-- **The far depths**: `(∑_I w_I 𝔼 L_j(I)^p)^{1/p} ≤ C 3^{(m+j)/2}` for cells `I ⊆ D` of scale `-m` and weights of sum at most
one. -/
theorem exists_far_band (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar) (P : ℝ) (hP : 1 ≤ P) :
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ ξ : Vec d, vecNorm ξ = 1 → ∀ p ∈ Set.Icc 1 P, ∀ (m j : ℕ) (S : Finset (Fin d → ℤ)) (w : (Fin d → ℤ) → ℝ≥0∞),
        ∑ y ∈ S, w y ≤ 1 → (∀ y ∈ S, cube (latticePt (-(m : ℤ)) y) (-(m : ℤ)) ⊆ cube 0 0) →
        (∑ y ∈ S, w y * ∫⁻ ω, cellMax y (-(m : ℤ)) (-((m : ℤ) + j))
            (fun c ↦ matVecMul (inviscidCellMatrix 0 c (-((m : ℤ) + j)) ω) ξ) ^ p ∂M.P.toMeasure) ^ (1 / p) ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ (((m : ℝ) + j) / 2)) := by
  obtain ⟨γ₁, B, hγ₁, hB, H₁⟩ := Growth.Holder.exists_lintegral_eHolderNorm_half_le d hd cstar hc P (by linarith)
  obtain ⟨γ₂, hγ₂, H₂⟩ := ivlim_ae_inviscidSolution d hd cstar hc
  refine ⟨min γ₁ γ₂, √d * (1 + B), lt_min hγ₁ hγ₂, by positivity, fun γ hγ hle M hM hrot ξ hξ p hp m j S w hw hS ↦ ?_⟩
  obtain ⟨α, -, H₂⟩ := H₂ γ hγ (hle.trans (min_le_right _ _))
  have hp0 : 0 < p := zero_lt_one.trans_le hp.1
  have hinv : 0 ≤ 1 / p := by positivity
  let hold (ω : ℤ → ShellField d) : ℝ≥0∞ := eHolderNorm (1 / 2 : NNReal)
    (fun x : {x : EuclideanSpace ℝ (Fin d) | WithLp.ofLp x ∈ cube 0 0} ↦ inviscidSolution 0 ξ ω (WithLp.ofLp x.1))
  have hbd : ∫⁻ ω, hold ω ^ P ∂M.P.toMeasure ≤ ENNReal.ofReal B :=
    (H₁ γ hγ (hle.trans (min_le_left _ _)) M hM hrot ξ hξ).2
  have hmom : (∫⁻ ω, hold ω ^ p ∂M.P.toMeasure) ^ (1 / p) ≤ ENNReal.ofReal (1 + B) := by
    have h1 : ∫⁻ ω, hold ω ^ p ∂M.P.toMeasure ≤ ENNReal.ofReal (1 + B) := by
      calc _ ≤ ∫⁻ ω, (1 + hold ω ^ P) ∂M.P.toMeasure := lintegral_mono fun ω ↦ by
            rcases le_total (hold ω) 1 with h | h
            · exact (ENNReal.rpow_le_one h hp0.le).trans le_self_add
            · exact (ENNReal.rpow_le_rpow_of_exponent_le h hp.2).trans le_add_self
        _ = 1 + ∫⁻ ω, hold ω ^ P ∂M.P.toMeasure := by rw [lintegral_add_left measurable_const]; simp
        _ ≤ _ := by
          rw [ENNReal.ofReal_add zero_le_one hB.le, ENNReal.ofReal_one]
          exact add_le_add le_rfl hbd
    refine (ENNReal.rpow_le_rpow h1 hinv).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hinv]
    exact ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow_of_exponent_le (by linarith) ((div_le_one hp0).2 hp.1)).trans_eq
      (Real.rpow_one _))
  refine (Depth.rpow_sum_lintegral_le_of_le M.P.toMeasure hw hp0 (H := hold)
    (t := ENNReal.ofReal (√d * (3 : ℝ) ^ (((m : ℝ) + j) / 2))) ENNReal.ofReal_ne_top fun y hy ↦ ?_).trans ?_
  · filter_upwards [(H₂ M hM hrot).2] with ω hω
    have h := Depth.iSup_faceGrad_le_eHolderNorm (continuous_inviscidSolution 0 ξ ω) m j (hS y hy)
    simp only [exosc_faceGrad_inviscid ξ (exosc_linear_sum (U := fun e ↦ inviscidSolution 0 e ω) (hω 0) ξ)] at h
    exact h
  · refine (mul_le_mul' le_rfl hmom).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring

end ScalarMultifractal.Oscillation.Recursion
