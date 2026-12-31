module

public import QuenchedIntermittency.Separation.Growth.Errors.Weak
public import QuenchedIntermittency.Separation.Growth.Errors.Affine
public import AnomalousScaling.TwoLevel.ChainC.HarmonicSplit
import QuenchedIntermittency.Separation.Growth.Errors.Forcing
import QuenchedIntermittency.Separation.Growth.Errors.SecondForcing
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Exports.ABKInputsP3
import IntermittentField.Exponents.Projections.Coefficients

/-! # The Poisson comparison error on the active shell -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open AnomalousScaling AnomalousScaling.TwoLevel DivergenceFormProcess.Decay
open scoped ENNReal

namespace QuenchedIntermittency.Separation

/-- Step 2's bound on the remainder after subtracting the affine fit, the
active-shell Poisson response and a harmonic function. Here `A` is the
normalized drift budget and `B` is the smaller outer-shell drift budget. -/
theorem qigrowA_active_comparison (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℤ) (a : CoeffField d) (F Fout : Vec d → Mat d),
      let W := cube (0 : Vec d) l
      let U := cube (0 : Vec d) (l + 2)
      let aFull := fun x ↦ a x + (F x + Fout x)
      IsUniformlyElliptic W a → IsUniformlyElliptic U aFull →
      (∀ i j, ContDiff ℝ 2 (fun x ↦ F x i j)) →
      (∀ i j, ContDiff ℝ 2 (fun x ↦ Fout x i j)) →
      (∀ x, matTranspose (F x) = -F x) → (∀ x, matTranspose (Fout x) = -Fout x) →
      ∀ (ν : ℝ), 0 < ν → (∀ᵐ x ∂volume.restrict U, symmPart (aFull x) = ν • (1 : Mat d)) →
      ∀ σ > 0, ∀ σp > 0, σp ≤ 2 * σ →
      ∀ H Hp : Mat d, matTranspose H = -H → matTranspose Hp = -Hp →
      homogErrorS (1 / 64) 1 0 l (fun x ↦ aFull x - H) σ ≤ 1 →
      homogErrorS (1 / 64) 1 0 (l + 2) (fun x ↦ aFull x - Hp) σp ≤ 1 →
      let E := homogErrorS (1 / 64) 1 0 l a σ
      E ≤ 1 →
      ∀ u : H1Function U, IsDivFormWeakSolutionOn aFull U u 0 →
      ∀ e : Vec d, vecNorm e = 1 →
      let v := u.restrict (cube_isDomain 0 l).1 (compare_cube_mono 0 (show l ≤ l + 2 by omega))
      let ξ := affineSlope W (cube_isDomain 0 l) (v.memL2.toLp v.toFun)
      let α := vecDot e ξ
      let excess := affineExcessScaled (l + 2) U u.toFun
      0 < α → vecNorm (ξ - α • e) ≤ α / 4 → excess ≤ α →
      ∀ (c : ℝ) (ell : H1Function W),
      ell.toFun = affineEval c ξ → ell.grad = (fun _ ↦ ξ) → IsAffineMinimizer W v.toFun c ξ →
      ∀ A B : ℝ, 0 ≤ A → A ≤ 1 → 0 ≤ B →
      let b := skewFieldDiv (fun x ↦ F x + Fout x)
      let b₀ := skewFieldDiv F
      let bout := skewFieldDiv Fout
      (∀ y ∈ W, vecNorm (b y) ≤ (A * σ) * (3 : ℝ) ^ (-l)) →
      (∀ y ∈ W, ∀ z ∈ W, vecNorm (b y - b z) ≤ (A * σ) * (3 : ℝ) ^ (-(2 * l)) * vecNorm (y - z)) →
      (∀ y ∈ W, vecNorm (b₀ y) ≤ (A * σ) * (3 : ℝ) ^ (-l)) →
      (∀ y ∈ W, vecNorm (bout y) ≤ (B * σ) * (3 : ℝ) ^ (-l)) →
      ∀ ψ : H1Function W, IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) W ψ
        (fun x ↦ matVecMul (F x) ξ) →
      ∃ h : H1Function W, IsWeaklyHarmonicOn W h ∧
        (3 : ℝ) ^ (-l) * normalizedL2On W
          (fun x ↦ v.toFun x - ell.toFun x - ψ.toFun x - h.toFun x) ≤
          C * (E + A * (excess / α) + B) * α := by
  obtain ⟨Cg, hCg, hg⟩ := qigrowA_drift_forcing d
  obtain ⟨C₂, hC₂, h₂⟩ := qigrowA_second_forcing d
  obtain ⟨Co, hCo, ho⟩ := qigrowA_parent_oscillation d
  obtain ⟨Ce, hCe, he⟩ := IntermittentField.exproj_cacc (d := d)
  obtain ⟨Ch, hCh, hh⟩ := exists_chain_harmonic_split d hd (s := 1 / 8) (by norm_num) le_rfl
  let C₀ := Real.sqrt (32 * Ce) * Co + 2 * Cg * Co + C₂
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity
  refine ⟨Ch * C₀, mul_pos hCh hC₀, ?_⟩
  intro l a F Fout W U aFull ha haFull hF hFout hsk hskout ν hν hsym σ hσ σp hσp hratio H Hp hH hHp
    herr herrp E hE u hu e he₁ v ξ α excess hα hcone hex c ell hell hellg hmin A B hA hA₁ hB b b₀ bout
    hb hLip hb₀ hbout ψ hψ
  have huW : IsDivFormWeakSolutionOn aFull W v 0 := by
    exact isDivFormWeakSolutionOn_restrict (cube_isDomain 0 l).1 (compare_cube_mono 0 (by omega)) hu
  have hsub : W ⊆ U := compare_cube_mono 0 (by omega)
  have hfullW := compare_isUniformlyElliptic_mono haFull hsub
  have hs : ∀ᵐ x ∂volume.restrict W, symmPart (a x) = ν • (1 : Mat d) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hsym] with x hx
    change symmPart (a x + (F x + Fout x)) = _ at hx
    have hz : (F x + Fout x).transpose = -(F x + Fout x) := by
      rw [Matrix.transpose_add, show (F x).transpose = -F x from hsk x,
        show (Fout x).transpose = -Fout x from hskout x, neg_add]
    rw [symmPart_eq_smul_add_transpose, matTranspose, Matrix.transpose_add, hz,
      show a x + (F x + Fout x) + ((a x).transpose + -(F x + Fout x)) =
        a x + (a x).transpose by abel] at hx
    rw [symmPart_eq_smul_add_transpose]
    exact hx
  have hcont {G : Vec d → Mat d} (hG : ∀ i j, ContDiff ℝ 2 (fun x ↦ G x i j)) :
      Continuous (skewFieldDiv G) := continuous_pi fun j ↦
    continuous_skewFieldDiv_apply (fun i j ↦ (hG i j).of_le (by norm_num)) j
  let G₁ := fun x ↦ (v.toFun x - volumeAverage W v.toFun) • b x
  let G₂ := fun x ↦ (v.toFun x - ell.toFun x) • b₀ x + (v.toFun x - volumeAverage W v.toFun) • bout x
  obtain ⟨hu₁, hforcing⟩ := qigrowA_active_equations (compare_cube_domain 0 l).1
    a F Fout hF hFout hsk hskout ha hfullW v ell ξ hellg huW
  have hψ₁ : IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) W ψ (G₁ - G₂) := by
    intro φ
    have h := hψ φ
    rw [hforcing φ] at h
    exact h
  have hosc : cubeOscillation U (l + 2) u.toFun ≤ Co * α := ho 0 l u e he₁ hα hcone hex
  have hfrac : MemVectorL2 W G₁ ∧
      ENNReal.ofReal ((3 : ℝ) ^ ((1 / 8 : ℝ) * (l : ℝ))) * fracSeminorm (1 / 8) W G₁ ≤
        ENNReal.ofReal (Cg * (A * σ) * cubeOscillation U (l + 2) u.toFun) := by
    have h := hg (0 : Vec d) l aFull
    dsimp only at h
    rw [compare_rotCube_one] at h
    exact h haFull ν hν hsym H Hp hH hHp σ σp hσ hσp hratio herr herrp u hu (A * σ)
      (mul_nonneg hA hσ.le) b (hcont fun i j ↦ (hF i j).add (hFout i j)) hb hLip
  have hfin : fracSeminorm (1 / 8) W G₁ ≠ ∞ := by
    intro htop
    have h := hfrac.2
    rw [htop, ENNReal.mul_top ((ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos three_pos _)).ne')] at h
    exact ENNReal.ofReal_ne_top (top_le_iff.mp h)
  have hQ : σ⁻¹ * ((3 : ℝ) ^ ((1 / 8 : ℝ) * (l : ℝ)) * (fracSeminorm (1 / 8) W G₁).toReal) ≤
      Cg * Co * A * α := by
    have h := (ENNReal.toReal_le_of_le_ofReal (by
      exact mul_nonneg (by positivity) (mul_nonneg (zpow_nonneg three_pos.le _) (normalizedL2On_nonneg _ _)))
      hfrac.2)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg three_pos.le _)] at h
    apply (inv_mul_le_iff₀ hσ).mpr
    exact h.trans ((mul_le_mul_of_nonneg_left hosc (by positivity : 0 ≤ Cg * (A * σ))).trans_eq (by ring))
  obtain ⟨hm₂, hB₂⟩ := h₂ 0 l u e he₁ hα hcone hex c hmin (A * σ) (B * σ)
    (mul_nonneg hA hσ.le) (mul_nonneg hB hσ.le) b₀ bout (hcont hF) (hcont hFout) hb₀ hbout
  rw [← hell] at hB₂
  have hm₂' : MemVectorL2 W G₂ := by simpa only [G₂, hell] using hm₂
  have hR : σ⁻¹ * normalizedL2On W (fun x ↦ vecNorm (G₂ x)) ≤ C₂ * (A * excess + B * α) := by
    apply (inv_mul_le_iff₀ hσ).mpr
    exact hB₂.trans_eq (by ring)
  have hep := (homogErrorS_antitone (t := 1 / 64) (s := 1 / 32) (by norm_num) (by norm_num)
    1 0 (l + 2) (fun x ↦ aFull x - Hp) σp).trans herrp
  have henergy := he (0 : Vec d) (l + 2) aFull
  rw [compare_rotCube_one] at henergy
  have hb₁ := henergy haFull ν hν hsym Hp hHp σp 2 hσp (by linarith only [hep]) u hu 0
    (by rw [sub_self, norm_zero]; positivity)
  rw [show l + 2 - 2 = l by omega, compare_rotCube_one] at hb₁
  let M := cubeOscillation U (l + 2) u.toFun
  have hM : 0 ≤ M := mul_nonneg (zpow_nonneg three_pos.le _) (normalizedL2On_nonneg _ _)
  have hBσ : Ce * 2 ^ 4 * σp * M ^ 2 ≤ σ * (32 * Ce) * M ^ 2 := by
    calc
      _ ≤ Ce * 2 ^ 4 * (2 * σ) * M ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (by positivity)) (sq_nonneg _)
      _ = _ := by ring
  have hroot := Real.sqrt_le_sqrt (hb₁.trans hBσ)
  rw [Real.sqrt_mul hν.le, Real.sqrt_mul (mul_nonneg hσ.le (by positivity)),
    Real.sqrt_mul hσ.le, Real.sqrt_sq hM] at hroot
  have hP : (Real.sqrt σ)⁻¹ * (Real.sqrt ν * Real.sqrt (volumeAverage W fun x ↦ vecNormSq (v.grad x))) ≤
      Real.sqrt (32 * Ce) * Co * α := by
    apply (inv_mul_le_iff₀ (Real.sqrt_pos.2 hσ)).mpr
    exact hroot.trans ((mul_le_mul_of_nonneg_left hosc (by positivity : 0 ≤ Real.sqrt σ * Real.sqrt (32 * Ce))).trans_eq (by ring))
  obtain ⟨h, harm, _, hres⟩ := hh 0 l a ha ν hν hs σ hσ ell ⟨ξ, .of_forall (congrFun hellg)⟩
    G₁ G₂ hfrac.1 hfin hm₂' v ψ hu₁ hψ₁
  refine ⟨h, harm, hres.trans ?_⟩
  rw [mul_assoc Ch C₀, mul_assoc Ch]
  apply mul_le_mul_of_nonneg_left _ hCh.le
  have hEn : 0 ≤ E := homogErrorS_nonneg (by norm_num) ..
  have h16 := homogErrorS_antitone (t := 1 / 64) (s := 1 / 16) (by norm_num) (by norm_num) 1 0 l a σ
  have h1 := mul_le_mul h16 hP (by positivity) hEn
  have h2 : E * (1 + E) * (σ⁻¹ * ((3 : ℝ) ^ ((1 / 8 : ℝ) * (l : ℝ)) *
      (fracSeminorm (1 / 8) W G₁).toReal)) ≤ E * (2 * Cg * Co * α) := by
    calc
      _ ≤ E * (1 + E) * (Cg * Co * A * α) := mul_le_mul_of_nonneg_left hQ (by positivity)
      _ ≤ E * 2 * (Cg * Co * 1 * α) := by gcongr; linarith only [hE]
      _ = _ := by ring
  rw [show (1 / 8 : ℝ) / 8 = 1 / 64 by norm_num, mul_assoc (homogErrorS (1 / 16) 1 0 l a σ),
    mul_assoc (E * (1 + E))]
  have hZ : 0 ≤ A * (excess / α) + B := by
    have hε : 0 ≤ excess := mul_nonneg (zpow_nonneg three_pos.le _) (affineExcessRaw_nonneg _ _)
    positivity
  have hEx : (excess / α) * α = excess := div_mul_cancel₀ _ hα.ne'
  calc
    _ ≤ E * (Real.sqrt (32 * Ce) * Co * α) + E * (2 * Cg * Co * α) + C₂ * (A * excess + B * α) :=
      add_le_add (add_le_add h1 h2) hR
    _ = ((Real.sqrt (32 * Ce) * Co + 2 * Cg * Co) * E + C₂ * (A * (excess / α) + B)) * α := by
      have hR' : A * excess + B * α = (A * (excess / α) + B) * α := by
        rw [add_mul, mul_assoc A, hEx]
      rw [hR']
      ring
    _ ≤ C₀ * (E + A * (excess / α) + B) * α := by
      apply mul_le_mul_of_nonneg_right _ hα.le
      dsimp only [C₀]
      nlinarith only [mul_nonneg (show 0 ≤ Real.sqrt (32 * Ce) * Co + 2 * Cg * Co by positivity) hZ,
        mul_nonneg hC₂.le hEn]

end QuenchedIntermittency.Separation
