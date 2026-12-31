module

public import AnomalousScaling.TwoLevel.A1.BandReadout
public import AnomalousScaling.TwoLevel.Defs.Error
public import AnomalousScaling.FirstOrder.Defs.Quantities
import AnomalousScaling.TwoLevel.B3.Equations
import AnomalousScaling.TwoLevel.ChainA.Cubes

/-!
# The parent-to-child slope of the nonlinear difference

AZ 09:414–430. The top harmonic comparison vanishes by the zero trace
of the difference. The remaining comparisons are along concentric cubes,
with the two forcing terms bounded by the window readouts.
-/

public section

open MeasureTheory Homogenization Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support
open AnomalousScaling.FirstOrder AnomalousScaling.Block
open scoped ENNReal Pointwise

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} [NeZero d]

/-- The deterministic inequality for the fit of (u-\ell_\xi-\psi), with the
window readouts on the parent and the concentric chain. The upper-band
normalization is bounded by (b), and the scale amplification by (B). -/
theorem exists_parentChain_fit_bound (d : ℕ) [NeZero d] (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s)
    (hs8 : s ≤ 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (x y : Vec d) (L m : ℤ),
      L < m - 1 → cube y (m - 1) ⊆ cube x m →
      ∀ ω : ℤ → ShellField d, Cutoff.LowerTailGood ω → ∀ ξ : Vec d,
      ∀ u ψ : H1Function (cube x m),
      IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube x m) u 0 →
      IsDivFormWeakSolutionOn (fun _ ↦ sigmaBar M L • (1 : Mat d)) (cube x m) ψ
        (fun p ↦ matVecMul (shellBand ω L m p) ξ) →
      let f := fun p ↦ u.toFun p - vecDot ξ p
      let F := fun p ↦ f p - ψ.toFun p
      (∃ w : H10Function (cube x m), w.toH1Function.toFun =ᵐ[volume.restrict (cube x m)] F) →
      ∀ b B : ℝ, 0 ≤ b → 0 ≤ B →
      (∀ k ∈ Finset.Ioc L m, (sigmaBar M L)⁻¹ * (3 : ℝ) ^ (M.gamma * (k : ℝ)) ≤ b) →
      (∀ j ∈ Finset.Ioc L m, ∀ k ∈ Finset.Ioc L m, (3 : ℝ) ^ (s * max ((j : ℝ) - k) 0) ≤ B) →
      ∀ Y0 Ynat : ℝ≥0∞,
      let centre (j : ℤ) := if j = m then x else y
      let Q (j : ℤ) := cube (centre j) j
      (∀ j ∈ Finset.Ioc L m,
        ENNReal.ofReal (foEnergy (sigmaBar M L) M.nu (Q j) u.grad) ≤ Y0) →
      (∀ j ∈ Finset.Ioc L m, ∀ k ∈ Finset.Ioc L m,
        (∑' l : {l : ℤ // l ≤ min k j}, ENNReal.ofReal
          ((3 : ℝ) ^ (-(3 / 2 : ℝ) * ((min k j - l : ℤ) : ℝ)) *
            averagedOscillation x m l u.toFun (Q j) ^ 2)) ≤ Y0 ^ 2) →
      (∀ j ∈ Finset.Ioc L m, ∀ k ∈ Finset.Ioc L m, ∀ l, min k j < l → l ≤ k + 2 →
        ENNReal.ofReal (averagedOscillation x m l u.toFun (Q j)) ≤ Y0 ∧
        ENNReal.ofReal (averagedOscillation x m l f (Q j)) ≤ Ynat) →
      let E (s' : ℝ) (j : ℤ) := ENNReal.ofReal (cubeError M s' (centre j) j L ω)
      let X (j : ℤ) := ∑ k ∈ Finset.Ioc L m, Root.shellSize M.gamma k
        (Q j + Set.univ.pi fun _ : Fin d ↦ Set.Ioo (-(3 : ℝ) ^ (k + 1)) ((3 : ℝ) ^ (k + 1))) (ω k)
      ∀ hF : MemLp F 2 (volume.restrict (cube y L)),
      ENNReal.ofReal (vecNorm (affineSlope (cube y L) (cube_isDomain y L) (hF.toLp F))) ≤
        ENNReal.ofReal C * ∑ j ∈ Finset.Ioc L m, (E (1 / 16) j * Y0 +
          (ENNReal.ofReal (b * B) * E (s / 8) j * (1 + E (s / 8) j) * Y0 +
            ENNReal.ofReal b * Ynat) * X j) := by
  obtain ⟨Cs, hCs, hChain⟩ := exists_zeroTrace_chain_bound d hd hs hs8
  obtain ⟨Cf, hCf, hFrac⟩ := exists_freshBand_window_frac d ⟨hs, hs8.trans (by norm_num)⟩
  obtain ⟨C₂, hC₂, hL2⟩ := exists_freshBand_window_L2 d
  let K := max 1 (max Cf C₂)
  have hK : 1 ≤ K := le_max_left _ _
  refine ⟨Cs * K, by positivity, ?_⟩
  intro M x y L m hLm hy ω hω ξ u ψ hu hψ f F hTr b B hb hB hRatio hAmp Y0 Ynat centre Q he hlo hhi E X hF
  let J := Finset.Ioc L m
  let σ := sigmaBar M L
  let G₁ := partitionForcingBand ω L m x m u.toFun
  let G₂ := partitionForcingBand ω L m x m f
  let a := coeffField M.nu L ω
  let D (z : Vec d) (j : ℤ) := blkDefectR s σ M.nu z j a u.grad G₁ G₂
  have hσ : 0 < σ := (Annealed.sigmaBar M L).2
  have hdata := twoRem_isChainData_two hs hs8 M.nu_pos ω hω (by omega : L ≤ m) x ξ u hu ψ hψ
  have hchain := hChain M.nu σ M.nu_pos hσ x m a (twoRemAffine x m ξ) u ψ G₁ G₂ y L hLm hy hdata
  have hff : (fun p ↦ u.toFun p - (twoRemAffine x m ξ).toFun p - ψ.toFun p) = F := by
    rw [twoRemAffine_toFun]
  simp only [hff] at hchain
  have hchain' := (le_add_of_nonneg_left (show 0 ≤ affineExcessScaled L (cube y L) F from
    mul_nonneg (zpow_nonneg zero_le_three _) (affineExcessRaw_nonneg _ _))).trans (hchain hTr hF)
  have hD (z : Vec d) (j : ℤ) : 0 ≤ D z j := blkDefectR_nonneg hs hσ.le _ _ _ _ _ _ _
  have hSum : D x m + ∑ j ∈ Finset.Ioc L (m - 1), D y j = ∑ j ∈ J, D (centre j) j := by
    have hJ : J = insert m (Finset.Ioc L (m - 1)) := by
      ext j
      simp only [J, Finset.mem_Ioc, Finset.mem_insert]
      omega
    rw [hJ, Finset.sum_insert (by simp)]
    have hhead : centre m = x := ite_eq_left rfl
    rw [hhead]
    apply congrArg (D x m + ·)
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≠ m := by have := (Finset.mem_Ioc.1 hj).2; omega
    exact congrArg (D · j) (ite_eq_right hjm).symm
  rw [hSum] at hchain'
  refine (ENNReal.ofReal_le_ofReal hchain').trans ?_
  rw [ENNReal.ofReal_mul hCs.le, ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hD _ _)]
  rw [ENNReal.ofReal_mul hCs.le, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hLj := (Finset.mem_Ioc.1 hj).1
  have hjm := (Finset.mem_Ioc.1 hj).2
  have hQ : Q j ⊆ cube x m := by
    by_cases h : j = m
    · subst j
      exact show cube (if m = m then x else y) m ⊆ cube x m from by simp
    · change cube (if j = m then x else y) j ⊆ _
      rw [ite_eq_right h]
      exact (chainA_cube_subset y (by omega)).trans hy
  have hfLp : MemLp f 2 (volume.restrict (cube x m)) := by
    have hh := u.memL2.sub (twoRemAffine x m ξ).memL2
    simpa only [twoRemAffine_toFun, f, Pi.sub_def] using hh
  have hBox := isBox_cube (centre j) j
  have hL2j := (hL2 ω L m x (Q j) j hBox hQ f hfLp M.gamma σ b hσ hb hRatio Ynat
    (fun k hk l hl h₂ ↦ (hhi j hj k hk l hl h₂).2)).2
  have hFracj := hFrac ω L m x (Q j) j hBox hQ u.toFun u.memL2 M.gamma σ b B hσ hb hB
    hRatio (hAmp j hj) Y0 (hlo j hj) (fun k hk l hl h₂ ↦ (hhi j hj k hk l hl h₂).1)
  have hCe (r : ℝ) : cubeError M r (centre j) j L ω =
      homogErrorS r 1 (centre j) j a σ := by
    simp only [cubeError, ite_eq_right (not_le_of_gt hLj), sub_zero, min_eq_right hLj.le, a, σ]
  have hEe (r : ℝ) (hr : 0 < r) : 0 ≤ cubeError M r (centre j) j L ω :=
    (hCe r).symm ▸ homogErrorS_nonneg hr _ _ _ _ _
  have hd16 := hEe (1 / 16) (by norm_num)
  have hds := hEe (s / 8) (by positivity)
  have hen : 0 ≤ foEnergy σ M.nu (Q j) u.grad := foEnergy_nonneg _ _ _ _
  have hfo : 0 ≤ foForcing σ s (centre j) j G₁ := foForcing_nonneg hσ.le _ _ _ _
  have hn : 0 ≤ normalizedL2On (Q j) (fun p ↦ vecNorm (G₂ p)) := normalizedL2On_nonneg ..
  have hFn : ENNReal.ofReal (foForcing σ s (centre j) j G₁) ≤
      ENNReal.ofReal (Cf * b * B) * X j * Y0 := by
    unfold foForcing
    rw [ENNReal.ofReal_mul (inv_nonneg.2 hσ.le), ENNReal.ofReal_mul (by positivity), ← mul_assoc]
    exact (mul_le_mul' le_rfl ENNReal.ofReal_toReal_le).trans hFracj
  have hNn : ENNReal.ofReal (σ⁻¹ * normalizedL2On (Q j) (fun p ↦ vecNorm (G₂ p))) ≤
      ENNReal.ofReal (C₂ * b) * X j * Ynat := by
    rw [ENNReal.ofReal_mul (inv_nonneg.2 hσ.le)]
    exact hL2j
  dsimp only [D, blkDefectR]
  rw [← hCe, ← hCe, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hd16,
    ENNReal.ofReal_mul (by positivity : 0 ≤ cubeError M (s / 8) (centre j) j L ω * _),
    ENNReal.ofReal_mul hds, ENNReal.ofReal_add zero_le_one hds, ENNReal.ofReal_one]
  have hc : ENNReal.ofReal (Cf * b * B) ≤ ENNReal.ofReal K * ENNReal.ofReal (b * B) := by
    rw [← ENNReal.ofReal_mul (zero_le_one.trans hK)]
    exact ENNReal.ofReal_le_ofReal (by rw [mul_assoc]; gcongr; exact (le_max_left _ _).trans (le_max_right _ _))
  have hc₂ : ENNReal.ofReal (C₂ * b) ≤ ENNReal.ofReal K * ENNReal.ofReal b := by
    rw [← ENNReal.ofReal_mul (zero_le_one.trans hK)]
    exact ENNReal.ofReal_le_ofReal (by gcongr; exact (le_max_right _ _).trans (le_max_right _ _))
  refine (add_le_add (add_le_add (mul_le_mul' le_rfl (he j hj))
      (mul_le_mul' le_rfl (hFn.trans (mul_le_mul' (mul_le_mul' hc le_rfl) le_rfl))))
      (hNn.trans (mul_le_mul' (mul_le_mul' hc₂ le_rfl) le_rfl))).trans ?_
  have hk : (1 : ℝ≥0∞) ≤ ENNReal.ofReal K := by
    simpa using ENNReal.ofReal_le_ofReal hK
  calc
    _ ≤ ENNReal.ofReal K * (E (1 / 16) j * Y0) +
        E (s / 8) j * (1 + E (s / 8) j) *
          (ENNReal.ofReal K * ENNReal.ofReal (b * B) * X j * Y0) +
        ENNReal.ofReal K * ENNReal.ofReal b * X j * Ynat := by
      exact add_le_add_left (add_le_add_left (le_mul_of_one_le_left' hk) _) _
    _ = _ := by ring

end AnomalousScaling.TwoLevel
