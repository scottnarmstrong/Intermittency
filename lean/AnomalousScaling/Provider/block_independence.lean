module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.sigmaLE
public import AnomalousScaling.Frozen.Defs.sigmaIoc
public import AnomalousScaling.Frozen.Defs.residueScale
public import AnomalousScaling.Frozen.Defs.laggedDelta
public import AnomalousScaling.Frozen.Defs.grandCell

import AnomalousScaling.Block.Block.Factors
import AnomalousScaling.Block.Block.Matrix
import AnomalousScaling.Block.Block.Resample
import AnomalousScaling.Block.Block.Shells
import AnomalousScaling.Fresh.Fresh.Law
import AnomalousScaling.Fresh.Fresh.Ratio
import AnomalousScaling.Prelim.Pullback.Measurable

/-! Proof of AZ Proposition 3.13 (independence and the lagged factor), proved in
`sections/10-block.tex:6-45`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Provider

open AnomalousScaling.Block AnomalousScaling.Fresh AnomalousScaling.SubGaussian Book.Ch02

noncomputable section

variable {d : ℕ}

private theorem blk_sigmaIoc_mono (M : ABKModel d) {a b a' b' : ℤ} (ha : a' ≤ a) (hb : b ≤ b') :
    sigmaIoc M a b ≤ sigmaIoc M a' b' :=
  blk_shellSigma_mono M (Set.Ioc_subset_Ioc ha hb)

/-- The scales `s` and `b = C₀ √γ` of the sub-Gaussian bounds, with
`s² = K γ (j+1) h`, `K = (48 d⁴ + 1) C₀²`, and the smallness used in (e.blk.psi). -/
private theorem blk_scales {γ C₀ p' N K : ℝ} (hγ : 0 < γ) (hC₀ : 1 ≤ C₀) (hp : 1 ≤ p')
    (hN : 1 ≤ N) (hK : K = (48 * (d : ℝ) ^ 4 + 1) * C₀ ^ 2)
    (hsm : p' ^ 2 * γ * N ≤ (9216 * K)⁻¹) :
    ∃ s : ℝ, 0 < s ∧ s ^ 2 = K * γ * N ∧ C₀ * Real.sqrt γ ≤ s ∧ 96 * p' * s ^ 2 ≤ 1 ∧
      (96 * p' * s) ^ 2 ≤ 1 ∧ ∀ g : ℕ, (g : ℝ) ≤ N →
        γ * g ≤ 1 ∧ (d : ℝ) ^ 2 * (Real.sqrt (48 * g) * (C₀ * Real.sqrt γ)) ≤ s := by
  have hC₀sq : 1 ≤ C₀ ^ 2 := one_le_pow₀ hC₀
  have hK1 : 1 ≤ K := hK ▸ one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_left (by positivity)) hC₀sq
  have hK0 : 0 < K := one_pos.trans_le hK1
  have hγN : 0 < γ * N := mul_pos hγ (one_pos.trans_le hN)
  have hKγN : 0 < K * γ * N := mul_pos (mul_pos hK0 hγ) (one_pos.trans_le hN)
  have h9 : p' ^ 2 * (K * γ * N) * 9216 ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hsm (show 0 ≤ 9216 * K by positivity)
    rw [mul_inv_cancel₀ (by positivity)] at h1
    exact le_of_eq_of_le (by ring) h1
  have hs2 : Real.sqrt (K * γ * N) ^ 2 = K * γ * N := Real.sq_sqrt hKγN.le
  have hsmall₂ : (96 * p' * Real.sqrt (K * γ * N)) ^ 2 ≤ 1 := by
    rw [mul_pow, mul_pow, hs2]
    exact le_of_eq_of_le (by ring) h9
  have hsmall₁ : 96 * p' * Real.sqrt (K * γ * N) ^ 2 ≤ 1 := by
    refine le_trans ?_ hsmall₂
    rw [mul_pow (96 * p')]
    refine mul_le_mul_of_nonneg_right (le_self_pow₀ ?_ two_ne_zero) (sq_nonneg _)
    linarith only [hp]
  have hγN1 : γ * N ≤ 1 := by
    have h1 : γ * N ≤ p' ^ 2 * (K * γ * N) := by
      rw [mul_assoc K]
      exact (le_mul_of_one_le_left hγN.le hK1).trans
        (le_mul_of_one_le_left (mul_pos hK0 hγN).le (one_le_pow₀ hp))
    linarith only [h1, h9, hγN]
  refine ⟨Real.sqrt (K * γ * N), Real.sqrt_pos.2 hKγN, hs2, ?_, hsmall₁, hsmall₂,
    fun g hg ↦ ⟨(mul_le_mul_of_nonneg_left hg hγ.le).trans hγN1, ?_⟩⟩
  · refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt hγ.le, mul_assoc K]
    exact mul_le_mul (hK ▸ le_mul_of_one_le_left (sq_nonneg _)
      (le_add_of_nonneg_left (by positivity))) (le_mul_of_one_le_right hγ.le hN) hγ.le hK0.le
  · refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hγ.le,
      show ((d : ℝ) ^ 2) ^ 2 * (48 * g * (C₀ ^ 2 * γ)) =
        (48 * (d : ℝ) ^ 4) * C₀ ^ 2 * (γ * g) by ring, mul_assoc K]
    exact mul_le_mul (hK ▸ mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (sq_nonneg _)) (mul_le_mul_of_nonneg_left hg hγ.le)
      (mul_nonneg hγ.le (Nat.cast_nonneg g)) hK0.le

/-- AZ Proposition 3.13(b), with the constants explicit in the one-shell constant `C₀`. -/
private theorem blk_estimates [NeZero d] (M : ABKModel d) {γ cstar C₀ p' K : ℝ} (hγ : 0 < γ)
    (hM : IsShellModel M γ cstar) (hC₀ : 1 ≤ C₀) {n L' L m h : ℤ} {j : ℕ}
    (hh : 0 < h) (hmL : m - L = h) (hLL : L - L' = j * h)
    (hshell : ∀ (l : ℤ) (g : ℕ), γ * g ≤ 1 → ∀ k ∈ Finset.Ioc (l - (g : ℤ)) l,
      ∀ (x : Vec d) (D : Set (Vec d)), MeasurableSet D → D ⊆ cube x l → 0 < volume D →
        psi2Norm (fun ω : ℤ → ShellField d ↦ matrixOperatorNorm
          (volumeAverageMat D (oneShellMatrix (cube_isDomain x l) (ω k)))) M.P.toMeasure ≤
        ENNReal.ofReal (sigmaBar M (l - g) * (C₀ * Real.sqrt γ)))
    (hp : 1 ≤ p') (hK : K = (48 * (d : ℝ) ^ 4 + 1) * C₀ ^ 2)
    (hsmall : p' ^ 2 * γ * (j + 1) * h ≤ (9216 * K)⁻¹)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m) (k : ℤ) (hk : L' < k)
    (hkm : k ≤ m) :
    ∫ ω, laggedFactor M hs i ω ∂M.P.toMeasure = 1 ∧
      AEStronglyMeasurable (laggedDelta M hs i k) M.P.toMeasure ∧
      eLpNorm (fun ω ↦ matrixOperatorNorm (laggedFactor M hs i ω - 1)) 4
          M.P.toMeasure ^ 2 ≤ ENNReal.ofReal (25 * K * γ * (j + 1) * h) ∧
      eLpNorm (fun ω ↦ matrixOperatorNorm (laggedDelta M hs i k ω)) 4 M.P.toMeasure ≤
        ENNReal.ofReal (4 * C₀ * Real.sqrt γ) ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp (16 * p' *
          (matrixOperatorNorm (laggedFactor M hs i ω - 1) +
            matrixOperatorNorm (blockFresh M hs i ω) +
            matrixOperatorNorm (laggedDelta M hs i k ω)))) ∂M.P.toMeasure ≤
        ENNReal.ofReal 4 := by
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  obtain ⟨s, hs0, hs2, hbs, hsmall₁, hsmall₂, hg⟩ := blk_scales (d := d) (N := ((j : ℝ) + 1) * h)
    hγ hC₀ hp (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left hj0) hh1) hK
    (le_of_eq_of_le (by ring) hsmall)
  have hb0 : 0 < C₀ * Real.sqrt γ := mul_pos (one_pos.trans_le hC₀) (Real.sqrt_pos.2 hγ)
  set g₁ := (m - L).toNat with hg₁
  set g₂ := (L - L').toNat with hg₂
  have hg₁L : m - (g₁ : ℤ) = L := by omega
  have hg₂L : L - (g₂ : ℤ) = L' := by omega
  have hg₁N : (g₁ : ℝ) ≤ ((j : ℝ) + 1) * h := by
    have h1 : (g₁ : ℤ) = h := by omega
    have h2 : (g₁ : ℝ) = h := by exact_mod_cast h1
    rw [h2]
    exact le_mul_of_one_le_left (zero_le_one.trans hh1) (le_add_of_nonneg_left hj0)
  have hg₂N : (g₂ : ℝ) ≤ ((j : ℝ) + 1) * h := by
    have h1 : (g₂ : ℤ) = j * h := by omega
    have h2 : (g₂ : ℝ) = j * h := by exact_mod_cast h1
    rw [h2]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (zero_le_one.trans hh1)
  have hDz : MeasurableSet (cube (latticePt n i.1.1) (L - 2)) ∧
      cube (latticePt n i.1.1) (L - 2) ⊆ cube (latticePt n 0) m ∧
      0 < volume (cube (latticePt n i.1.1) (L - 2)) :=
    subcube_subset_cube (x := 0) (by omega) hs.2.2 (by simpa using i.2.1)
  have hD' : MeasurableSet (cube (latticePt n i.1.2) (L' - 2)) ∧
      cube (latticePt n i.1.2) (L' - 2) ⊆ cube (latticePt n i.1.1) L ∧
      0 < volume (cube (latticePt n i.1.2) (L' - 2)) :=
    subcube_subset_cube (by omega) hs.2.1 i.2.2
  have hψ (x : Vec d) (l : ℤ) (g : ℕ) (D : Set (Vec d))
      (hD : MeasurableSet D ∧ D ⊆ cube x l ∧ 0 < volume D) (hgN : (g : ℝ) ≤ ((j : ℝ) + 1) * h) :=
    fun k (hk : k ∈ Finset.Ioc (l - (g : ℤ)) l) ↦
      hshell l g (hg g hgN).1 k hk x D hD.1 hD.2.1 hD.2.2
  obtain ⟨hTm, hTae, hTe⟩ := blk_fresh_bounds M hM _ _ _ _ hDz hb0.le hs0
    (hψ _ _ _ _ hDz hg₁N) (hg g₁ hg₁N).2
  obtain ⟨hT'm, hT'ae, hT'e⟩ := blk_fresh_bounds M hM _ _ _ _ hD' hb0.le hs0
    (hψ _ _ _ _ hD' hg₂N) (hg g₂ hg₂N).2
  rw [hg₁L] at hTm
  rw [hg₂L] at hT'm
  have hTT := blk_indepFun M hT'm hTm
  -- `Δ_k P_i` is the one-shell term of one factor times the other factor
  have hupd (ω : ℤ → ShellField d) (hω : Cutoff.LowerTailGood ω) :
      laggedDelta M hs i k ω = laggedFactor M hs i ω -
        (1 + (freshMatrix M (latticePt n i.1.1) L g₂ _ hD' ω -
          if k ∈ Finset.Ioc (L - (g₂ : ℤ)) L then
            blkShellTerm M (latticePt n i.1.1) L g₂ (cube (latticePt n i.1.2) (L' - 2)) k ω
          else 0)) *
        (1 + (freshMatrix M (latticePt n 0) m g₁ _ hDz ω -
          if k ∈ Finset.Ioc (m - (g₁ : ℤ)) m then
            blkShellTerm M (latticePt n 0) m g₁ (cube (latticePt n i.1.1) (L - 2)) k ω
          else 0)) := by
    rw [← blk_freshMatrix_update M hω _ _ _ _ hD', ← blk_freshMatrix_update M hω _ _ _ _ hDz]
    rfl
  have hP (ω : ℤ → ShellField d) : laggedFactor M hs i ω =
      (1 + freshMatrix M (latticePt n i.1.1) L g₂ _ hD' ω) *
        (1 + freshMatrix M (latticePt n 0) m g₁ _ hDz ω) := rfl
  have hΔ : ∃ Γ : (ℤ → ShellField d) → Mat d, AEMeasurable Γ M.P.toMeasure ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp
        (‖matrixOperatorNorm (Γ ω)‖ ^ 2 / (C₀ * Real.sqrt γ) ^ 2)) ∂M.P.toMeasure ≤ 2 ∧
      ((laggedDelta M hs i k =ᵐ[M.P.toMeasure] (fun ω ↦
            (1 + freshMatrix M (latticePt n i.1.1) L g₂ _ hD' ω) * Γ ω) ∧
          IndepFun (freshMatrix M (latticePt n i.1.1) L g₂ _ hD') Γ M.P.toMeasure) ∨
        (laggedDelta M hs i k =ᵐ[M.P.toMeasure] (fun ω ↦
            Γ ω * (1 + freshMatrix M (latticePt n 0) m g₁ _ hDz ω)) ∧
          IndepFun Γ (freshMatrix M (latticePt n 0) m g₁ _ hDz) M.P.toMeasure)) := by
    by_cases hkL : L < k
    · have h1 : k ∈ Finset.Ioc (m - (g₁ : ℤ)) m := Finset.mem_Ioc.2 (by omega)
      have h2 : k ∉ Finset.Ioc (L - (g₂ : ℤ)) L := fun h ↦ by
        have := (Finset.mem_Ioc.1 h).2
        omega
      obtain ⟨hm, hae, he⟩ := blk_shellTerm_bounds M _ _ _ _ hDz (a := L) (c := m)
        ⟨hkL, hkm⟩ hb0 (hψ _ _ _ _ hDz hg₁N k h1)
      refine ⟨_, hae, he, Or.inl ⟨?_, blk_indepFun M hT'm hm⟩⟩
      filter_upwards [Cutoff.ae_lowerTailGood M] with ω hω
      rw [hupd ω hω, hP, ite_eq_left h1, ite_eq_right h2, sub_zero, ← mul_sub,
        add_sub_assoc', sub_sub_cancel]
    · have h1 : k ∉ Finset.Ioc (m - (g₁ : ℤ)) m := fun h ↦ by
        have := (Finset.mem_Ioc.1 h).1
        omega
      have h2 : k ∈ Finset.Ioc (L - (g₂ : ℤ)) L := Finset.mem_Ioc.2 (by omega)
      obtain ⟨hm, hae, he⟩ := blk_shellTerm_bounds M _ _ _ _ hD' (a := L') (c := L)
        ⟨hk, by omega⟩ hb0 (hψ _ _ _ _ hD' hg₂N k h2)
      refine ⟨_, hae, he, Or.inr ⟨?_, blk_indepFun M hm hTm⟩⟩
      filter_upwards [Cutoff.ae_lowerTailGood M] with ω hω
      rw [hupd ω hω, hP, ite_eq_right h1, ite_eq_left h2, sub_zero, ← sub_mul,
        add_sub_assoc', sub_sub_cancel]
  obtain ⟨Γ, hΓm, hΓe, hcase⟩ := hΔ
  obtain ⟨hΔm, hU4, hV4, hexp⟩ := blk_matrix_estimates hb0 hbs hp hsmall₁ hsmall₂
    hT'ae hTae hΓm hT'e hTe hΓe hTT hcase
  refine ⟨?_, hΔm, ?_, ?_, hexp⟩
  · exact blk_integral_product hTT
      (blk_fresh_centred M hM _ _ _ _ hD') (blk_fresh_centred M hM _ _ _ _ hDz)
  · refine (pow_le_pow_left' hU4 2).trans_eq ?_
    rw [← ENNReal.ofReal_pow (by positivity), mul_pow, hs2]
    congr 1
    ring
  · rw [mul_assoc]
    exact hV4

/-- AZ Proposition 3.13 (independence and the lagged factor). -/
theorem block_independence (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    (∀ γ : ℝ, 0 < γ → γ ≤ 1 / 256 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      haveI := neZero_of_model M
      ∀ (n : ℤ) (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
      ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
        L = residueScale n (blockLength κ M.gamma) r (b - 1) →
        L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
      ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m),
        Measurable[sigmaIoc M L m] (blockFresh M hs i) ∧
        Measurable[sigmaIoc M L' m] (laggedFactor M hs i) ∧
        Measurable[sigmaLE M L (cube (latticePt n i.1.1) L)]
          (fun ω (y : {y : Fin d → ℤ // y - i.1.1 ∈ cellIndex d n (L - 2)}) ↦
            cellMatrix M.nu_pos (by omega : n + 2 ≤ L) y.2 ω) ∧
        Measurable[sigmaLE M L' (cube (latticePt n i.1.2) L')]
          (fun ω (y : pairCells d n L' i.1) ↦ grandCell M hs y ω) ∧
        Indep (MeasurableSpace.comap (blockFresh M hs i) inferInstance) (sigmaLE M L Set.univ)
          M.P.toMeasure ∧
        Indep (MeasurableSpace.comap (laggedFactor M hs i) inferInstance) (sigmaLE M L' Set.univ)
          M.P.toMeasure) ∧
    ∃ c₀ γ₀ A₁ C : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < γ₀ ∧ γ₀ ≤ 1 ∧ 1 ≤ A₁ ∧ 1 ≤ C ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → γ ≤ 1 / 256 →
    ∀ p' : ℝ, 1 ≤ p' → p' ^ 2 * γ * (j + 1) * blockLength κ γ ≤ c₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
      L = residueScale n (blockLength κ M.gamma) r (b - 1) →
      L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
    ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m) (k : ℤ), L' < k → k ≤ m →
      ∫ ω, laggedFactor M hs i ω ∂M.P.toMeasure = 1 ∧
      AEStronglyMeasurable (laggedDelta M hs i k) M.P.toMeasure ∧
      eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm (laggedFactor M hs i ω - 1)) 4
          M.P.toMeasure ^ 2 ≤ ENNReal.ofReal (C * γ * (j + 1) * blockLength κ γ) ∧
      eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm (laggedDelta M hs i k ω)) 4 M.P.toMeasure ≤
        ENNReal.ofReal (C * Real.sqrt γ) ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp (16 * p' *
          (Book.Ch02.matrixOperatorNorm (laggedFactor M hs i ω - 1) +
            Book.Ch02.matrixOperatorNorm (blockFresh M hs i ω) +
            Book.Ch02.matrixOperatorNorm (laggedDelta M hs i k ω)))) ∂M.P.toMeasure ≤
        ENNReal.ofReal A₁ := by
  have : NeZero d := ⟨by omega⟩
  have _ := hκ
  refine ⟨0, fun J j J₀ _ _ _ ↦ ⟨?_, ?_⟩⟩
  · intro γ _ _ M _ _ n r b _ m L L' _ _ _ hs i
    have hDz : MeasurableSet (cube (latticePt n i.1.1) (L - 2)) ∧
        cube (latticePt n i.1.1) (L - 2) ⊆ cube (latticePt n 0) m ∧
        0 < volume (cube (latticePt n i.1.1) (L - 2)) :=
      subcube_subset_cube (x := 0) (by omega) hs.2.2 (by simpa using i.2.1)
    have hD' : MeasurableSet (cube (latticePt n i.1.2) (L' - 2)) ∧
        cube (latticePt n i.1.2) (L' - 2) ⊆ cube (latticePt n i.1.1) L ∧
        0 < volume (cube (latticePt n i.1.2) (L' - 2)) :=
      subcube_subset_cube (by omega) hs.2.1 i.2.2
    have hTm : Measurable[sigmaIoc M L m] (blockFresh M hs i) := by
      have h := (freshMatrix_measurable_and_map_neg M (latticePt n 0) m (m - L).toNat _ hDz).1
      rwa [show m - ((m - L).toNat : ℤ) = L by omega] at h
    have hT'm : Measurable[sigmaIoc M L' L]
        (freshMatrix M (latticePt n i.1.1) L (L - L').toNat _ hD') := by
      have h := (freshMatrix_measurable_and_map_neg M (latticePt n i.1.1) L (L - L').toNat _ hD').1
      rwa [show L - ((L - L').toNat : ℤ) = L' by omega] at h
    have hPm : Measurable[sigmaIoc M L' m] (laggedFactor M hs i) := by
      have h1 := hT'm.mono (blk_sigmaIoc_mono M le_rfl hs.2.2) le_rfl
      have h2 := hTm.mono (blk_sigmaIoc_mono M hs.2.1 le_rfl) le_rfl
      let : MeasurableSpace (ℤ → ShellField d) := sigmaIoc M L' m
      have hev (a c : Fin d) : Measurable fun A : Mat d ↦ A a c :=
        (measurable_pi_apply c).comp (measurable_pi_apply a)
      refine Measurable.of_eval fun a ↦ Measurable.of_eval fun c ↦ ?_
      change Measurable fun ω ↦
        ((1 + freshMatrix M (latticePt n i.1.1) L (L - L').toNat _ hD' ω) *
          (1 + blockFresh M hs i ω) : Mat d) a c
      simp only [Matrix.mul_apply, Matrix.add_apply]
      exact Finset.measurable_fun_sum _ fun e _ ↦
        (measurable_const.add ((hev a e).comp h1)).mul
          (measurable_const.add ((hev e c).comp h2))
    have hcell : ∀ (l : ℤ) (hl : n + 2 ≤ l) (z y : Fin d → ℤ)
        (hy : y - z ∈ cellIndex d n (l - 2)),
        Measurable[sigmaLE M l (cube (latticePt n z) l)] (cellMatrix M.nu_pos hl hy) := by
      intro l hl z y hy
      let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M l (cube (latticePt n z) l)
      exact Measurable.of_eval fun a ↦ Measurable.of_eval fun c ↦
        measurable_cellMatrix_of M.nu_pos hl hy
          (fun w hw a c ↦ blk_measurable_coeffField_closure M M.nu l hw a c) a c
    have hind (l l' : ℤ) {f : (ℤ → ShellField d) → Mat d} (hf : Measurable[sigmaIoc M l l'] f) :
        Indep (MeasurableSpace.comap f inferInstance) (sigmaLE M l Set.univ) M.P.toMeasure :=
      indep_of_indep_of_le_left (indep_of_indep_of_le_right
        (blk_indep_shellSigma M (S := Set.Ioc l l') (T := Set.Iic l)
          (Set.Iic_disjoint_Ioc le_rfl).symm)
        (blk_sigmaLE_le_shellSigma M l Set.univ)) hf.comap_le
    refine ⟨hTm, hPm, ?_, ?_, hind L m hTm, hind L' m hPm⟩
    · let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M L (cube (latticePt n i.1.1) L)
      exact Measurable.of_eval fun y ↦ hcell L (by omega) i.1.1 y.1 y.2
    · let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M L' (cube (latticePt n i.1.2) L')
      exact Measurable.of_eval fun y ↦ hcell L' hs.1 i.1.2 y.1 y.2
  · obtain ⟨C₀, γr, hC₀, hγr, hratio⟩ :=
      exists_freshMatrix_shell_ratio d (B := 1) hcstar.1
    set K : ℝ := (48 * (d : ℝ) ^ 4 + 1) * C₀ ^ 2 with hK
    have hK1 : 1 ≤ K := one_le_mul_of_one_le_of_one_le
      (le_add_of_nonneg_left (by positivity)) (one_le_pow₀ hC₀)
    have hC : 1 ≤ max (25 * K) (4 * C₀) := le_max_of_le_right (by linarith only [hC₀])
    refine ⟨(9216 * K)⁻¹, min 1 γr, 4, max (25 * K) (4 * C₀),
      inv_pos.2 (by linarith only [hK1]), inv_le_one_of_one_le₀ (by linarith only [hK1]),
      lt_min one_pos hγr, min_le_left _ _, by norm_num, hC, ?_⟩
    intro γ hγ hγ₀ _ p' hp hsmall M hM _ n r b hb m L L' hm hL hL' hs i k hk hkm
    have hh : 0 < blockLength κ γ := by
      have h := r.pos
      rw [hM.1] at h
      omega
    have hbl : blockLength κ M.gamma = blockLength κ γ := by rw [hM.1]
    have hmL : m - L = blockLength κ γ := by
      rw [← hbl, hm, hL, residueScale, residueScale]
      ring
    have hLL : L - L' = j * blockLength κ γ := by
      rw [← hbl, hL, hL', residueScale, residueScale]
      ring
    obtain ⟨h1, h2, h3, h4, h5⟩ := blk_estimates M hγ hM hC₀ hh hmL hLL
      (fun l g hg k hk x D hD hDV hD0 ↦
        (hratio γ hγ (hγ₀.trans (min_le_right _ _)) M hM l g hg k hk).2 x D hD hDV hD0)
      hp hK hsmall hs i k hk hkm
    have hh0 : (0 : ℝ) ≤ blockLength κ γ := by exact_mod_cast hh.le
    refine ⟨h1, h2, h3.trans (ENNReal.ofReal_le_ofReal ?_),
      h4.trans (ENNReal.ofReal_le_ofReal ?_), h5⟩
    · have hj : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
      gcongr
      exact le_max_left _ _
    · gcongr
      exact le_max_right _ _

end

end AnomalousScaling.Provider
