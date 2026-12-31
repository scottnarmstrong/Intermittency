module

public import ScalarMultifractal.Frozen.Defs.cubeCells
public import ScalarMultifractal.One.Diff.Moments.Annulus
public import ScalarMultifractal.One.Diff.Moments.Flat
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.Weighted.Sigma.Independence
import IntermittentField.Exponents.Projections.Tail
import QuenchedIntermittency.Moments.Window.Spatial.Det
import ScalarMultifractal.Cells.Family
import ScalarMultifractal.One.Diff.Moments.Direction
import ScalarMultifractal.One.Diff.Moments.Factor

/-! # Claim A: the conditional moment of order `5/4` (Section 14.2, Step 2)

Source: `sections/14b-one.tex:266-284, 304-330`, (e.dif0.A). For `U = 3^L z + □_L`, `l = L + 2`,
`i_0 = l + d₁`, `Q_0 = 3^L z + □_{i_0}`, `𝒢_0 = 𝓕_{>l} ∨ 𝓕_{≤l}(ℝ^d ∖ Q_0)` and
`Θ_U = E[τ_ν(𝒜_0) | 𝒢_0]`, almost surely
`E[∑_I τ_ν(I)^{5/4} | 𝒢_0]^{4/5} ≤ C₁ 3^{-dN/5} 3^{γN} Z_0⁴ (1 + √γ H̃_0)^{18} e^{c₂ H̃_0²} Θ_U`,
the sum over the cells `I` of `U` of scale `L - N`. The source has `N = M H`; here `N` is any number of
scales, `c₂ > 0` is arbitrary, and `C₁` depends on the data, `γ` and `c₂`, not on `d₁`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted IntermittentField
open QuenchedIntermittency.Moments ScalarMultifractal.Levels.Parent
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Moments

/-- A sum of powers of order `p ≥ 1` is at most the power of the sum. -/
private theorem sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    ∑ i ∈ s, f i ^ (5 / 4 : ℝ) ≤ (∑ i ∈ s, f i) ^ (5 / 4 : ℝ) := by
  have e (x : ℝ≥0∞) : x ^ (5 / 4 : ℝ) = x * x ^ (1 / 4 : ℝ) := by
    rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num,
      ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by norm_num), ENNReal.rpow_one]
  simp only [e, Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi ↦ mul_le_mul' le_rfl
    (ENNReal.rpow_le_rpow (Finset.single_le_sum (fun _ _ ↦ zero_le) hi) (by norm_num))

/-- The power `5/4` of the trace by the powers of the coordinate directions. -/
private theorem viscousMeasure_rpow_le {d : ℕ} [NeZero d] (M : ABKModel d) (ω : ℤ → ShellField d)
    (E : Set (Vec d)) : viscousMeasure M ω none E ^ (5 / 4 : ℝ) ≤
      ∑ a : Fin d, d * slopeViscousMeasure M ω (Pi.single a 1) E ^ (5 / 4 : ℝ) := by
  have hd0 : (d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have hdt : (d : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top d
  have h := ENNReal.rpow_arith_mean_le_arith_mean_rpow Finset.univ (fun _ : Fin d ↦ (d : ℝ≥0∞)⁻¹)
    (fun a ↦ d * slopeViscousMeasure M ω (Pi.single a 1) E)
    (by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
      ENNReal.mul_inv_cancel hd0 hdt]) (p := 5 / 4) (by norm_num)
  simp only [ENNReal.inv_mul_cancel_left hd0 hdt] at h
  have e : viscousMeasure M ω none E = ∑ a : Fin d, slopeViscousMeasure M ω (Pi.single a 1) E := by
    rw [viscousMeasure, Measure.finsetSum_apply]
  rw [e]
  refine h.trans (Finset.sum_le_sum fun a _ ↦ ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_assoc]
  refine mul_le_mul' ?_ le_rfl
  have hd1 : (1 : ℝ≥0∞) ≤ d := Nat.one_le_cast.2 (NeZero.pos d)
  calc (d : ℝ≥0∞)⁻¹ * (d : ℝ≥0∞) ^ (5 / 4 : ℝ) ≤ (d : ℝ≥0∞)⁻¹ * (d : ℝ≥0∞) ^ (2 : ℝ) :=
        mul_le_mul' le_rfl (ENNReal.rpow_le_rpow_of_exponent_le hd1 (by norm_num))
    _ = d := by rw [ENNReal.rpow_two, sq, ENNReal.inv_mul_cancel_left hd0 hdt]

/-- **Claim A** (e.dif0.A). -/
theorem exists_condLExp_sum_viscousMeasure_rpow_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ c₂ : ℝ, 0 < c₂ → ∃ C₁ : ℝ, 0 < C₁ ∧
    ∀ d₁ : ℕ, 8 * (rhoC d + 3) * (Real.sqrt d + 1) ≤ (3 : ℝ) ^ d₁ → ∀ M : ABKModel d,
    IsShellModel M γ cstar → IsRotationInvariant M → ∀ (z : Fin d → ℤ) (L : ℤ) (N : ℕ), L + 2 ≤ 0 →
    cube (latticePt L z) (L + 2 + d₁ + 2) ⊆ cube 0 0 →
    molecularRatio M.nu γ cstar (L - N - (2 * d * N : ℕ) + 2) ≤ (blockLength κ γ : ℝ)⁻¹ →
    sigmaBar M (L - N + 2) ≤ 4 * (3 : ℝ) ^ (-(γ * N)) * sigmaBar M (L + 2) →
    ∀ᵐ ω ∂completedLaw M,
      condLExp (sigmaGT M (L + 2) ⊔ sigmaLE M (L + 2) (cube (latticePt L z) (L + 2 + d₁))ᶜ)
          (completedLaw M) (fun η ↦ ∑ I ∈ cubeCells z L (L - N) (by omega),
            viscousMeasure M η none I ^ (5 / 4 : ℝ)) ω ^ (4 / 5 : ℝ) ≤
        ENNReal.ofReal (C₁ * (3 : ℝ) ^ (-(d * N / 5 : ℝ)) * (3 : ℝ) ^ (γ * N) *
          qiresampleZ M (L + 2 + d₁ - 2) 0
            (fun k : Fin (exjN d + 1) ↦ exreplCentre (latticePt L z) (L + 2 + d₁) (exjIdx k)) ω ^ 4 *
          (1 + Real.sqrt γ *
            exprojShellPsi γ (cube (latticePt L z) (L + 2 + d₁ + 2)) (L + 2) 0 ω) ^ 18 *
          Real.exp (c₂ *
            exprojShellPsi γ (cube (latticePt L z) (L + 2 + d₁ + 2)) (L + 2) 0 ω ^ 2)) *
        condLExp (sigmaGT M (L + 2) ⊔ sigmaLE M (L + 2) (cube (latticePt L z) (L + 2 + d₁))ᶜ)
          (completedLaw M) (fun η ↦ viscousMeasure M η none
            (exreplAnnulus (latticePt L z) (L + 2 + d₁))) ω := by
  obtain ⟨γ₀, hγ₀, HD⟩ := exists_condLExp_slope_sum_le d hd hcstar hκ
  obtain ⟨D, hD, HA⟩ := exists_ae_viscousMeasure_le d hd
  refine ⟨γ₀, hγ₀, fun γ hγ hle c₂ hc₂ ↦ ?_⟩
  obtain ⟨N₀, K, hK, HD⟩ := HD γ hγ hle c₂ hc₂
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  set Kd : ℝ := (d * d) ^ (4 / 5 : ℝ) * K with hKd
  have hKd0 : 0 < Kd := by positivity
  refine ⟨D * (Kd + (3 : ℝ) ^ (d * N₀ / 5 : ℝ)), by positivity, ?_⟩
  intro d₁ hd₁ M hM hrot z L N hL hsub hmol hσ
  set c := latticePt L z
  set i := L + 2 + (d₁ : ℤ)
  set 𝒢 := sigmaGT M (L + 2) ⊔ sigmaLE M (L + 2) (cube c i)ᶜ
  have h𝒢 : 𝒢 ≤ completedSigma M := exterior_le_completedSigma M _ _
  set U := cube c (i + 2)
  have hiU : cube c i ⊆ U := TwoLevel.chainA_cube_subset c (by omega)
  have hUb : Bornology.IsBounded U := (cube_isDomain c (i + 2)).2.1
  set H : (ℤ → ShellField d) → ℝ := exprojShellPsi γ U (L + 2) 0
  have hH (ω) : 0 ≤ H ω := exproj_shellPsi_nonneg γ U (L + 2) 0 ω
  set Z : (ℤ → ShellField d) → ℝ := qiresampleZ M (i - 2) 0 fun k : Fin (exjN d + 1) ↦ exreplCentre c i (exjIdx k)
  have hZ (ω) : 0 ≤ Z ω := zero_le_one.trans (qiresampleZ_one_le M _ _ _ ω)
  set Θ := condLExp 𝒢 (completedLaw M) fun η ↦ viscousMeasure M η none (exreplAnnulus c i)
  let b (ω : ℤ → ShellField d) : ℝ≥0∞ := ENNReal.ofReal (D * Z ω ^ 4) * Θ ω
  have hb : Measurable[𝒢] b :=
    (((measurable_annulusError M (L + 2) i c).pow_const 4).const_mul D).ennreal_ofReal.mul
      (measurable_condLExp _ _ _)
  have hτ : ∀ᵐ ω ∂completedLaw M, viscousMeasure M ω none (cube c i) ≤ b ω := HA M c i (L + 2) hsub
  -- the factor of the right side
  let E (ω : ℤ → ShellField d) : ℝ := (3 : ℝ) ^ (-(d * N / 5 : ℝ)) * (3 : ℝ) ^ (γ * N) *
    (1 + Real.sqrt γ * H ω) ^ 18 * Real.exp (c₂ * H ω ^ 2)
  have hE (ω) : 0 < E ω := by have := hH ω; positivity
  have h3 (ω) (k : ℝ) (hk : 0 ≤ k) (hkK : k ≤ Kd + (3 : ℝ) ^ (d * N₀ / 5 : ℝ)) :
      ENNReal.ofReal (k * E ω) * b ω ≤
      ENNReal.ofReal (D * (Kd + (3 : ℝ) ^ (d * N₀ / 5 : ℝ)) * (3 : ℝ) ^ (-(d * N / 5 : ℝ)) *
        (3 : ℝ) ^ (γ * N) * Z ω ^ 4 * (1 + Real.sqrt γ * H ω) ^ 18 * Real.exp (c₂ * H ω ^ 2)) * Θ ω := by
    have h1 := hE ω
    have h2 := hZ ω
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    calc k * E ω * (D * Z ω ^ 4) ≤ (Kd + (3 : ℝ) ^ (d * N₀ / 5 : ℝ)) * E ω * (D * Z ω ^ 4) := by gcongr
      _ = _ := by simp only [E]; ring
  -- it suffices to bound the conditional moment by a power `5/4`
  suffices h : ∀ᵐ ω ∂completedLaw M, ∃ k : ℝ, 0 ≤ k ∧ k ≤ Kd + (3 : ℝ) ^ (d * N₀ / 5 : ℝ) ∧
      condLExp 𝒢 (completedLaw M) (fun η ↦ ∑ I ∈ cubeCells z L (L - N) (by omega),
        viscousMeasure M η none I ^ (5 / 4 : ℝ)) ω ≤ (ENNReal.ofReal (k * E ω) * b ω) ^ (5 / 4 : ℝ) by
    filter_upwards [h] with ω h
    obtain ⟨k, hk, hkK, h⟩ := h
    refine (ENNReal.rpow_le_rpow h (by norm_num)).trans ?_
    rw [← ENNReal.rpow_mul, show (5 / 4 * (4 / 5) : ℝ) = 1 by norm_num, ENNReal.rpow_one]
    exact h3 ω k hk hkK
  rcases le_or_gt N₀ N with hN | hN
  · -- large depths: the sum over the directions
    have hdir := fun a ↦ HD d₁ hd₁ M hM hrot z L i N hN hL le_rfl (hiU.trans hsub) hmol hσ U hiU hUb b hb hτ a
    have hm (a : Fin d) : AEMeasurable (fun η ↦ ∑ y ∈ (finite_cellIndex d (L - N) L).toFinset,
        slopeViscousMeasure M η (Pi.single a 1) (cube (c + latticePt (L - N) y) (L - N)) ^ (5 / 4 : ℝ))
        (completedLaw M) := by
      refine Finset.aemeasurable_fun_sum _ fun y hy ↦ AEMeasurable.pow_const ?_ _
      have hs : cube (c + latticePt (L - N) y) (L - N) ⊆ cube 0 0 :=
        ((cube_cellPartition (by omega : L - (N : ℤ) ≤ L) c).2.1 y
          ((Set.Finite.mem_toFinset _).1 hy)).trans
          ((TwoLevel.chainA_cube_subset c (by omega : L ≤ i + 2)).trans hsub)
      exact (measurable_slopeViscousMeasure_cube M (Pi.single a 1) hs).aemeasurable
    have hs := condLExp_sum_const_mul_le h𝒢 (μ := completedLaw M) Finset.univ (fun _ : Fin d ↦ (d : ℝ≥0∞))
      fun a _ ↦ hm a
    have hle : ∀ η, ∑ I ∈ cubeCells z L (L - N) (by omega), viscousMeasure M η none I ^ (5 / 4 : ℝ) ≤
        ∑ a : Fin d, d * ∑ y ∈ (finite_cellIndex d (L - N) L).toFinset,
          slopeViscousMeasure M η (Pi.single a 1) (cube (c + latticePt (L - N) y) (L - N)) ^
            (5 / 4 : ℝ) := fun η ↦ by
      rw [Cells.sum_cubeCells]
      refine (Finset.sum_le_sum fun y _ ↦ viscousMeasure_rpow_le M η _).trans (le_of_eq ?_)
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
    filter_upwards [condLExp_mono (mΩ := 𝒢) (P := completedLaw M) (.of_forall hle), hs,
      ae_all_iff.2 hdir] with ω h1 h2 h4
    refine ⟨Kd, hKd0.le, le_add_of_nonneg_right (by positivity), h1.trans (h2.trans ?_)⟩
    refine (Finset.sum_le_sum fun a _ ↦ mul_le_mul' le_rfl (h4 a)).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, ← mul_assoc]
    have e1 : (d * d : ℝ≥0∞) = ENNReal.ofReal ((d * d : ℝ) ^ (4 / 5 : ℝ)) ^ (5 / 4 : ℝ) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.rpow_mul (by positivity),
        show (4 / 5 * (5 / 4) : ℝ) = 1 by norm_num, Real.rpow_one, ENNReal.ofReal_mul hd0.le,
        ENNReal.ofReal_natCast]
    rw [e1, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 3
    simp only [E, hKd]
    ring
  · -- small depths: the sum of the powers is at most the power of the sum
    have hle : ∀ᵐ η ∂completedLaw M, ∑ I ∈ cubeCells z L (L - N) (by omega),
        viscousMeasure M η none I ^ (5 / 4 : ℝ) ≤ b η ^ (5 / 4 : ℝ) := by
      filter_upwards [hτ] with η hη
      refine (sum_rpow_le_rpow_sum _ _).trans (ENNReal.rpow_le_rpow (le_trans ?_ hη) (by norm_num))
      refine (measure_biUnion_finset (f := id) (Cells.pairwiseDisjoint_cubeCells z L (L - N) (by omega))
        fun I hI ↦ by
          obtain ⟨y, -, rfl⟩ := Cells.mem_cubeCells.1 hI
          exact measurableSet_cube _ _).symm.trans_le ?_
      exact measure_mono (Set.iUnion₂_subset fun I hI ↦ (Cells.subset_of_mem_cubeCells hI).trans
        (TwoLevel.chainA_cube_subset c (by omega : L ≤ i)))
    have h1 := condLExp_mono (mΩ := 𝒢) hle
    rw [condLExp_eq_self h𝒢 _ (hb.pow_const _)] at h1
    filter_upwards [h1] with ω h1
    refine ⟨(3 : ℝ) ^ (d * N₀ / 5 : ℝ), by positivity, le_add_of_nonneg_left hKd0.le,
      h1.trans (ENNReal.rpow_le_rpow ?_ (by norm_num))⟩
    refine le_mul_of_one_le_left' ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 : 1 ≤ (3 : ℝ) ^ (d * N₀ / 5 : ℝ) * (3 : ℝ) ^ (-(d * N / 5 : ℝ)) := by
      rw [← Real.rpow_add (by norm_num)]
      refine Real.one_le_rpow (by norm_num) ?_
      have : (N : ℝ) ≤ N₀ := by exact_mod_cast hN.le
      nlinarith
    have h6 : 1 ≤ (3 : ℝ) ^ (γ * N) := Real.one_le_rpow (by norm_num) (by positivity)
    have h7 : 1 ≤ (1 + Real.sqrt γ * H ω) ^ 18 :=
      one_le_pow₀ (le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) (hH ω)))
    have h8 : 1 ≤ Real.exp (c₂ * H ω ^ 2) := Real.one_le_exp (by positivity)
    have h9 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le h5 h6) h7) h8
    refine h9.trans_eq ?_
    simp only [E]
    ring

end ScalarMultifractal.One.Diff.Moments
