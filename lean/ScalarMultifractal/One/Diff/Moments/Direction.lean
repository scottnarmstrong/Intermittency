module

public import ScalarMultifractal.One.Diff.Moments.Annulus
public import ScalarMultifractal.One.Diff.Moments.Flat
public import ScalarMultifractal.One.Diff.Moments.Window
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import AnomalousScaling.Weighted.TreeBottom.CondHolder
import IntermittentField.Exponents.Projections.Tail
import IntermittentField.Ext.Scale.Ratio
import QuenchedIntermittency.Moments.Window.Spatial.Conditioning
import QuenchedIntermittency.Moments.Window.Spatial.Det
import QuenchedIntermittency.Moments.Window.Spatial.ErrorMeasurable
import QuenchedIntermittency.Moments.Window.Spatial.LocalFactors
import ScalarMultifractal.One.Diff.Moments.Collect
import ScalarMultifractal.One.Diff.Moments.ErrorMoment
import ScalarMultifractal.One.Diff.Moments.Factor

/-! # The conditional moment of order `5/4` for one direction (Section 14.2, Steps 2c-2e)

Source: `sections/14b-one.tex:298-330`. For `U = 3^L z + □_L`, `l = L + 2`, `i = l + d₁`, the σ-algebra
`𝒢 = 𝓕_{>l} ∨ 𝓕_{≤l}(ℝ^d ∖ (3^L z + □_i))`, and large depths `N`, the conditional mean of
`∑_I μ^ν_a(I)^{5/4}` over the cells `I` of `U` of scale `L - N` is at most
`(K 3^{-dN/5} 3^{γN} (1+√γ H̃)^{18} e^{c H̃²} b)^{5/4}`, for every bound `b` of the trace of
`3^L z + □_i` which is measurable for `𝒢`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted IntermittentField
open QuenchedIntermittency.Moments ScalarMultifractal.Levels.Parent
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Moments

/-- The variable `Z_0` of the cubes of the annulus is measurable for `𝒢`. -/
theorem measurable_annulusError {d : ℕ} [NeZero d] (M : ABKModel d) (l i : ℤ) (x : Vec d) :
    Measurable[sigmaGT M l ⊔ sigmaLE M l (cube x i)ᶜ]
      (qiresampleZ M (i - 2) 0 (fun k : Fin (exjN d + 1) ↦ exreplCentre x i (exjIdx k))) := by
  refine qiwinB6_local_error M l (i - 2) 0 _ fun j ↦ ?_
  have h := qiwinB6_annulus_exterior (ι := Unit) i (fun _ ↦ x)
    (fun a b hab ↦ absurd (Subsingleton.elim a b) hab) () (k := exjIdx j) (exjIdx_mem j)
  rwa [Set.iUnion_const] at h

/-- The conditional moments of the variables `Z'_I` of the cells of `U` (e.dif0.Zmom). -/
theorem exists_condLExp_cubeError_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ 1 ≤ C ∧ ∀ γ : ℝ, γ ≤ γ₀ →
      ∀ jd : ℕ, 8 * (rhoC d + 3) * (Real.sqrt d + 1) ≤ (3 : ℝ) ^ jd → ∀ M : ABKModel d,
      IsShellModel M γ cstar → IsRotationInvariant M → ∀ (z : Fin d → ℤ) (L i : ℤ) (N : ℕ), 4 ≤ N →
      L + 2 ≤ 0 → L + 2 + jd ≤ i → ∀ U : Set (Vec d), cube (latticePt L z) i ⊆ U →
      Bornology.IsBounded U → ∀ y ∈ cellIndex d (L - N) L, ∀ r : ℝ, 1 ≤ r → r ≤ 30 →
      ∀ᵐ ω ∂completedLaw M,
        condLExp (sigmaGT M (L + 2) ⊔ sigmaLE M (L + 2) (cube (latticePt L z) i)ᶜ) (completedLaw M)
          (fun η ↦ cubeError M (L - N + 2) (latticePt L z + latticePt (L - N) y) η ^ r) ω ≤
        ENNReal.ofReal (C * (1 + Real.sqrt γ * exprojShellPsi γ U (L + 2) 0 ω) ^ 3) ^ r := by
  obtain ⟨γ₀, C, hγ₀, hC, H⟩ := exists_condLExp_windowError_le d hd hcstar (R := 30) (by norm_num)
  refine ⟨γ₀, C, hγ₀, hC, fun γ hle jd hjd M hM hrot z L i N hN hL hi U hQU hUb y hy r hr hr' ↦ ?_⟩
  have hsc : (gridWindow z L N y).scale = L + 2 - N := rfl
  have hce : (gridWindow z L N y).centre = latticePt L z + latticePt (L - N) y := rfl
  have hcz : ‖(gridWindow z L N y).centre - latticePt L z‖ ≤ (3 : ℝ) ^ (L + 2) / 2 := by
    have h1 := mem_cube_iff_norm_sub_lt.1
      (TwoLevel.two_window_grid_centre_mem_iff (z := latticePt L z).2 hy)
    change ‖latticePt L z + latticePt (L - N) y - latticePt L z‖ < _ at h1
    have h2 : (3 : ℝ) ^ L ≤ (3 : ℝ) ^ (L + 2) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [hce]
    linarith
  obtain ⟨hnb, hdist⟩ := window_geometry hjd (w := gridWindow z L N y) rfl (l := L + 2) (i := i)
    (by omega) hcz hi
  have h := H γ M hM hrot hle (gridWindow z L N y) rfl (L + 2) (by omega) hL _ U
    (measurableSet_cube (latticePt L z) i) hdist (hnb.trans hQU) hUb r hr hr'
  rw [hsc, hce, show L + 2 - (N : ℤ) = L - N + 2 by ring] at h
  exact h

/-- **The conditional moment for one direction**, for the depths `N ≥ N₀`. -/
theorem exists_condLExp_slope_sum_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ c : ℝ, 0 < c → ∃ (N₀ : ℕ) (K : ℝ), 0 < K ∧
    ∀ jd : ℕ, 8 * (rhoC d + 3) * (Real.sqrt d + 1) ≤ (3 : ℝ) ^ jd → ∀ M : ABKModel d,
    IsShellModel M γ cstar → IsRotationInvariant M → ∀ (z : Fin d → ℤ) (L i : ℤ) (N : ℕ), N₀ ≤ N →
    L + 2 ≤ 0 → L + 2 + jd ≤ i → cube (latticePt L z) i ⊆ cube 0 0 →
    molecularRatio M.nu γ cstar (L - N - (2 * d * N : ℕ) + 2) ≤ (blockLength κ γ : ℝ)⁻¹ →
    sigmaBar M (L - N + 2) ≤ 4 * (3 : ℝ) ^ (-(γ * N)) * sigmaBar M (L + 2) →
    ∀ U : Set (Vec d), cube (latticePt L z) i ⊆ U → Bornology.IsBounded U →
    ∀ b : (ℤ → ShellField d) → ℝ≥0∞,
    Measurable[sigmaGT M (L + 2) ⊔ sigmaLE M (L + 2) (cube (latticePt L z) i)ᶜ] b →
    (∀ᵐ ω ∂completedLaw M, viscousMeasure M ω none (cube (latticePt L z) i) ≤ b ω) →
    ∀ a : Fin d, ∀ᵐ ω ∂completedLaw M,
      condLExp (sigmaGT M (L + 2) ⊔ sigmaLE M (L + 2) (cube (latticePt L z) i)ᶜ) (completedLaw M)
        (fun η ↦ ∑ y ∈ (finite_cellIndex d (L - N) L).toFinset, slopeViscousMeasure M η (Pi.single a 1)
          (cube (latticePt L z + latticePt (L - N) y) (L - N)) ^ (5 / 4 : ℝ)) ω ≤
      (ENNReal.ofReal (K * (3 : ℝ) ^ (-(d * N / 5 : ℝ)) * (3 : ℝ) ^ (γ * N) *
        (1 + Real.sqrt γ * exprojShellPsi γ U (L + 2) 0 ω) ^ 18 *
          Real.exp (c * exprojShellPsi γ U (L + 2) 0 ω ^ 2)) * b ω) ^ (5 / 4 : ℝ) := by
  obtain ⟨Cδ, γ₁, hγ₁, HF⟩ := exists_condLExp_windowFactor_le d hd hcstar hκ
  obtain ⟨γ₂, C₁, hγ₂, hC₁, HZ⟩ := exists_condLExp_cubeError_le d hd hcstar.1
  obtain ⟨γ₃, hγ₃, Hσ⟩ := scale_ratio d cstar hcstar.1
  obtain ⟨CS, hCS, HS⟩ := exists_sum_slope_cell_le d
  refine ⟨min γ₁ (min γ₂ γ₃), lt_min hγ₁ (lt_min hγ₂ hγ₃), fun γ hγ hle c hc ↦ ?_⟩
  have hle₁ := hle.trans (min_le_left _ _)
  have hle₂ := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hle₃ := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨g, C₂, hg, hC₂, HF⟩ := HF γ hγ hle₁ c hc
  set ρ : ℝ := (3 : ℝ) ^ ((d : ℝ) * g) * (8 * (3 : ℝ) ^ (γ * g)) with hρ
  have hρ0 : 0 < ρ := by positivity
  obtain ⟨K, hK, HK⟩ := near_add_far_le (zero_lt_one.trans_le hC₁) hC₂ hρ0
  refine ⟨(blockLength κ γ).toNat + g, CS ^ (4 / 5 : ℝ) * K, by positivity, ?_⟩
  intro jd hjd M hM hrot z L i N hN hL hi hsub hmol hσN U hQU hUb b hb hτ a
  set 𝒢 := sigmaGT M (L + 2) ⊔ sigmaLE M (L + 2) (cube (latticePt L z) i)ᶜ
  have h𝒢 : 𝒢 ≤ completedSigma M := exterior_le_completedSigma M _ _
  set H : (ℤ → ShellField d) → ℝ := exprojShellPsi γ U (L + 2) 0
  have hH (ω) : 0 ≤ H ω := exproj_shellPsi_nonneg γ U (L + 2) 0 ω
  set I := (finite_cellIndex d (L - N) L).toFinset with hI
  let x (ω : ℤ → ShellField d) : ℝ := C₁ * (1 + Real.sqrt γ * H ω) ^ 3
  have hx0 (ω) : 0 ≤ x ω := by have := hH ω; positivity
  let Z (y : Fin d → ℤ) : (ℤ → ShellField d) → ℝ≥0∞ :=
    cubeError M (L - N + 2) (latticePt L z + latticePt (L - N) y)
  let P (ω : ℤ → ShellField d) : ℝ≥0∞ := ∑ y ∈ I, Z y ω ^ (30 : ℝ)
  let Q (ω : ℤ → ShellField d) : ℝ≥0∞ := ∑ y ∈ I, Z y ω ^ (15 / 2 : ℝ)
  set F : (ℤ → ShellField d) → ℝ≥0∞ := windowFactor M Cδ z L g (L - N) (2 * d * N)
  set R : ℝ := (3 : ℝ) ^ ((d : ℝ) * g) * (sigmaBar M (L - N + 2) / sigmaBar M (L + 2 - g)) with hR
  have hσ (l : ℤ) : 0 < sigmaBar M l := (Annealed.sigmaBar M l).2
  have hR0 : 0 ≤ R := mul_nonneg (by positivity) (div_nonneg (hσ _).le (hσ _).le)
  have hZm (y) : AEMeasurable (Z y) (completedLaw M) :=
    ((qiwinB5_borel_error M _ _ _).ennreal_ofReal.mono (pi_le_completedSigma M) le_rfl).aemeasurable
  have hPm : AEMeasurable P (completedLaw M) :=
    Finset.aemeasurable_fun_sum _ fun y _ ↦ (hZm y).pow_const _
  have hQm : AEMeasurable Q (completedLaw M) :=
    Finset.aemeasurable_fun_sum _ fun y _ ↦ (hZm y).pow_const _
  have hFm : AEMeasurable F (completedLaw M) := aemeasurable_windowFactor M Cδ z (by omega)
  have hcard : (I.card : ℝ≥0∞) = ENNReal.ofReal ((3 : ℝ) ^ ((d : ℝ) * N)) := by
    rw [hI, ← Set.ncard_eq_toFinset_card _ (finite_cellIndex d (L - N) L),
      TwoLevel.ncard_cellIndex_eq_pow (by omega), show (L - (L - (N : ℤ))).toNat = N by omega,
      ← ENNReal.ofReal_natCast, ← Nat.cast_mul, Real.rpow_natCast]
    push_cast
    rfl
  -- the sums of the variables `Z'_I`
  have hsumZ (r : ℝ) (hr : 1 ≤ r) (hr' : r ≤ 30) : ∀ᵐ ω ∂completedLaw M,
      condLExp 𝒢 (completedLaw M) (fun η ↦ ∑ y ∈ I, Z y η ^ r) ω ≤
        ENNReal.ofReal ((3 : ℝ) ^ ((d : ℝ) * N) * x ω ^ r) := by
    have h1 := condLExp_sum_const_mul_le h𝒢 (μ := completedLaw M) I (fun _ ↦ 1)
      (X := fun y η ↦ Z y η ^ r) fun y _ ↦ (hZm y).pow_const _
    have h2 : ∀ᵐ ω ∂completedLaw M, ∀ y ∈ I, condLExp 𝒢 (completedLaw M) (fun η ↦ Z y η ^ r) ω ≤
        ENNReal.ofReal (x ω) ^ r :=
      (Finset.eventually_all I).2 fun y hy ↦ HZ γ hle₂ jd hjd M hM hrot z L i N (by omega) hL hi U hQU hUb
        y ((Set.Finite.mem_toFinset _).1 hy) r hr hr'
    simp only [one_mul] at h1
    filter_upwards [h1, h2] with ω h1 h2
    refine h1.trans ((Finset.sum_le_sum h2).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, hcard, ENNReal.ofReal_rpow_of_nonneg (hx0 ω) (by linarith),
      ← ENNReal.ofReal_mul (by positivity)]
  have hFc := HF jd hjd M hM hrot z L i N (2 * d * N) hN hL hi hmol U hQU hUb
  -- the pointwise bound
  let G (ω : ℤ → ShellField d) : ℝ≥0∞ :=
    ENNReal.ofReal (R ^ (5 / 4 : ℝ) * (3 : ℝ) ^ (-(5 / 12 * (d * N) : ℝ))) *
        (P ω ^ (1 / 6 : ℝ) * F ω ^ (5 / 6 : ℝ)) +
      ENNReal.ofReal ((3 : ℝ) ^ (-(5 / 4 * (d * N) : ℝ))) * Q ω
  have hPFm : AEMeasurable (fun ω ↦ P ω ^ (1 / 6 : ℝ) * F ω ^ (5 / 6 : ℝ)) (completedLaw M) :=
    (hPm.pow_const _).mul (hFm.pow_const _)
  have hGm : AEMeasurable G (completedLaw M) := (hPFm.const_mul _).add (hQm.const_mul _)
  have hpt : ∀ᵐ ω ∂completedLaw M, ∑ y ∈ I, slopeViscousMeasure M ω (Pi.single a 1)
      (cube (latticePt L z + latticePt (L - N) y) (L - N)) ^ (5 / 4 : ℝ) ≤
        ENNReal.ofReal CS * b ω ^ (5 / 4 : ℝ) * G ω := by
    filter_upwards [hτ] with ω hτ
    have h2i : cube (latticePt L z) (L + 2) ⊆ cube (latticePt L z) i :=
      TwoLevel.chainA_cube_subset _ (by omega)
    refine (HS M ω (Pi.single a 1) Cδ z L N g (2 * d * N) (by omega) (by omega) (by omega) hL
      (h2i.trans hsub)).trans (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
        (((slopeViscousMeasure_single_le M ω a _).trans (measure_mono h2i)).trans hτ) (by norm_num))) ?_)
    refine le_of_eq (congrArg₂ _ ?_ ?_)
    · rw [ENNReal.ofReal_mul (Real.rpow_nonneg hR0 _), ← ENNReal.ofReal_rpow_of_nonneg hR0 (by norm_num)]
    · congr 3
      push_cast
      ring
  have hbm : Measurable[𝒢] fun ω ↦ ENNReal.ofReal CS * b ω ^ (5 / 4 : ℝ) :=
    (hb.pow_const _).const_mul _
  have hGc := condLExp_add_left (mΩ := 𝒢) (P := completedLaw M)
    (fun ω ↦ ENNReal.ofReal ((3 : ℝ) ^ (-(5 / 4 * (d * N) : ℝ))) * Q ω)
    (hPFm.const_mul (ENNReal.ofReal (R ^ (5 / 4 : ℝ) * (3 : ℝ) ^ (-(5 / 12 * (d * N) : ℝ)))))
  have hPF := wtCondLExp_holder h𝒢 (μ := completedLaw M) (f := fun ω ↦ P ω ^ (1 / 6 : ℝ))
    (g := fun ω ↦ F ω ^ (5 / 6 : ℝ)) (hPm.pow_const _) (hFm.pow_const _) (p := 6) (q := 6 / 5)
    (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩)
  simp only [← ENNReal.rpow_mul, show (1 / 6 * 6 : ℝ) = 1 by norm_num,
    show (5 / 6 * (6 / 5) : ℝ) = 1 by norm_num, ENNReal.rpow_one,
    show (1 / (6 / 5) : ℝ) = 5 / 6 by norm_num] at hPF
  have hρR : R ≤ ρ * (3 : ℝ) ^ (-(γ * N)) := by
    have h1 := (Hσ γ hγ hle₃ M hM (L + 2) (L + 2 - g) (by omega)).1
    rw [show ((L + 2 : ℤ) : ℝ) - ((L + 2 - g : ℤ) : ℝ) = g by push_cast; ring] at h1
    have h2 : sigmaBar M (L - N + 2) / sigmaBar M (L + 2 - g) ≤
        8 * (3 : ℝ) ^ (γ * g) * (3 : ℝ) ^ (-(γ * N)) := by
      rw [div_le_iff₀ (hσ _)]
      calc _ ≤ 4 * (3 : ℝ) ^ (-(γ * N)) * sigmaBar M (L + 2) := hσN
        _ ≤ 4 * (3 : ℝ) ^ (-(γ * N)) * (2 * (3 : ℝ) ^ (γ * g) * sigmaBar M (L + 2 - g)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
    calc R ≤ (3 : ℝ) ^ ((d : ℝ) * g) * (8 * (3 : ℝ) ^ (γ * g) * (3 : ℝ) ^ (-(γ * N))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by rw [hρ]; ring
  filter_upwards [condLExp_mono (mΩ := 𝒢) hpt, wtCondLExp_mul_of_measurable h𝒢 hbm hGm, hGc, hPF,
    wtCondLExp_mul_of_measurable h𝒢 (h := fun _ ↦ ENNReal.ofReal (R ^ (5 / 4 : ℝ) *
      (3 : ℝ) ^ (-(5 / 12 * (d * N) : ℝ)))) measurable_const hPFm,
    wtCondLExp_mul_of_measurable h𝒢 (h := fun _ ↦ ENNReal.ofReal ((3 : ℝ) ^ (-(5 / 4 * (d * N) : ℝ))))
      measurable_const hQm,
    hsumZ 30 (by norm_num) le_rfl, hsumZ (15 / 2) (by norm_num) (by norm_num), hFc]
    with ω h1 h2 h3 h4 h5 h6 h7 h8 h9
  have h0 := hH ω
  have hφ : 1 ≤ 1 + Real.sqrt γ * H ω := le_add_of_nonneg_right (by positivity)
  refine h1.trans ?_
  rw [h2]
  have hE0 : 0 ≤ K * (3 : ℝ) ^ (-(d * N / 5 : ℝ)) * (3 : ℝ) ^ (γ * N) *
      (1 + Real.sqrt γ * H ω) ^ 18 * Real.exp (c * H ω ^ 2) := by positivity
  have hGb : condLExp 𝒢 (completedLaw M) G ω ≤ ENNReal.ofReal (K * (3 : ℝ) ^ (-(d * N / 5 : ℝ)) *
      (3 : ℝ) ^ (γ * N) * (1 + Real.sqrt γ * H ω) ^ 18 * Real.exp (c * H ω ^ 2)) ^ (5 / 4 : ℝ) := by
    refine h3.trans_le ?_
    rw [Pi.add_apply, h5, h6, ENNReal.ofReal_rpow_of_nonneg hE0 (by norm_num)]
    have h10 : (0 : ℝ) ≤ (3 : ℝ) ^ ((d : ℝ) * N) * x ω ^ (30 : ℝ) := by have := hx0 ω; positivity
    have h11 : (0 : ℝ) ≤ C₂ * (3 : ℝ) ^ (3 * γ * N) * (1 + Real.sqrt γ * H ω) ^ 9 *
        Real.exp (c * H ω ^ 2) := by positivity
    have h12 : (0 : ℝ) ≤ (3 : ℝ) ^ ((d : ℝ) * N) * x ω ^ (15 / 2 : ℝ) := by have := hx0 ω; positivity
    refine (add_le_add (mul_le_mul' le_rfl (h4.trans (mul_le_mul'
      (ENNReal.rpow_le_rpow h7 (by norm_num)) (ENNReal.rpow_le_rpow h9 (by norm_num)))))
      (mul_le_mul' le_rfl h8)).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg h10 (by norm_num), ENNReal.ofReal_rpow_of_nonneg h11 (by norm_num),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg h10 _),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hR0 _) (by positivity)),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg hR0 _) (by positivity))
          (mul_nonneg (Real.rpow_nonneg h10 _) (Real.rpow_nonneg h11 _))) (mul_nonneg (by positivity) h12)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := HK R (d * N) (γ * N) (1 + Real.sqrt γ * H ω) (c * H ω ^ 2) hR0 (by positivity) hφ
      (by positivity) hρR
    rwa [← mul_assoc 3 γ (N : ℝ)] at h
  have hCS2 : ENNReal.ofReal CS = ENNReal.ofReal (CS ^ (4 / 5 : ℝ)) ^ (5 / 4 : ℝ) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.rpow_mul hCS.le]
    norm_num
  refine (mul_le_mul' le_rfl hGb).trans (le_of_eq ?_)
  rw [hCS2, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
  congr 3
  ring

end ScalarMultifractal.One.Diff.Moments
