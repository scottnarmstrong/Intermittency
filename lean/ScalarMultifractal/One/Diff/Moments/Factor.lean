module

public import ScalarMultifractal.One.Diff.Moments.Flat
public import ScalarMultifractal.One.Diff.Moments.CellSum
import AnomalousScaling.Weighted.Children.TreeChild
import AnomalousScaling.Weighted.TreeBottom.CondHolder
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Corollaries.LLN.Facts
import QuenchedIntermittency.Moments.Window.Spatial.ErrorMeasurable
import ScalarMultifractal.One.Diff.Moments.ErrorMoment
import ScalarMultifractal.One.Diff.Moments.OrderFour

/-! # The conditional mean of the window factor (Section 14.2, Step 2e)

Source: `sections/14b-one.tex:320-326`. With `𝒢 = 𝓕_{>l} ∨ 𝓕_{≤l}(ℝ^d ∖ Q)`, `l = L + 2`, the conditional
Hölder inequality with the exponents `4` and `4/3`, the conditional moments of `Z_w`, the conditional mean of
the maximal observables of order `4` and the growth of `𝒮_4` bound the conditional mean of
`∑_{m ≤ T} 3^{-m} ∑_w Z_w³ (∑_b S^♭_{w,e_b})^{3/4}` by `C 3^{3γN} (1 + √γ H̃)^9 e^{c H̃²}`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted IntermittentField
open QuenchedIntermittency.Moments
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Moments

/-- The conditional expectation of a finite sum with constant weights. -/
theorem condLExp_sum_const_mul_le {Ω ι : Type*} {m m₀ : MeasurableSpace Ω} {μ : @Measure Ω m₀}
    [IsFiniteMeasure μ] (hm : m ≤ m₀) (s : Finset ι) (a : ι → ℝ≥0∞) {X : ι → Ω → ℝ≥0∞}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ) :
    ∀ᵐ ω ∂μ, μ⁻[fun η ↦ ∑ i ∈ s, a i * X i η | m] ω ≤ ∑ i ∈ s, a i * μ⁻[X i | m] ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [condLExp_const hm]
    exact .of_forall fun _ ↦ le_rfl
  | insert i s hi ih =>
    have hXi := hX i (Finset.mem_insert_self i s)
    have h1 := condLExp_add_left (mΩ := m) (P := μ) (fun η ↦ ∑ j ∈ s, a j * X j η) (hXi.const_mul (a i))
    filter_upwards [h1, ih fun j hj ↦ hX j (Finset.mem_insert_of_mem hj),
      wtCondLExp_mul_of_measurable hm (h := fun _ ↦ a i) measurable_const hXi] with ω h1 h2 h3
    simp only [Finset.sum_insert hi]
    refine h1.trans_le ?_
    rw [Pi.add_apply, h3]
    exact add_le_add le_rfl h2

/-- One window and one depth: the conditional Hölder inequality with the exponents `4` and `4/3`. -/
private theorem condLExp_cube_mul_rpow_le {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : @Measure Ω m₀}
    [IsFiniteMeasure μ] (hm : m ≤ m₀) {ι : Type*} [Fintype ι] {Z : Ω → ℝ≥0∞} {S : ι → Ω → ℝ≥0∞}
    (hZ : AEMeasurable Z μ) (hS : ∀ j, AEMeasurable (S j) μ) {A B : Ω → ℝ≥0∞}
    (hA : ∀ᵐ ω ∂μ, μ⁻[fun η ↦ Z η ^ (12 : ℝ) | m] ω ≤ A ω ^ (12 : ℝ))
    (hB : ∀ j, ∀ᵐ ω ∂μ, μ⁻[S j | m] ω ≤ B ω) :
    ∀ᵐ ω ∂μ, μ⁻[fun η ↦ Z η ^ (3 : ℝ) * (∑ j, S j η) ^ (3 / 4 : ℝ) | m] ω ≤
      A ω ^ (3 : ℝ) * (Fintype.card ι * B ω) ^ (3 / 4 : ℝ) := by
  have h1 := wtCondLExp_holder hm (μ := μ) (f := fun η ↦ Z η ^ (3 : ℝ))
    (g := fun η ↦ (∑ j, S j η) ^ (3 / 4 : ℝ)) (hZ.pow_const _)
    ((Finset.aemeasurable_fun_sum _ fun j _ ↦ hS j).pow_const _) (p := 4) (q := 4 / 3)
    (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩)
  have h2 := condLExp_sum_const_mul_le hm (μ := μ) Finset.univ (fun _ : ι ↦ 1) fun j _ ↦ hS j
  simp only [← ENNReal.rpow_mul, show (3 * 4 : ℝ) = 12 by norm_num,
    show (3 / 4 * (4 / 3) : ℝ) = 1 by norm_num, ENNReal.rpow_one, one_mul,
    show (1 / (4 / 3) : ℝ) = 3 / 4 by norm_num] at h1 h2
  filter_upwards [h1, h2, hA, ae_all_iff.2 hB] with ω h1 h2 hA hB
  refine h1.trans (mul_le_mul' ?_ (ENNReal.rpow_le_rpow ?_ (by norm_num)))
  · refine (ENNReal.rpow_le_rpow hA (by norm_num)).trans_eq ?_
    rw [← ENNReal.rpow_mul]
    norm_num
  · refine h2.trans ((Finset.sum_le_sum fun j _ ↦ hB j).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

private theorem sum_half_pow_le (T : ℕ) :
    ∑ m ∈ Finset.range (T + 1), (3 : ℝ) ^ (-(m : ℝ)) * (3 : ℝ) ^ ((m : ℝ) / 2) ≤ 3 := by
  have hr : (3 : ℝ) ^ (-(1 / 2) : ℝ) ≤ 2 / 3 := by
    refine (Real.rpow_le_rpow_iff (z := 2) (by positivity) (by norm_num) (by norm_num)).1 ?_
    rw [← Real.rpow_mul (by norm_num)]
    norm_num
  have h0 : (0 : ℝ) ≤ (3 : ℝ) ^ (-(1 / 2) : ℝ) := by positivity
  have e (m : ℕ) : (3 : ℝ) ^ (-(m : ℝ)) * (3 : ℝ) ^ ((m : ℝ) / 2) = ((3 : ℝ) ^ (-(1 / 2) : ℝ)) ^ m := by
    rw [← Real.rpow_add (by norm_num), ← Real.rpow_mul_natCast (by norm_num)]
    congr 1
    ring
  simp only [e]
  refine (Finset.sum_le_sum fun m _ ↦ pow_le_pow_left₀ h0 hr m).trans ?_
  refine ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _
    fun _ _ ↦ by positivity).trans ?_
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- The window factor is measurable in the shells. -/
theorem aemeasurable_windowFactor {d : ℕ} [NeZero d] (M : ABKModel d) (Cδ : ℝ) (z : Fin d → ℤ) {L s : ℤ}
    {g T : ℕ} (hs : s + g ≤ L) : AEMeasurable (windowFactor M Cδ z L g s T) (completedLaw M) := by
  refine Finset.aemeasurable_fun_sum _ fun m _ ↦ (Finset.aemeasurable_fun_sum _ fun v _ ↦ ?_).const_mul _
  have hsc : (gridWindow z L g v).scale = L + 2 - g := rfl
  refine AEMeasurable.mul (AEMeasurable.pow_const ?_ _)
    ((Finset.aemeasurable_fun_sum _ fun j _ ↦ ?_).pow_const _)
  · exact ((qiwinB5_borel_error M _ _ _).ennreal_ofReal.mono (pi_le_completedSigma M) le_rfl).aemeasurable
  · exact ((wtChildren_measurable_flatObservable M Cδ (Pi.single j 1) 0 (by rw [hsc]; omega)
      (by norm_num)).mono (pi_le_completedSigma M) le_rfl).aemeasurable

/-- **The conditional mean of the window factor.** -/
theorem exists_condLExp_windowFactor_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ Cδ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ c : ℝ, 0 < c →
    ∃ (g : ℕ) (C : ℝ), 4 ≤ g ∧ 0 < C ∧
    ∀ jd : ℕ, 8 * (rhoC d + 3) * (Real.sqrt d + 1) ≤ (3 : ℝ) ^ jd → ∀ M : ABKModel d,
    IsShellModel M γ cstar → IsRotationInvariant M → ∀ (z : Fin d → ℤ) (L i : ℤ) (N T : ℕ),
    (blockLength κ γ).toNat + g ≤ N → L + 2 ≤ 0 → L + 2 + jd ≤ i →
    molecularRatio M.nu γ cstar (L - N - T + 2) ≤ (blockLength κ γ : ℝ)⁻¹ →
    ∀ U : Set (Vec d), cube (latticePt L z) i ⊆ U → Bornology.IsBounded U →
    ∀ᵐ ω ∂completedLaw M,
      condLExp (sigmaGT M (L + 2) ⊔ sigmaLE M (L + 2) (cube (latticePt L z) i)ᶜ) (completedLaw M)
        (windowFactor M Cδ z L g (L - N) T) ω ≤
      ENNReal.ofReal (C * (3 : ℝ) ^ (3 * γ * N) *
        (1 + Real.sqrt γ * exprojShellPsi γ U (L + 2) 0 ω) ^ 9 *
          Real.exp (c * exprojShellPsi γ U (L + 2) 0 ω ^ 2)) := by
  obtain ⟨Cδ, HF⟩ := exists_condLExp_flat_le d hd hcstar hκ
  obtain ⟨γ₁, hγ₁, HF⟩ := HF 4 (by norm_num)
  obtain ⟨γ₂, C₁, hγ₂, hC₁, HZ⟩ := exists_condLExp_windowError_le d hd hcstar.1 (R := 12) (by norm_num)
  obtain ⟨γ₃, C₃, hγ₃, hC₃, HS⟩ := exists_structureFn_four_le d hd hcstar hκ
  refine ⟨Cδ, min (min γ₁ γ₂) (min γ₃ (1 / 6)),
    lt_min (lt_min hγ₁ hγ₂) (lt_min hγ₃ (by norm_num)), fun γ hγ hle c hc ↦ ?_⟩
  have hle₁ := hle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hle₂ := hle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hle₃ := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hle₆ := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨g, C₂, hg, hC₂, HF⟩ := HF γ hγ hle₁ c hc
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  set K : ℝ := d * (C₂ * (C₃ * 3 ^ (8 * γ))) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨g, 3 * 3 ^ (d * (g + 1)) * (C₁ ^ 3 * K ^ (3 / 4 : ℝ)), hg, by positivity, ?_⟩
  intro jd hjd M hM hrot z L i N T hN hL hi hmol U hQU hUb
  set 𝒢 := sigmaGT M (L + 2) ⊔ sigmaLE M (L + 2) (cube (latticePt L z) i)ᶜ
  have h𝒢 : 𝒢 ≤ completedSigma M := exterior_le_completedSigma M _ _
  set H : (ℤ → ShellField d) → ℝ := exprojShellPsi γ U (L + 2) 0
  have hH (ω) : 0 ≤ H ω := exproj_shellPsi_nonneg γ U (L + 2) 0 ω
  set V := (finite_cellIndex d (L - g) (L + 1)).toFinset with hV
  let E (ω : ℤ → ShellField d) : ℝ := (C₁ * (1 + Real.sqrt γ * H ω) ^ 3) ^ 3 *
    (K ^ (3 / 4 : ℝ) * Real.exp (c * H ω ^ 2) * (3 : ℝ) ^ (3 * γ * N))
  have hE (ω) : 0 ≤ E ω := by
    have := hH ω
    positivity
  let X (m : ℕ) (v : Fin d → ℤ) (ω : ℤ → ShellField d) : ℝ≥0∞ := windowTerm M Cδ z L g (L - N - m) v ω
  have hflat (m : ℕ) (v) (j : Fin d) : AEMeasurable (flatObservable (sigmaBar M) Cδ M.nu (L - N - m)
      (Pi.single j 1) 4 0 (gridWindow z L g v)) (completedLaw M) := by
    have hsc : (gridWindow z L g v).scale = L + 2 - g := rfl
    exact ((wtChildren_measurable_flatObservable M Cδ (Pi.single j 1) 0 (by rw [hsc]; omega)
      (by norm_num)).mono (pi_le_completedSigma M) le_rfl).aemeasurable
  have hcub (v) : AEMeasurable (cubeError M (L + 2 - g) (gridWindow z L g v).centre) (completedLaw M) :=
    ((qiwinB5_borel_error M _ _ _).ennreal_ofReal.mono (pi_le_completedSigma M) le_rfl).aemeasurable
  have hXm (m : ℕ) (v) : AEMeasurable (X m v) (completedLaw M) :=
    ((hcub v).pow_const _).mul ((Finset.aemeasurable_fun_sum _ fun j _ ↦ hflat m v j).pow_const _)
  -- one window and one depth
  have hone (m : ℕ) (hm : m ≤ T) (v) (hv : v ∈ V) : ∀ᵐ ω ∂completedLaw M,
      condLExp 𝒢 (completedLaw M) (X m v) ω ≤ ENNReal.ofReal (E ω * (3 : ℝ) ^ ((m : ℝ) / 2)) := by
    set w := gridWindow z L g v with hw
    have hsc : w.scale = L + 2 - g := rfl
    have hcz : ‖w.centre - latticePt L z‖ ≤ (3 : ℝ) ^ (L + 2) / 2 := by
      have h1 := (gridWindow_subset z L (g := g) (by omega) ((Set.Finite.mem_toFinset _).1 hv)).1
      have h2 : (3 : ℝ) ^ (L + 1) ≤ (3 : ℝ) ^ (L + 2) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      linarith
    obtain ⟨hnb, hdist⟩ := window_geometry hjd (w := w) rfl (l := L + 2) (i := i) (by omega) hcz hi
    have hmol' : molecularRatio M.nu γ cstar (L - N - m + 2) ≤ (blockLength κ γ : ℝ)⁻¹ :=
      (Corollaries.LLN.molecularRatio_anti hγ hcstar.1 (by omega)).trans hmol
    have hA := HZ γ M hM hrot hle₂ w rfl (L + 2) (by omega) hL _ U (measurableSet_cube (latticePt L z) i)
      hdist (hnb.trans hQU) hUb 12 (by norm_num) le_rfl
    have hB (j : Fin d) : ∀ᵐ ω ∂completedLaw M, condLExp 𝒢 (completedLaw M)
        (flatObservable (sigmaBar M) Cδ M.nu (L - N - m) (Pi.single j 1) 4 0 w) ω ≤
          ENNReal.ofReal (C₂ * Real.exp (c * H ω ^ 2)) *
            ENNReal.ofReal (C₃ * (3 : ℝ) ^ (4 * γ * (N + 2 + m))) := by
      have he : vecNorm (Pi.single j 1 : Vec d) = 1 := by simp [vecNorm]
      have h := HF jd hjd M hM hrot (L - N - m) (L + 2) i (by omega) hL hi hmol' (Pi.single j 1) he w rfl
        hsc (latticePt L z) U hcz hQU hUb
      filter_upwards [h] with ω h
      refine h.trans (mul_le_mul' le_rfl ((HS γ hγ hle₃ M hM hrot _ hmol' _ he _ _).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by linarith)))))
      rw [hsc]
      push_cast
      have : (0 : ℝ) ≤ g := Nat.cast_nonneg g
      nlinarith
    filter_upwards [condLExp_cube_mul_rpow_le h𝒢 (hcub v) (fun j ↦ hflat m v j)
      (A := fun ω ↦ ENNReal.ofReal (C₁ * (1 + Real.sqrt γ * H ω) ^ 3)) hA hB] with ω h
    refine h.trans ?_
    have h0 := hH ω
    have e : (Fintype.card (Fin d) : ℝ≥0∞) = ENNReal.ofReal d := by
      rw [Fintype.card_fin, ENNReal.ofReal_natCast]
    rw [e, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : (d : ℝ) * (C₂ * Real.exp (c * H ω ^ 2) * (C₃ * (3 : ℝ) ^ (4 * γ * (N + 2 + m)))) =
        K * (Real.exp (c * H ω ^ 2) * (3 : ℝ) ^ (4 * γ * (N + m))) := by
      rw [hK, show 4 * γ * ((N : ℝ) + 2 + m) = 8 * γ + 4 * γ * (N + m) by ring,
        Real.rpow_add (by norm_num)]
      ring
    have e2 : (Real.exp (c * H ω ^ 2)) ^ (3 / 4 : ℝ) ≤ Real.exp (c * H ω ^ 2) := by
      have h1 : 1 ≤ Real.exp (c * H ω ^ 2) := Real.one_le_exp (by positivity)
      simpa using Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (3 / 4 : ℝ) ≤ 1)
    have e3 : ((3 : ℝ) ^ (4 * γ * (N + m))) ^ (3 / 4 : ℝ) ≤ (3 : ℝ) ^ (3 * γ * N) * (3 : ℝ) ^ ((m : ℝ) / 2) := by
      rw [← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    have e4 (x : ℝ) : x ^ (3 : ℝ) = x ^ 3 := by exact_mod_cast Real.rpow_natCast x 3
    rw [e1, e4, Real.mul_rpow hK0.le (by positivity),
      Real.mul_rpow (x := Real.exp (c * H ω ^ 2)) (by positivity) (by positivity)]
    calc _ ≤ (C₁ * (1 + Real.sqrt γ * H ω) ^ 3) ^ 3 * (K ^ (3 / 4 : ℝ) * (Real.exp (c * H ω ^ 2) *
          ((3 : ℝ) ^ (3 * γ * N) * (3 : ℝ) ^ ((m : ℝ) / 2)))) := by gcongr
      _ = _ := by simp only [E]; ring
  -- the sum over the windows and the depths
  have hinner (m : ℕ) (hm : m ∈ Finset.range (T + 1)) : ∀ᵐ ω ∂completedLaw M,
      condLExp 𝒢 (completedLaw M) (fun η ↦ ∑ v ∈ V, X m v η) ω ≤
        V.card * ENNReal.ofReal (E ω * (3 : ℝ) ^ ((m : ℝ) / 2)) := by
    have h1 := condLExp_sum_const_mul_le h𝒢 (μ := completedLaw M) V (fun _ ↦ 1) fun v _ ↦ hXm m v
    have h2 : ∀ᵐ ω ∂completedLaw M, ∀ v ∈ V, condLExp 𝒢 (completedLaw M) (X m v) ω ≤
        ENNReal.ofReal (E ω * (3 : ℝ) ^ ((m : ℝ) / 2)) :=
      (Finset.eventually_all V).2 fun v hv ↦ hone m (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)) v hv
    simp only [one_mul] at h1
    filter_upwards [h1, h2] with ω h1 h2
    refine h1.trans ((Finset.sum_le_sum h2).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  have houter := condLExp_sum_const_mul_le h𝒢 (μ := completedLaw M) (Finset.range (T + 1))
    (fun m ↦ ENNReal.ofReal ((3 : ℝ) ^ (-(m : ℝ)))) (X := fun m η ↦ ∑ v ∈ V, X m v η)
    fun m _ ↦ Finset.aemeasurable_fun_sum _ fun v _ ↦ hXm m v
  have hinner' := (Finset.eventually_all (Finset.range (T + 1))).2 hinner
  filter_upwards [houter, hinner'] with ω h1 h2
  refine h1.trans ((Finset.sum_le_sum fun m hm ↦ mul_le_mul' le_rfl (h2 m hm)).trans ?_)
  have hcard : (V.card : ℝ≥0∞) = ENNReal.ofReal (3 ^ (d * (g + 1))) := by
    rw [hV, ← Set.ncard_eq_toFinset_card _ (finite_cellIndex d (L - g) (L + 1)),
      TwoLevel.ncard_cellIndex_eq_pow (by omega), show (L + 1 - (L - (g : ℤ))).toNat = g + 1 by omega,
      ← ENNReal.ofReal_natCast]
    push_cast
    rfl
  have h0 := hH ω
  have hEω := hE ω
  calc _ = ∑ m ∈ Finset.range (T + 1), ENNReal.ofReal (3 ^ (d * (g + 1)) * E ω *
        ((3 : ℝ) ^ (-(m : ℝ)) * (3 : ℝ) ^ ((m : ℝ) / 2))) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [hcard, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
    _ = ENNReal.ofReal (3 ^ (d * (g + 1)) * E ω *
        ∑ m ∈ Finset.range (T + 1), (3 : ℝ) ^ (-(m : ℝ)) * (3 : ℝ) ^ ((m : ℝ) / 2)) := by
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    _ ≤ ENNReal.ofReal (3 ^ (d * (g + 1)) * E ω * 3) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (sum_half_pow_le T) (by positivity))
    _ = _ := by
        congr 1
        simp only [E]
        ring

end ScalarMultifractal.One.Diff.Moments
