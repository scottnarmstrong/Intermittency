module

public import AZCondensed.Slopes.SecondRemainder.Restriction
import AZCondensed.Slopes.SecondRemainder.MomentAlgebra
import AZCondensed.Prelim.Grid.Partition

/-! The second-remainder budget has a uniform moment of order 2p. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open DivergenceFormProcess.Decay
open scoped ENNReal

namespace AZCondensed.Slopes

section
variable (d : ℕ) (cstar : ℝ) (J : ℕ) (hJ : 64 ≤ J)
    (e_local_tl_equations : ∀ (M : ABKModel d) (γ cstar : ℝ)
      (_hM : IsShellModel M γ cstar) (_hR : IsRotationInvariant M)
      (y z : Vec d) (j i : ℤ) (_hz : z ∈ cube y (j - 2))
      (_hgap : blockLength γ ≤ j - i) (ω : ℤ → ShellField d)
      (u : H1Function (cube y j)) (g : VectorL2 (cube y j))
      (_hu : IsDivFormWeakSolutionOn (coeffField M.nu j ω) (cube y j) u g)
      (v : H1Function (cube z i))
      (_hv : IsDivFormWeakSolutionOn (coeffField M.nu i ω) (cube z i) v 0),
      let V := cube z i
      let a := fun x ↦ coeffField M.nu j ω x - coeffField M.nu i ω x
      let f := fun x ↦ g x + (u.toFun x - volumeAverage V u.toFun) • skewFieldDiv a x
      MemVectorL2 V (fun x ↦ g x + matVecMul (a x) (u.grad x)) ∧
      MemVectorL2 V f ∧
      ∀ φ : H10Function V,
        let L := ∫ x in V, vecDot (matVecMul (coeffField M.nu i ω x)
          (u.grad x - v.grad x)) (φ.toH1Function.grad x)
        L = -(∫ x in V, vecDot (g x + matVecMul (a x) (u.grad x))
          (φ.toH1Function.grad x)) ∧
        L = -(∫ x in V, vecDot (f x) (φ.toH1Function.grad x)))
    (l_max_recursion :
      ∃ C > 0, ∀ A : ℝ, 1 ≤ A →
        ∃ γ₀ > 0, ∀ (γ : ℝ) (M : ABKModel d),
        IsShellModel M γ cstar → IsRotationInvariant M → 0 < γ → γ ≤ γ₀ →
        ∀ (p : ℝ), 2 ≤ p → p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
        ∀ (q : ℝ), 1 ≤ q → q ≤ A * p →
        ∀ (y z : Vec d) (j i : ℤ), z ∈ cube y (j - 2) →
        blockLength γ ≤ j - i →
        let W := cube y j
        let V := cube z i
        ∃ D : (ℤ → ShellField d) → ℝ,
          Measurable D ∧ (∀ᵐ ω ∂M.P.toMeasure, 1 ≤ D ω) ∧
          (∫⁻ ω, ENNReal.ofReal (D ω) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
            ENNReal.ofReal (C * (3 : ℝ) ^ (C * Real.sqrt γ * ((j : ℝ) - i))) ∧
          ∀ᵐ ω ∂M.P.toMeasure, ∀ (u : H1Function W) (g : VectorL2 W),
            IsNormalizedPair M j W (coeffField M.nu j ω) u g →
            let ξ := affineSlope z i u.toFun
            let v := harmonicCubeFun M z i ω ξ
            let g' := fun x ↦ g x + (u.toFun x - volumeAverage V u.toFun) •
              skewFieldDiv (fun y ↦ coeffField M.nu j ω y - coeffField M.nu i ω y) x
            sizeDelta M i V (g' - (g : Vec d → Vec d)) ≤
              ENNReal.ofReal (Real.sqrt (q * γ) * D ω) ∧
            Book.Ch02.vecNorm ξ ≤ D ω ∧
            ENNReal.ofReal (oscillationScaled i V (u.toFun - v)) + sizeDelta M i V g' ≤
              ENNReal.ofReal (((3 : ℝ) ^ (-((j : ℝ) - i) / 4) + Real.sqrt (q * γ)) * D ω))
    (e_local_drift :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ A : ℝ, 1 ≤ A →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n m L₁ c : ℤ), n + 2 ≤ c →
    ∀ (_hML : blockLength γ ≤ m - L₁) (_hLc : (J : ℤ) * blockLength γ ≤ L₁ - c),
    m - c ≤ 3 * (J : ℤ) * blockLength γ →
    ∀ k k' : Fin d → ℤ,
    let z : Vec d := (3 : ℝ) ^ (L₁ - 2) • fun i ↦ (k i : ℝ)
    let z' : Vec d := z + (3 : ℝ) ^ (c - 2) • fun i ↦ (k' i : ℝ)
    ∀ (_hz : z ∈ cube 0 (m - 2)), z' - z ∈ cube 0 (L₁ - 2) →
    ∀ (_hS : cube z L₁ ⊆ cube 0 m) (_hD : cube z' c ⊆ cube z L₁),
    ∀ ξ : Vec d,
    let N : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦
      let u := harmonicCubeFun M 0 m ω ξ
      let w_pc := twoLevelDifference M m L₁ z ω ξ
      let g_b : Vec d → Vec d := fun x ↦
        (u x - volumeAverage (cube z L₁) u) •
          DivergenceFormProcess.Decay.skewFieldDiv
            (fun y ↦ coeffField M.nu m ω y - coeffField M.nu L₁ ω y) x
      ENNReal.ofReal (Algsuperdiff.Section4.Provider.ExcessDecay.oscillationScaled
        L₁ (cube z L₁) w_pc) + sizeDelta M L₁ (cube z L₁) g_b
    AEMeasurable N M.P.toMeasure ∧
    ∀ q : ℝ, 1 ≤ q → q ≤ A * p →
      (∫⁻ ω, N ω ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
        ENNReal.ofReal (C * Book.Ch02.vecNorm ξ * Real.sqrt (q * γ)))

include hJ e_local_tl_equations l_max_recursion e_local_drift

/-- At each triple, the restriction witness times the parent budget is
an a.e.-measurable majorant with the required order-2p moment. -/
theorem secondRemainder_budget_majorant_of_inputs :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (k : ℕ), 3 * J ≤ k →
    ∀ (n g₀ m L c : ℤ), n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
    (∃ i : ℕ, (threeScaleLadder n g₀ (blockLength γ) J k)[i]? = some m ∧
      (threeScaleLadder n g₀ (blockLength γ) J k)[i + 1]? = some L ∧
      (threeScaleLadder n g₀ (blockLength γ) J k)[i + 2]? = some c) →
    ∀ a b : Fin d → ℤ,
    let z : Vec d := (3 : ℝ) ^ (L - 2) • fun i ↦ (a i : ℝ)
    let z' : Vec d := z + (3 : ℝ) ^ (c - 2) • fun i ↦ (b i : ℝ)
    z ∈ cube 0 (m - 2) → z' - z ∈ cube 0 (L - 2) →
    cube z L ⊆ cube (0 : Vec d) m → cube z' c ⊆ cube z L →
    ∃ Y : Vec d → (ℤ → ShellField d) → ℝ≥0∞,
    ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      AEMeasurable (Y ξ) M.P.toMeasure ∧
      (∀ᵐ ω ∂M.P.toMeasure,
        ENNReal.ofReal (oscillationScaled c (cube z' c)
          (threeScaleRemainderFun M m L c z z' ω ξ)) +
          sizeDelta M c (cube z' c) (secondRemainderForcing M m L c z z' ω ξ) ≤ Y ξ ω) ∧
      (∫⁻ ω, (Y ξ ω) ^ (2 * p) ∂M.P.toMeasure) ^ (1 / (2 * p)) ≤ ENNReal.ofReal (C * p * γ) := by
  obtain ⟨C₀, hC₀, hdrift⟩ := e_local_drift
  obtain ⟨Cb, γb, hCb, hγb, hγb₀, hb⟩ := hdrift 4 (by norm_num)
  obtain ⟨CD, hCD, γD, hγD, hD⟩ := secondRemainder_restriction_of_inputs d cstar
    e_local_tl_equations l_max_recursion
  obtain ⟨γs, hγs, hsmall⟩ := secondRemainder_restriction_factors hCD J hJ
  let γ₀ := min γb (min γD (min γs (1 / 4)))
  have hγ₀ : 0 < γ₀ := lt_min hγb (lt_min hγD (lt_min hγs (by norm_num)))
  have hγ₀b : γ₀ ≤ γb := min_le_left _ _
  have hγ₀D : γ₀ ≤ γD := (min_le_right _ _).trans (min_le_left _ _)
  have hγ₀s : γ₀ ≤ min γs (1 / 4) := (min_le_right _ _).trans (min_le_right _ _)
  let C := 18 * CD * Cb
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C₀, hC₀, C, γ₀, hC, hγ₀, hγ₀b.trans hγb₀, ?_⟩
  intro γ hγ hγ₀ p hp hp₀ M hM hR k hk n g₀ m L c hg₀ hg₁ htriple
    a b z z' hz hz' hW hV
  have hγ₄ := hγ₀.trans (hγ₀s.trans (min_le_right _ _))
  have hh : 0 < blockLength γ := Int.ceil_pos.2 (mul_pos (by norm_num)
    (abs_pos.2 (Real.logb_neg (by norm_num) hγ (by linarith)).ne))
  have hpmax : p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) := by
    have hh' : 0 < γ * (blockLength γ : ℝ) := mul_pos hγ (Int.cast_pos.2 hh)
    have hC₀' : 1 ≤ C₀ := by linarith only [(le_max_left _ _).trans hC₀]
    have hs : (p * Real.sqrt (γ * (blockLength γ : ℝ))) ^ 2 ≤ 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hh'.le, ← mul_assoc, one_pow]
      exact hp₀.trans (inv_le_one_of_one_le₀ hC₀')
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hh'.le, ← Real.sqrt_eq_rpow, ← one_div]
    exact (le_div_iff₀ (Real.sqrt_pos.2 hh')).2
      ((sq_le_sq₀ (by positivity) zero_le_one).1 hs)
  have ⟨i, hm, hL, hc⟩ := htriple
  have hn := (threeScaleLadder_third_mem n g₀ (blockLength γ) J k i hh hg₁ hJ hc).1
  rw [threeScaleLadder_eq_slopeScales hh hg₀ hg₁ hJ hk] at hm hL hc
  have hi : i + 2 < (k - 1) / J + 2 := by
    by_contra h
    simp only [List.getElem?_ofFn, dite_eq_right h, reduceCtorEq] at hc
  have h1i : i + 1 < (k - 1) / J + 2 := by omega
  have h0i : i < (k - 1) / J + 2 := by omega
  simp only [List.getElem?_ofFn, dite_eq_left hi, dite_eq_left h1i, dite_eq_left h0i,
    Option.some.injEq] at hm hL hc
  have hscales := slopeScale_triple_gaps hγ hγ₄ n g₀ hg₀ hg₁ J k hJ hk i hi
  dsimp only at hscales
  rw [hm, hL, hc] at hscales
  obtain ⟨hmL, hLc, hmc⟩ := hscales
  have hLge : c ≤ L := by
    have : 0 ≤ (J : ℤ) * blockLength γ := mul_nonneg (by positivity) hh.le
    omega
  have hzl : ∃ a : Fin d → ℤ, z' = (3 : ℝ) ^ (c - 2) • fun j ↦ (a j : ℝ) := by
    have hz' : z' ∈ Set.range (fun b : Fin d → ℤ ↦ triadicLatticePoint (L - 2) a +
        triadicLatticePoint (c - 2) b) := ⟨b, rfl⟩
    rw [Prelim.range_latticePoint_add_eq (by omega : c - 2 ≤ L - 2) a] at hz'
    obtain ⟨b', hb'⟩ := hz'
    exact ⟨b', hb'.symm⟩
  have hz'mem : z' ∈ cube z (L - 2) := by
    simpa only [cube, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, sub_eq_neg_add, neg_zero, zero_add] using hz'
  obtain ⟨D, hDm, _, hDmoment, hRbound⟩ := hD γ M hM hR hγ (hγ₀.trans hγ₀D)
    p hp hpmax J k hJ hk n g₀ m L c hg₀ hg₁ htriple z z' hz hz'mem ⟨a, rfl⟩ hzl hW hV
  let N (ξ : Vec d) (ω : ℤ → ShellField d) := ENNReal.ofReal (oscillationScaled L (cube z L)
    (twoLevelDifference M m L z ω ξ)) + sizeDelta M L (cube z L) (parentComparisonForcing M m L z ω ξ)
  let A := ENNReal.ofReal ((3 : ℝ) ^ (-(J : ℝ) * (blockLength γ : ℝ) / 4) + 2 * Real.sqrt (p * γ))
  let Y (ξ : Vec d) (ω : ℤ → ShellField d) := A * ENNReal.ofReal (D ω) * N ξ ω
  refine ⟨Y, ?_⟩
  intro ξ hξ
  obtain ⟨hNm, hmom⟩ := hb γ hγ (hγ₀.trans hγ₀b) p hp hp₀ M hM hR n m L c hn hmL hLc hmc
    a b hz hz' hW hV ξ
  have hN := hmom (4 * p) (by linarith only [hp]) le_rfl
  have hYm : AEMeasurable (Y ξ) M.P.toMeasure :=
    (aemeasurable_const.mul hDm.ennreal_ofReal.aemeasurable).mul hNm
  refine ⟨hYm, hRbound.mono (fun ω hω ↦ hω ξ hξ), ?_⟩
  change (∫⁻ ω, N ξ ω ^ (4 * p) ∂M.P.toMeasure) ^ (1 / (4 * p)) ≤ _ at hN
  rw [hξ, mul_one, show 4 * p * γ = 4 * (p * γ) by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at hN
  have hN' : (∫⁻ ω, N ξ ω ^ (4 * p) ∂M.P.toMeasure) ^ (1 / (4 * p)) ≤
      ENNReal.ofReal (2 * Cb * Real.sqrt (p * γ)) := by
    rw [show Real.sqrt (4 : ℝ) = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hN
    simpa only [← mul_assoc, mul_comm Cb 2] using hN
  have hLcgap : (L : ℝ) - c ≤ 3 * (J : ℝ) * (blockLength γ : ℝ) := by
    exact_mod_cast (show L - c ≤ 3 * (J : ℤ) * blockLength γ from by omega)
  obtain ⟨hco, hgrowth⟩ := hsmall γ p hγ (hγ₀.trans hγ₀s) hp hpmax _ hLcgap
  have hD' : (∫⁻ ω, ENNReal.ofReal (D ω) ^ (4 * p) ∂M.P.toMeasure) ^ (1 / (4 * p)) ≤
      ENNReal.ofReal (3 * CD) := by
    refine hDmoment.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_comm 3 CD]
    exact mul_le_mul_of_nonneg_left hgrowth hCD.le
  have hprod := pair_rootMoment_mul_le (μ := M.P.toMeasure) (by linarith only [hp] : 0 < 2 * p)
    (X := fun ω ↦ ENNReal.ofReal (D ω)) (Y := N ξ) (A := A) (Z := Y ξ)
    ENNReal.ofReal_ne_top hDm.ennreal_ofReal (fun _ ↦ ENNReal.ofReal_ne_top)
    (ae_of_all _ fun _ ↦ le_rfl)
  rw [show 2 * (2 * p) = 4 * p by ring] at hprod
  refine hprod.trans ((mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hco) hD') hN').trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show 3 * Real.sqrt (p * γ) * (3 * CD) * (2 * Cb * Real.sqrt (p * γ)) =
    C * (Real.sqrt (p * γ) ^ 2) by dsimp only [C]; ring, Real.sq_sqrt (by positivity)]
  ring

/-- Equation (8.12). For each triple, the root moment of order 2p of the second-remainder budget is
at most Cpγ. The standing J is fixed as a function of d in Proposition 3.3. -/
theorem secondRemainder_size_moment_of_inputs :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (k : ℕ), 3 * J ≤ k →
    ∀ (n g₀ m L c : ℤ), n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
    (∃ i : ℕ, (threeScaleLadder n g₀ (blockLength γ) J k)[i]? = some m ∧
      (threeScaleLadder n g₀ (blockLength γ) J k)[i + 1]? = some L ∧
      (threeScaleLadder n g₀ (blockLength γ) J k)[i + 2]? = some c) →
    ∀ a b : Fin d → ℤ,
    let z : Vec d := (3 : ℝ) ^ (L - 2) • fun i ↦ (a i : ℝ)
    let z' : Vec d := z + (3 : ℝ) ^ (c - 2) • fun i ↦ (b i : ℝ)
    z ∈ cube 0 (m - 2) → z' - z ∈ cube 0 (L - 2) →
    cube z L ⊆ cube (0 : Vec d) m → cube z' c ⊆ cube z L →
    ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      (∫⁻ ω, (ENNReal.ofReal (oscillationScaled c (cube z' c)
        (threeScaleRemainderFun M m L c z z' ω ξ)) +
        sizeDelta M c (cube z' c) (secondRemainderForcing M m L c z z' ω ξ)) ^ (2 * p)
        ∂M.P.toMeasure) ^ (1 / (2 * p)) ≤ ENNReal.ofReal (C * p * γ) := by
  obtain ⟨C₀, hC₀, C, γ₀, hC, hγ₀, hγ₀₀, h⟩ :=
    secondRemainder_budget_majorant_of_inputs d cstar J hJ e_local_tl_equations
      l_max_recursion e_local_drift
  refine ⟨C₀, hC₀, C, γ₀, hC, hγ₀, hγ₀₀, ?_⟩
  intro γ hγ hsmall p hp hp₀ M hM hR k hk n g₀ m L c hg₀ hg₁ htriple
    a b z z' hz hz' hW hV ξ hξ
  obtain ⟨Y, hY⟩ := h γ hγ hsmall p hp hp₀ M hM hR k hk n g₀ m L c hg₀ hg₁ htriple
    a b hz hz' hW hV
  obtain ⟨_, hle, hmoment⟩ := hY ξ hξ
  have hp₂ : 0 ≤ 2 * p := by linarith only [hp]
  exact (ENNReal.rpow_le_rpow
    (lintegral_mono_ae (hle.mono fun _ h ↦ ENNReal.rpow_le_rpow h hp₂)) (by positivity)).trans hmoment

end

end AZCondensed.Slopes
