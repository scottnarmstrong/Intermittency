module

public import AnomalousScaling.TwoLevel.Defs.Admissible
public import AnomalousScaling.TwoLevel.Defs.LinearSlope
public import AnomalousScaling.TwoLevel.Defs.Solutions
public import AnomalousScaling.TwoLevel.Defs.Error
public import AnomalousScaling.TwoLevel.Defs.Box
public import AnomalousScaling.TwoLevel.Defs.Partition
public import AnomalousScaling.TwoLevel.B4.Psi
public import AnomalousScaling.TwoLevel.B4.AssemblyExpansion
public import AnomalousScaling.TwoLevel.B4.AssemblyBudget
public import AnomalousScaling.Prelim.Defs.Size
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.sigmaIoc
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.Section4.Support.NormalizedL2
public import Algsuperdiff.Section4.Support.AffineExcess
import AnomalousScaling.TwoLevel.B4.AssemblyBasics
import AnomalousScaling.TwoLevel.B4.AssemblyPointwise
import AnomalousScaling.TwoLevel.B4.AssemblyMoments
import AnomalousScaling.TwoLevel.B4.ShellFactor
import AnomalousScaling.TwoLevel.B4.Tail

/-!
# The family `(G_{Q,k}, Y_{Q,k})` and the remainder `Y₂` of one configuration

AZ proof of Theorem `t.two.level`(b), Step 4 (`sections/09-two-levels.tex:552-571`): from the
window and descent estimates, part (a) and expansions of the factors at every specified root,
construct the pairs and `Y₂`, their expansions, the norm budget and the bound on `Σ^rem`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open DivergenceFormProcess.Form
open AnomalousScaling.Root
open scoped ENNReal Pointwise

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} [NeZero d]

/-- The remainder part of Theorem `t.two.level`(b) in one configuration. -/
theorem exists_twoRem_remainder_family (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : 0 < cstar) (hκ : κ ∈ Set.Ioo (2 / 3 : ℝ) 1) (Nstar : ℕ) {sf cH : ℝ}
    (hsf : sf ∈ Set.Ioc (0 : ℝ) (1 / 128)) (hsfN : sf * Nstar ≤ 1 / 128) (hcH : 0 < cH)
    {An A0 Af AA Ae AT AΨ : ℝ} (hAn : 0 ≤ An) (hA0 : 0 ≤ A0) (hAf : 0 ≤ Af) (hAA : 0 ≤ AA)
    (hAe : 0 ≤ Ae) (hAT : 0 ≤ AT) (hAΨ : 0 ≤ AΨ) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256) ∧
    ∀ M : ABKModel d, IsShellModel M M.gamma cstar → M.gamma ≤ γ₀ →
    ∀ h : ℕ, (h : ℤ) = blockLength κ M.gamma → 6 ≤ h →
    ∀ p : ℝ, 2 ≤ p → p * M.gamma * (h : ℝ) ^ 4 ≤ 1 →
    ∀ (CX δcnt ε₀ s₀ rs Ct : ℝ) (D δ aStar : ℕ), 16 * (2 * δ + 6) ≤ D → 16 ≤ aStar →
    ∀ qs Ms : ℝ, 1 ≤ ENNReal.ofReal (Ms * p) →
    ∀ (n : ℤ) (J0 h3 : ℕ) (L' L m : ℤ) (hs : IsTwoScales n h J0 Nstar h3 L' L m)
      (i : pairIndex d n L' L m) (v : Fin d → ℤ)
      (hv : v - i.1.2 ∈ subcubeIndex d n (L' - h3 - 2) (L' - 2)),
    let c := L' - h3
    let b := latticePt n (0 : Fin d → ℤ)
    let y := latticePt n i.1.1
    let x := latticePt n i.1.2
    let V := configWindow hs i v hv
    let r := ENNReal.ofReal (Ms * p)
    let q := Real.sqrt (p * M.gamma)
    let inOrders := fun o : ℝ≥0∞ ↦ ENNReal.ofReal (qs * p) ≤ o ∧ o ≤ r
    let B := fun (bd : ℝ≥0∞) (o : ℝ≥0∞) ↦ if inOrders o then bd else ⊤
    ∀ Yn₁ Y₁ Yn₂ Y₂ Yf Y DD : (ℤ → ShellField d) → ℝ≥0∞,
    (∀ ω, 1 + Yn₁ ω ≤ Y₁ ω) → (∀ ω, 1 + Yn₂ ω ≤ Y₂ ω) →
    -- the window estimates on the parent and on the child
    (∀ ω, ∀ (zΞ : Vec d) (mΞ : ℤ) (Yn Y0 : ℝ≥0∞),
      (zΞ = b ∧ mΞ = m ∧ Yn = Yn₁ ω ∧ Y0 = Y₁ ω) ∨
        (zΞ = y ∧ mΞ = L ∧ Yn = Yn₂ ω ∧ Y0 = Y₂ ω) →
      ∀ e : Vec d, vecNorm e = 1 → ∀ u : H1Function (cube zΞ mΞ),
      IsDivFormWeakSolutionOn (coeffField M.nu mΞ ω) (cube zΞ mΞ) u 0 →
      (∃ w : H10Function (cube zΞ mΞ), w.toH1Function.toFun =ᵐ[volume.restrict (cube zΞ mΞ)]
        fun p ↦ u.toFun p - vecDot e p) →
      (∀ (B : Set (Vec d)) (k : ℤ), IsBox B k → B ⊆ cube zΞ mΞ → c - 1 ≤ k →
        ENNReal.ofReal (cubeOscillation B k fun p ↦ u.toFun p - vecDot e p) ≤ Yn) ∧
      (∀ (U : Set (Vec d)) (k : ℤ), IsBox U k → U ⊆ cube zΞ mΞ → ∀ l, c - 1 ≤ l →
        ENNReal.ofReal (averagedOscillation zΞ mΞ l (fun p ↦ u.toFun p - vecDot e p) U) ≤ Yn ∧
        ENNReal.ofReal (averagedOscillation zΞ mΞ l u.toFun U) ≤ 1 + Yn) ∧
      (∀ w : Fin d → ℤ, latticePt (c - 2) w ∈ cube zΞ mΞ → ∀ l, c < l → l ≤ mΞ + 1 →
        ENNReal.ofReal ((sigmaBar M c) ^ (-(1 / 2 : ℝ)) * Real.sqrt M.nu *
          normalizedL2On (cube (latticePt (c - 2) w) l ∩ cube zΞ mΞ)
            fun p ↦ vecNorm (u.grad p)) ≤ Y0) ∧
      (∀ w : Fin d → ℤ, latticePt (c - 2) w ∈ cube zΞ mΞ →
        ∀ k j : ℤ, c < k → k ≤ j → j ≤ mΞ + 1 →
        ∑' l : {l : ℤ // l ≤ k}, ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 2 : ℝ) * ((k - l : ℤ) : ℝ)) *
          averagedOscillation zΞ mΞ l u.toFun (cube (latticePt (c - 2) w) j ∩ cube zΞ mΞ) ^ 2) ≤
          Y0 ^ 2)) →
    -- the descent
    (∀ ω, ∀ (f : H1Function (cube y L)) (g₀ : Vec d → Vec d) (𝔡 : ℝ),
      cubeOscillation (cube y L) L f.toFun ≤ 𝔡 →
      IsDivFormWeakSolutionOn (coeffField M.nu L ω) (cube y L) f g₀ →
      (∀ (z : Vec d) (l : ℤ), cube z l ⊆ cube y L → l ≤ L →
        sizeDelta (sigmaBar M) l (cube z l) g₀ ≤
          ENNReal.ofReal (𝔡 * (3 : ℝ) ^ (-((7 / 8 - M.gamma) * ((L - l : ℤ) : ℝ))))) →
      ∀ l ∈ Set.Icc L' (L - 3),
        ENNReal.ofReal (cubeOscillation (cube x l) l f.toFun +
            (sigmaBar M c) ^ (-(1 / 2 : ℝ)) * Real.sqrt M.nu *
              normalizedL2On (cube x l) fun p ↦ vecNorm (f.grad p)) ≤
          Yf ω * ENNReal.ofReal 𝔡) →
    -- part (a)
    (∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d,
      normalizedSize (sigmaBar M) 1 L (cube y L) (twoW M hs.order i ω ξ)
          (twoG M n L m i.1.1 ω ξ) ≤ Y ω * ENNReal.ofReal (vecNorm ξ) ∧
        ∀ (z : Vec d) (l : ℤ), l ≤ L → cube z l ⊆ cube y L →
          sizeDelta (sigmaBar M) l (cube z l) (twoG M n L m i.1.1 ω ξ) ≤
            DD ω * ENNReal.ofReal (vecNorm ξ) *
              ENNReal.ofReal ((3 : ℝ) ^ (-((7 / 8 - M.gamma) * ((L - l : ℤ) : ℝ))))) →
    (∀ᵐ ω ∂M.P.toMeasure, upperBandGradientSup M b L m ω ≠ ⊤) →
    -- the expansions of the factors
    (∀ cV T, IsRoot h Nstar V cV T → IsSpecifiedCutoff n h L c i.1.1 v cV →
      ∀ R : ℝ≥0∞, 1 ≤ R → R ≤ 8 * r →
        let H := TwoRemHas M CX δcnt ε₀ h T V cV s₀ rs Ct p
        H δ 0 R Yn₁ (An * (h : ℝ) ^ 2 * q) ∧ H δ 0 R Yn₂ (An * (h : ℝ) ^ 2 * q) ∧
        H δ 0 R Y₁ A0 ∧ H δ 0 R Y₂ A0 ∧ H δ 0 R Yf Af ∧
        H δ 1 R Y (AA * q) ∧ H δ 1 R DD (AA * q) ∧
        (∀ (z : Vec d) (j : ℤ), z = b ∨ z = y ∨ z = x → c < j → j ≤ m →
          H 3 0 R (fun ω ↦ ENNReal.ofReal (cubeError M (1 / 16) z j c ω))
            (Ae * q * twoRemProfile cH M.gamma c j) ∧
          H 3 0 R (fun ω ↦ ENNReal.ofReal (cubeError M (sf / 8) z j c ω))
            (Ae * q * twoRemProfile (min (sf / 8) cH) M.gamma c j)) ∧
        (R ≤ 2 * r →
          H 0 0 R (fun ω ↦ ENNReal.ofReal
            (1 + matrixOperatorNorm (blockFresh M hs.order i ω))) AT ∧
          H 0 0 R (upperBandGradientSup M b L m) (AΨ * (h : ℝ) ^ 2 * q))) →
    ∃ (K : ℕ) (G W : Fin K → (ℤ → ShellField d) → ℝ≥0∞) (bnd : Fin K → ℝ≥0∞)
      (W₂ : (ℤ → ShellField d) → ℝ≥0∞),
      (K : ℝ) ≤ C * (1 + ((m - c : ℤ) : ℝ)) ^ 2 ∧
      (∀ a, Measurable[sigmaIoc M c m] (G a) ∧
        ∀ q' : ℝ, 1 ≤ q' →
          eLpNorm (G a) (ENNReal.ofReal q') (completedLaw M) ≤
            ENNReal.ofReal (C * Real.sqrt (q' * M.gamma))) ∧
      (∀ a, IsAdmissibleAtV M CX δcnt ε₀ s₀ rs Ct p D aStar hs i v hv (W a) (B (bnd a))) ∧
      ∑ a, bnd a ≤ ENNReal.ofReal (C * q * (h : ℝ) ^ C * M.gamma ^ (-(1 / 64 : ℝ))) ∧
      IsAdmissibleAtV M CX δcnt ε₀ s₀ rs Ct p D aStar hs i v hv W₂
        (B (ENNReal.ofReal (C * q *
            ((1 + ((L - c : ℤ) : ℝ)) * (3 : ℝ) ^ (-(cH * ((L - c : ℤ) : ℝ))) +
              h * Real.sqrt M.gamma) + C * p * M.gamma))) ∧
      ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d,
        ENNReal.ofReal (vecNorm (matVecMul
            (coarseSlope M hs.order i ω - twoLinearSlope M hs.order c i ω) ξ)) ≤
          ENNReal.ofReal (vecNorm ξ) * ((∑ a, G a ω * W a ω) + W₂ ω) := by
  have ha2 : 0 < min (sf / 8) cH := lt_min (div_pos hsf.1 (by norm_num)) hcH
  obtain ⟨KP, γP, hKP, hγP, HP⟩ := exists_twoRem_pointwise d hd hcstar hκ Nstar hsf hsfN
  obtain ⟨Cs, hCs, HS⟩ := exists_twoRem_shellFactor_bound d
  obtain ⟨S1, hS1, hu1, hhi1, hall1⟩ := exists_twoRem_profile_bounds hcH
  obtain ⟨S2, hS2, hu2, -, hall2⟩ := exists_twoRem_profile_bounds ha2
  have hS10 : 0 ≤ S1 := zero_le_one.trans hS1
  have hS20 : 0 ≤ S2 := zero_le_one.trans hS2
  have hCs0 : 0 ≤ Cs := zero_le_one.trans hCs
  have hN0 : (0 : ℝ) ≤ Nstar := Nat.cast_nonneg _
  -- the constants
  obtain ⟨Pm, hPm⟩ : ∃ x, x = S1 + S2 + 1 := ⟨_, rfl⟩
  have hPm0 : 0 ≤ Pm := by linarith only [hS10, hS20, hPm]
  obtain ⟨Cee, hCee⟩ : ∃ x, x = Ae * Pm * (1 + Ae * Pm) := ⟨_, rfl⟩
  have hCee0 : 0 ≤ Cee := hCee ▸ mul_nonneg (mul_nonneg hAe hPm0)
    (add_nonneg zero_le_one (mul_nonneg hAe hPm0))
  obtain ⟨Csh, hCsh⟩ : ∃ x : ℝ, x = AT * (4 * Cee * A0 + (2 * An + AΨ + 1)) := ⟨_, rfl⟩
  have hCsh0 : 0 ≤ Csh := hCsh ▸ mul_nonneg hAT (by
    have := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 4 by norm_num) hCee0) hA0
    linarith only [this, hAn, hAΨ])
  obtain ⟨C1, hC1⟩ : ∃ x : ℝ, x = KP * (1 + Nstar) * Csh := ⟨_, rfl⟩
  have hC10 : 0 ≤ C1 := hC1 ▸ mul_nonneg (mul_nonneg hKP.le (by linarith only [hN0])) hCsh0
  obtain ⟨CE1, hCE1⟩ : ∃ x : ℝ, x = 2 * AT * Ae * A0 := ⟨_, rfl⟩
  have hCE10 : 0 ≤ CE1 := hCE1 ▸ mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hAT) hAe) hA0
  obtain ⟨CE3, hCE3⟩ : ∃ x : ℝ, x = 2 * Ae * Af * AA + Ae * (1 + Ae * Pm) * AA := ⟨_, rfl⟩
  have hCE30 : 0 ≤ CE3 := hCE3 ▸ add_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hAe) hAf) hAA)
    (mul_nonneg (mul_nonneg hAe (add_nonneg zero_le_one (mul_nonneg hAe hPm0))) hAA)
  obtain ⟨T1, hT1⟩ : ∃ x : ℝ, x = 3 * (1 + (Nstar : ℝ)) ^ 2 * C1 := ⟨_, rfl⟩
  have hT10 : 0 ≤ T1 := hT1 ▸ mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hC10
  obtain ⟨T2, hT2⟩ : ∃ x : ℝ, x = KP * (2 * CE1 * (S1 + Nstar)) := ⟨_, rfl⟩
  have hT20 : 0 ≤ T2 := hT2 ▸ mul_nonneg hKP.le
    (mul_nonneg (mul_nonneg zero_le_two hCE10) (add_nonneg hS10 hN0))
  obtain ⟨T3, hT3⟩ : ∃ x : ℝ, x = KP * (CE3 * (S1 + S2 + 2 * Nstar)) + 2 * AA := ⟨_, rfl⟩
  have hT30 : 0 ≤ T3 := hT3 ▸ add_nonneg (mul_nonneg hKP.le (mul_nonneg hCE30
    (by linarith only [hS10, hS20, hN0]))) (mul_nonneg zero_le_two hAA)
  obtain ⟨C, hC⟩ : ∃ x : ℝ, x = 5 + Cs + T1 + T2 + T3 := ⟨_, rfl⟩
  have hC5 : 5 ≤ C := by linarith only [hCs0, hT10, hT20, hT30, hC]
  have hC0 : 0 ≤ C := by linarith only [hC5]
  have hCCs : Cs ≤ C := by linarith only [hT10, hT20, hT30, hC]
  have hCT1 : T1 ≤ C := by linarith only [hCs0, hT20, hT30, hC]
  have hCT2 : T2 ≤ C := by linarith only [hCs0, hT10, hT30, hC]
  have hCT3 : T3 ≤ C := by linarith only [hCs0, hT10, hT20, hC]
  refine ⟨C, γP, by linarith only [hC5], hγP, ?_⟩
  intro M hM hγ h hh hh6 p hp hroom CX δcnt ε₀ s₀ rs Ct D δ aStar hD ha qs Ms hr1 n J0 h3 L' L m
    hs i v hv c b y x V r q inOrders B Yn₁ Y₁ Yn₂ Y₂ Yf Y DD h1 h2 hwin hdesc hA hΨ hat
  have hγ0 : 0 < M.gamma := M.shellPrefix.gamma_pos
  have hγ1 : M.gamma ≤ 1 := hγ.trans (hγP.2.trans (by norm_num))
  have hp1 : 1 ≤ p := one_le_two.trans hp
  have hp0 : 0 ≤ p := zero_le_one.trans hp1
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have hh0 : (0 : ℝ) ≤ h := zero_le_one.trans hh1
  have hpγ0 : 0 ≤ p * M.gamma := mul_nonneg hp0 hγ0.le
  have hpγ1 : p * M.gamma ≤ 1 :=
    (le_mul_of_one_le_right hpγ0 (one_le_pow₀ hh1)).trans hroom
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq1 : q ≤ 1 := Real.sqrt_le_one.2 hpγ1
  have hqq : q * q = p * M.gamma := Real.mul_self_sqrt hpγ0
  have hγq : M.gamma ≤ q := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hγ1.trans hp1) hγ0.le
  have hsγq : Real.sqrt M.gamma ≤ q :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_left hγ0.le hp1)
  have hhsγ : (h : ℝ) * Real.sqrt M.gamma ≤ 1 := by
    have hsq : ((h : ℝ) * Real.sqrt M.gamma) ^ 2 ≤ 1 := by
      rw [mul_pow, Real.sq_sqrt hγ0.le]
      refine le_trans ?_ hroom
      rw [mul_comm]
      exact mul_le_mul (le_mul_of_one_le_left hγ0.le hp1) (pow_le_pow_right₀ hh1 (by norm_num))
        (sq_nonneg _) hpγ0
    exact (pow_le_one_iff_of_nonneg (mul_nonneg hh0 (Real.sqrt_nonneg _)) two_ne_zero).1 hsq
  have hsc' := hs
  obtain ⟨-, hLm, -, -, hLL, -, -, -, hmc⟩ := hsc'
  have hcL' : c ≤ L' := sub_le_self _ (Int.natCast_nonneg _)
  have hL6 : L' + 6 ≤ L := by omega
  have hcL5 : c ≤ L - 5 := by omega
  have hmc' : m - c ≤ (Nstar : ℤ) * h := hmc
  have hr8 : r ≠ ⊤ := ENNReal.ofReal_ne_top
  have ho1 : r ≤ 8 * r := le_mul_of_one_le_left' (by norm_num)
  have ho2 : 2 * r ≤ 8 * r := mul_le_mul' (by norm_num) le_rfl
  have ho4 : 2 * (2 * r) ≤ 8 * r := by
    rw [← mul_assoc]
    exact mul_le_mul' (by norm_num) le_rfl
  have ho8 : 2 * (2 * (2 * r)) ≤ 8 * r := by
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul' (by norm_num) le_rfl
  have hone2 : 1 ≤ 2 * r := hr1.trans (le_mul_of_one_le_left' one_le_two)
  have hone4 : 1 ≤ 2 * (2 * r) := hone2.trans (le_mul_of_one_le_left' one_le_two)
  have hone8 : 1 ≤ 2 * (2 * (2 * r)) := hone4.trans (le_mul_of_one_le_left' one_le_two)
  have hspec : ∀ cV : ℤ, IsSpecifiedCutoff n h L c i.1.1 v cV ∨ aStar = 0 →
      IsSpecifiedCutoff n h L c i.1.1 v cV := fun cV h ↦ h.resolve_right (by omega)
  -- the index set of the chain cubes and of the pairs
  let I := ((↑(Finset.Ioc (L - 5) m) : Type) ⊕ (↑(Finset.Ioc (L - 5) L) : Type)) ⊕
    (↑(Finset.Ioc L' (L - 5)) : Type)
  let scale : I → ℤ := Sum.elim (Sum.elim Subtype.val Subtype.val) Subtype.val
  let centre : I → Vec d := Sum.elim (Sum.elim
    (fun j ↦ parentChainCentre b x m j.1) (fun j ↦ parentChainCentre y x L j.1)) (fun _ ↦ x)
  have hsm : ∀ a : I, c < scale a ∧ scale a ≤ m := by
    rintro ((⟨j, hj⟩ | ⟨j, hj⟩) | ⟨j, hj⟩) <;> rw [Finset.mem_Ioc] at hj <;>
      change c < j ∧ j ≤ m <;> omega
  have hcen : ∀ a : I, centre a = b ∨ centre a = y ∨ centre a = x := by
    rintro ((j | j) | j)
    · change parentChainCentre b x m j.1 = b ∨ parentChainCentre b x m j.1 = y ∨
        parentChainCentre b x m j.1 = x
      unfold parentChainCentre
      split_ifs
      exacts [Or.inl rfl, Or.inr (Or.inr rfl)]
    · change parentChainCentre y x L j.1 = b ∨ parentChainCentre y x L j.1 = y ∨
        parentChainCentre y x L j.1 = x
      unfold parentChainCentre
      split_ifs
      exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
    · exact Or.inr (Or.inr rfl)
  let A := I × (↑(Finset.Ioc c m) : Type)
  let g : I → ℤ → ℝ := fun a k ↦ 1 + ((scale a - k).toNat : ℝ)
  let G : A → (ℤ → ShellField d) → ℝ≥0∞ := fun z ω ↦
    ENNReal.ofReal (Real.sqrt M.gamma * (g z.1 z.2.1) ^ (-(1 / 2 : ℝ))) *
      shellSize M.gamma z.2.1 (cube (centre z.1) (scale z.1) + Set.univ.pi fun _ : Fin d ↦
        Set.Ioo (-(3 : ℝ) ^ (z.2.1 + 1)) ((3 : ℝ) ^ (z.2.1 + 1))) (ω z.2.1)
  let Tf : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦
    ENNReal.ofReal (1 + matrixOperatorNorm (blockFresh M hs.order i ω))
  let es : I → (ℤ → ShellField d) → ℝ≥0∞ := fun a ω ↦
    ENNReal.ofReal (cubeError M (sf / 8) (centre a) (scale a) c ω)
  let e16 : I → (ℤ → ShellField d) → ℝ≥0∞ := fun a ω ↦
    ENNReal.ofReal (cubeError M (1 / 16) (centre a) (scale a) c ω)
  let Λ := (3 / M.gamma) ^ (1 / 128 : ℝ)
  let P : I → (ℤ → ShellField d) → ℝ≥0∞ := fun a ω ↦
    Tf ω * (ENNReal.ofReal Λ * ((es a ω * (1 + es a ω)) * (Y₁ ω + Y₂ ω)) +
      (Yn₁ ω + Yn₂ ω + upperBandGradientSup M b L m ω +
        ENNReal.ofReal (M.gamma * (h : ℝ) ^ 2)))
  let E : I → (ℤ → ShellField d) → ℝ≥0∞ := Sum.elim
    (fun a ω ↦ Tf ω * (e16 (Sum.inl a) ω * (Y₁ ω + Y₂ ω)))
    (fun a ω ↦ e16 (Sum.inr a) ω * (Yf ω * (Y ω + DD ω)) +
      es (Sum.inr a) ω * (1 + es (Sum.inr a) ω) * DD ω)
  let W : A → (ℤ → ShellField d) → ℝ≥0∞ := fun z ω ↦
    ENNReal.ofReal KP * (ENNReal.ofReal ((g z.1 z.2.1) ^ (1 / 2 : ℝ)) * P z.1 ω)
  let W₂ : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦
    ENNReal.ofReal KP * (∑ a, E a ω) + ENNReal.ofReal (Real.sqrt M.gamma) * (Y ω + DD ω)
  -- the scalar bounds
  obtain ⟨ν, hν⟩ : ∃ x : ℝ, x = M.gamma ^ (-(1 / 128 : ℝ)) := ⟨_, rfl⟩
  have hν0 : 0 ≤ ν := hν ▸ Real.rpow_nonneg hγ0.le _
  have hν1 : 1 ≤ ν := hν ▸ Real.one_le_rpow_of_pos_of_le_one_of_nonpos hγ0 hγ1 (by norm_num)
  have hΛ0 : 0 ≤ Λ := Real.rpow_nonneg (div_nonneg zero_le_three hγ0.le) _
  have hΛν : Λ ≤ 2 * ν := by
    change (3 / M.gamma) ^ (1 / 128 : ℝ) ≤ 2 * ν
    rw [hν, Real.div_rpow zero_le_three hγ0.le, Real.rpow_neg hγ0.le, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 (Real.rpow_nonneg hγ0.le _))
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
      (show (1 / 128 : ℝ) ≤ 1 / 2 by norm_num)).trans ?_
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.2 ⟨zero_le_two, by norm_num⟩
  obtain ⟨be, hbe⟩ : ∃ x : ℝ, x = Ae * q * Pm := ⟨_, rfl⟩
  have hbe0 : 0 ≤ be := hbe ▸ mul_nonneg (mul_nonneg hAe hq0) hPm0
  obtain ⟨bsh, hbsh⟩ : ∃ x : ℝ, x = AT * (Λ * ((be * (1 + be)) * (A0 + A0)) +
    (An * (h : ℝ) ^ 2 * q + An * (h : ℝ) ^ 2 * q + AΨ * (h : ℝ) ^ 2 * q +
      M.gamma * (h : ℝ) ^ 2)) := ⟨_, rfl⟩
  have hn0 : 0 ≤ An * (h : ℝ) ^ 2 * q := mul_nonneg (mul_nonneg hAn (sq_nonneg _)) hq0
  have hΨ0 : 0 ≤ AΨ * (h : ℝ) ^ 2 * q := mul_nonneg (mul_nonneg hAΨ (sq_nonneg _)) hq0
  have hw0 : 0 ≤ M.gamma * (h : ℝ) ^ 2 := mul_nonneg hγ0.le (sq_nonneg _)
  have hbsh0 : 0 ≤ bsh := hbsh ▸ mul_nonneg hAT (add_nonneg (mul_nonneg hΛ0 (mul_nonneg
    (mul_nonneg hbe0 (add_nonneg zero_le_one hbe0)) (add_nonneg hA0 hA0)))
    (add_nonneg (add_nonneg (add_nonneg hn0 hn0) hΨ0) hw0))
  have hbshle : bsh ≤ Csh * ν * (h : ℝ) ^ 2 * q := by
    rw [hbsh, hbe, hCsh, hCee]
    exact twoRem_budget_shell hAe hPm0 hA0 hAn hAΨ hAT hq0 hq1 hγq hh1 hν1 hΛν
  obtain ⟨bY, hbY⟩ : ∃ x : ℝ, x = C1 * (h : ℝ) ^ 3 * ν * q := ⟨_, rfl⟩
  have hbY0 : 0 ≤ bY :=
    hbY ▸ mul_nonneg (mul_nonneg (mul_nonneg hC10 (pow_nonneg hh0 _)) hν0) hq0
  have hg1 : ∀ (a : I) (k : ℤ), 1 ≤ g a k := fun a k ↦
    le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hgh : ∀ (a : I) (k : ℤ), c < k → g a k ≤ (1 + Nstar) * h := by
    intro a k hk
    have hnat : (scale a - k).toNat ≤ Nstar * h := by
      have h1 := (hsm a).2
      have h2 : scale a - k ≤ (Nstar : ℤ) * h := by omega
      exact_mod_cast Int.toNat_le.2 (by exact_mod_cast h2)
    have : ((scale a - k).toNat : ℝ) ≤ (Nstar : ℝ) * h := by exact_mod_cast hnat
    rw [add_mul, one_mul]
    exact add_le_add hh1 this
  -- the expansions of the family
  have hfam : ∀ z : A,
      IsAdmissibleAtV M CX δcnt ε₀ s₀ rs Ct p D aStar hs i v hv (W z) (B (ENNReal.ofReal bY)) := by
    intro z cV T hroot hsp
    have H := fun R h1 h2 ↦ hat cV T hroot (hspec cV hsp) R h1 h2
    have hs0 := hsm z.1
    have herr := ((H _ hone8 ho8).2.2.2.2.2.2.2.1 _ _ (hcen z.1) hs0.1 hs0.2).2
    have hprof : Ae * q * twoRemProfile (min (sf / 8) cH) M.gamma c (scale z.1) ≤ be := by
      rw [hbe]
      refine mul_le_mul_of_nonneg_left ((hu2 _ _ _ hγ1 hs0.1).trans ?_) (mul_nonneg hAe hq0)
      linarith only [hS10, hPm]
    have herr' := herr.mono (le_refl 3) (le_refl 0) le_rfl hprof
    have HT := ((H _ hone2 ho2).2.2.2.2.2.2.2.2 le_rfl)
    have Hsh := twoRem_has_shell (δ := δ) hr1 hr8 hAT hbe0 hA0 hn0 hΨ0 hΛ0 hw0 HT.1 herr'
      (H _ hone4 ho4).2.2.1 (H _ hone4 ho4).2.2.2.1 (H _ hone2 ho2).1 (H _ hone2 ho2).2.1 HT.2
    have Hfull := (Hsh.const_mul (x := (g z.1 z.2.1) ^ (1 / 2 : ℝ))
      (Real.rpow_nonneg (zero_le_one.trans (hg1 _ _)) _)).const_mul hKP.le
    have hk := (Finset.mem_Ioc.1 z.2.2).1
    have hbound : KP * ((g z.1 z.2.1) ^ (1 / 2 : ℝ) * bsh) ≤ bY := by
      have hgr : (g z.1 z.2.1) ^ (1 / 2 : ℝ) ≤ (1 + Nstar) * h := by
        refine le_trans ?_ (hgh z.1 _ hk)
        refine (Real.rpow_le_rpow_of_exponent_le (hg1 _ _)
          (show (1 / 2 : ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)
      have h1 := mul_le_mul hgr hbshle hbsh0 (mul_nonneg (by linarith only [hN0]) hh0)
      exact (mul_le_mul_of_nonneg_left h1 hKP.le).trans_eq (by rw [hbY, hC1]; ring)
    rw [hbsh] at hbound
    have Had := (Hfull.mono le_rfl le_rfl le_rfl hbound).isAdmissible (q₀ := inOrders)
      (D' := D) (a' := aStar) hD (by omega) (fun o ho ↦ ho.2)
    convert Had using 2
  -- the expansion of `W₂`
  let π1 : I → ℝ := fun a ↦ twoRemProfile cH M.gamma c (scale a)
  let π2 : I → ℝ := fun a ↦ twoRemProfile (min (sf / 8) cH) M.gamma c (scale a)
  let bE : I → ℝ := Sum.elim (fun a ↦ CE1 * q * π1 (Sum.inl a))
    (fun a ↦ CE3 * (q * q) * (π1 (Sum.inr a) + π2 (Sum.inr a)))
  have hπ10 : ∀ a, 0 ≤ π1 a := fun a ↦ twoRemProfile_nonneg (hsm a).1.le
  have hπ20 : ∀ a, 0 ≤ π2 a := fun a ↦ twoRemProfile_nonneg (hsm a).1.le
  have hbE0 : ∀ a, 0 ≤ bE a := by
    rintro (a | a)
    · exact mul_nonneg (mul_nonneg hCE10 hq0) (hπ10 _)
    · exact mul_nonneg (mul_nonneg hCE30 (mul_nonneg hq0 hq0)) (add_nonneg (hπ10 _) (hπ20 _))
  obtain ⟨bW₂, hbW₂⟩ : ∃ x : ℝ,
    x = KP * (∑ a, bE a) + Real.sqrt M.gamma * (AA * q + AA * q) := ⟨_, rfl⟩
  have hAq : 0 ≤ AA * q := mul_nonneg hAA hq0
  have hrest : IsAdmissibleAtV M CX δcnt ε₀ s₀ rs Ct p D aStar hs i v hv W₂
      (B (ENNReal.ofReal bW₂)) := by
    intro cV T hroot hsp
    have H := fun R h1 h2 ↦ hat cV T hroot (hspec cV hsp) R h1 h2
    have HE : ∀ a : I, TwoRemHas M CX δcnt ε₀ h T V cV s₀ rs Ct p (2 * δ + 6) 1 r (E a)
        (bE a) := by
      intro a
      have hs0 := hsm a
      have herr := fun R h1 h2 ↦ (H R h1 h2).2.2.2.2.2.2.2.1 _ _ (hcen a) hs0.1 hs0.2
      have hb1 : 0 ≤ Ae * q * π1 a := mul_nonneg (mul_nonneg hAe hq0) (hπ10 a)
      have hb2 : 0 ≤ Ae * q * π2 a := mul_nonneg (mul_nonneg hAe hq0) (hπ20 a)
      rcases a with a | a
      · have HT := ((H _ hone2 ho2).2.2.2.2.2.2.2.2 le_rfl).1
        have Hu := twoRem_has_upper (δ := δ) hr1 hr8 hAT hb1 hA0 HT (herr _ hone4 ho4).1
          (H _ hone4 ho4).2.2.1 (H _ hone4 ho4).2.2.2.1
        refine Hu.mono le_rfl le_rfl le_rfl (le_of_eq ?_)
        change AT * (Ae * q * π1 (Sum.inl a) * (A0 + A0)) = CE1 * q * π1 (Sum.inl a)
        rw [hCE1]
        ring
      · have Hdc := twoRem_has_descent (δ := δ) hr1 hr8 hb1 hb2 hAf hAq (herr _ hone2 ho2).1
          (herr _ hone4 ho4).2 (H _ hone4 ho4).2.2.2.2.1 (H _ hone4 ho4).2.2.2.2.2.1
          (H _ hone4 ho4).2.2.2.2.2.2.1
        refine Hdc.mono le_rfl le_rfl le_rfl ?_
        have hπ2m : π2 (Sum.inr a) ≤ Pm := (hu2 _ _ _ hγ1 (hsm _).1).trans
          (by linarith only [hS10, hPm])
        change Ae * q * π1 (Sum.inr a) * (Af * (AA * q + AA * q)) +
            Ae * q * π2 (Sum.inr a) * (1 + Ae * q * π2 (Sum.inr a)) * (AA * q) ≤
          CE3 * (q * q) * (π1 (Sum.inr a) + π2 (Sum.inr a))
        rw [hCE3]
        exact twoRem_budget_descent hAe hAf hAA hPm0 hq0 hq1 (hπ10 _) (hπ20 _) hπ2m
    have Hsum := TwoRemHas.sum (R := r) (Finset.univ : Finset I) (W := E) (c := bE)
      (zero_lt_one.trans_le hr1).ne' (fun a _ ↦ HE a) (fun a _ ↦ hbE0 a)
    have HY := (H r hr1 ho1).2.2.2.2.2.1
    have HD := (H r hr1 ho1).2.2.2.2.2.2.1
    have Hex := ((HY.add HD hAq hAq).const_mul (Real.sqrt_nonneg M.gamma)).mono
      (show δ ≤ 2 * δ + 6 by omega) (le_refl 1) le_rfl le_rfl
    have Hall := (Hsum.const_mul hKP.le).add Hex
      (mul_nonneg hKP.le (Finset.sum_nonneg fun a _ ↦ hbE0 a))
      (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg hAq hAq))
    rw [← hbW₂] at Hall
    have Had := Hall.isAdmissible (q₀ := inOrders) (D' := D) (a' := aStar) hD (by omega)
      (fun o ho ↦ ho.2)
    convert Had using 2
  -- the budget of `W₂`
  have hbudget : bW₂ ≤ C * q *
      ((1 + ((L - c : ℤ) : ℝ)) * (3 : ℝ) ^ (-(cH * ((L - c : ℤ) : ℝ))) +
        h * Real.sqrt M.gamma) + C * p * M.gamma := by
    have hsum : ∑ a, bE a = ((∑ j ∈ Finset.Ioc (L - 5) m,
          CE1 * q * twoRemProfile cH M.gamma c j) +
        ∑ j ∈ Finset.Ioc (L - 5) L, CE1 * q * twoRemProfile cH M.gamma c j) +
        ∑ j ∈ Finset.Ioc L' (L - 5), CE3 * (q * q) *
          (twoRemProfile cH M.gamma c j + twoRemProfile (min (sf / 8) cH) M.gamma c j) := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_ ?_) ?_
      · exact Finset.sum_coe_sort (Finset.Ioc (L - 5) m)
          (fun j ↦ CE1 * q * twoRemProfile cH M.gamma c j)
      · exact Finset.sum_coe_sort (Finset.Ioc (L - 5) L)
          (fun j ↦ CE1 * q * twoRemProfile cH M.gamma c j)
      · exact Finset.sum_coe_sort (Finset.Ioc L' (L - 5)) (fun j ↦ CE3 * (q * q) *
          (twoRemProfile cH M.gamma c j + twoRemProfile (min (sf / 8) cH) M.gamma c j))
    have h1 := twoRem_budget_rest (KP := KP) (AA := AA) hKP.le hCE10 hCE30 hAA hS10 hq0 hsγq
      hhsγ hcL' hcL5 hLm.le (hhi1 M.gamma c L m h Nstar hcL5 hmc')
      (hall1 M.gamma c m h Nstar hmc') (hall2 M.gamma c m h Nstar hmc')
    rw [← hsum, ← hbW₂, ← hT2, ← hT3] at h1
    have hprof0 : 0 ≤ (1 + ((L - c : ℤ) : ℝ)) * (3 : ℝ) ^ (-(cH * ((L - c : ℤ) : ℝ))) := by
      have : (0 : ℝ) ≤ ((L - c : ℤ) : ℝ) := by exact_mod_cast (show 0 ≤ L - c by omega)
      exact mul_nonneg (by linarith only [this]) (Real.rpow_nonneg zero_le_three _)
    have h2 := mul_le_mul_of_nonneg_right hCT2 (mul_nonneg hq0 (add_nonneg hprof0
      (mul_nonneg hh0 (Real.sqrt_nonneg M.gamma))))
    have h3 : T3 * (q * q) ≤ C * (q * q) :=
      mul_le_mul_of_nonneg_right hCT3 (mul_nonneg hq0 hq0)
    refine (h1.trans (add_le_add h2 h3)).trans_eq ?_
    rw [hqq]
    ring
  -- the number of pairs
  have hcard : (Fintype.card A : ℝ) ≤ 3 * (1 + ((m - c : ℤ) : ℝ)) ^ 2 := by
    have hnat : Fintype.card A ≤ 3 * (1 + (m - c).toNat) ^ 2 := by
      refine le_of_eq_of_le ?_ (twoRem_shellPair_card_le c L' L m hcL' hL6 hLm.le)
      rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_sum, Fintype.card_coe,
        Fintype.card_coe, Fintype.card_coe, Fintype.card_coe]
    have hcast : (((m - c).toNat : ℕ) : ℝ) = ((m - c : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ m - c by omega)
    rw [← hcast]
    exact_mod_cast hnat
  have hmcN : 1 + ((m - c : ℤ) : ℝ) ≤ (1 + Nstar) * h := by
    have : ((m - c : ℤ) : ℝ) ≤ (Nstar : ℝ) * h := by exact_mod_cast hmc'
    rw [add_mul, one_mul]
    exact add_le_add hh1 this
  have hmc0 : (0 : ℝ) ≤ 1 + ((m - c : ℤ) : ℝ) := by
    have : (0 : ℝ) ≤ ((m - c : ℤ) : ℝ) := by exact_mod_cast (show 0 ≤ m - c by omega)
    linarith only [this]
  let eq := Fintype.equivFin A
  refine ⟨Fintype.card A, fun a ↦ G (eq.symm a), fun a ↦ W (eq.symm a),
    fun _ ↦ ENNReal.ofReal bY, W₂, ?_, fun a ↦ ?_, fun a ↦ hfam _, ?_, ?_, ?_⟩
  · exact hcard.trans (mul_le_mul_of_nonneg_right (by linarith only [hC5]) (sq_nonneg _))
  · let z := eq.symm a
    have hk := Finset.mem_Ioc.1 z.2.2
    obtain ⟨hm, hn⟩ := HS M (centre z.1) c m (scale z.1) z.2.1 hk.1 hk.2
    refine ⟨hm, fun q' hq' ↦ (hn q' hq').trans (ENNReal.ofReal_le_ofReal ?_)⟩
    exact mul_le_mul_of_nonneg_right hCCs (Real.sqrt_nonneg _)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hbY, hν]
    exact twoRem_budget_count hC10 (show 1 ≤ h by omega) hC5 (hT1 ▸ hCT1) hq0 hγ0 hγ1 hmc0
      hcard hmcN
  · intro cV T hroot hsp
    obtain ⟨hm, ι, hι, Ex, h₁, h₂, h₃⟩ := hrest cV T hroot hsp
    refine ⟨hm, ι, hι, Ex, h₁, h₂, fun o ↦ (h₃ o).trans ?_⟩
    change (if inOrders o then ENNReal.ofReal bW₂ else ⊤) ≤ if inOrders o then _ else ⊤
    split_ifs
    exacts [ENNReal.ofReal_le_ofReal hbudget, le_rfl]
  · filter_upwards [hA, hΨ, Cutoff.ae_lowerTailGood M] with ω hAω hΨω hω
    intro ξ
    let S := coarseSlope M hs.order i ω - twoLinearSlope M hs.order c i ω
    obtain ⟨e, he, hξ⟩ := twoRem_exists_unit ξ
    have hsmul : vecNorm (matVecMul S ξ) = vecNorm ξ * vecNorm (matVecMul S e) := by
      conv_lhs => rw [hξ]
      rw [show matVecMul S (vecNorm ξ • e) = vecNorm ξ • matVecMul S e from
        Matrix.mulVec_smul _ _ _, twoRem_vecNorm_smul, abs_of_nonneg (vecNorm_nonneg _)]
    change ENNReal.ofReal (vecNorm (matVecMul S ξ)) ≤ _
    rw [hsmul, ENNReal.ofReal_mul (vecNorm_nonneg _)]
    refine mul_le_mul' le_rfl ?_
    by_cases hZ : Y ω + DD ω = ⊤
    · have : W₂ ω = ⊤ := by
        change _ + ENNReal.ofReal (Real.sqrt M.gamma) * (Y ω + DD ω) = ⊤
        rw [hZ, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 hγ0)).ne']
        exact add_top _
      rw [this, add_top]
      exact le_top
    have key := HP M hM hγ h hh n J0 h3 L' L m hs i ω hω hΨω (Yn₁ ω) (Y₁ ω) (Yn₂ ω) (Y₂ ω)
      (Yf ω) (Y ω) (DD ω) hZ (h1 ω) (h2 ω) (hwin ω) (hdesc ω) hAω e he
    refine key.trans ?_
    rw [mul_add]
    have hEsum : ∀ F : I → ℝ≥0∞, (∀ a, F a = E a ω) →
        ENNReal.ofReal KP * ∑ a, F a ≤ W₂ ω := fun F hF ↦ by
      rw [Finset.sum_congr rfl fun a _ ↦ hF a]
      exact le_self_add
    refine add_le_add (le_of_eq ?_) (hEsum _ fun a ↦ by rcases a with a | a <;> rfl)
    rw [Equiv.sum_comp eq.symm (fun z ↦ G z ω * W z ω), Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_coe_sort (Finset.Ioc c m)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change ENNReal.ofReal KP * (G (a, k) ω * (ENNReal.ofReal ((g a k.1) ^ (1 / 2 : ℝ)) * P a ω)) =
      G (a, k) ω * (ENNReal.ofReal KP * (ENNReal.ofReal ((g a k.1) ^ (1 / 2 : ℝ)) * P a ω))
    ring

end AnomalousScaling.TwoLevel
