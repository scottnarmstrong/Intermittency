module

public import AnomalousScaling.TwoLevel.Defs.LinearSlope
public import AnomalousScaling.TwoLevel.Defs.Solutions
public import AnomalousScaling.TwoLevel.Defs.Config
public import AnomalousScaling.TwoLevel.Defs.Error
public import AnomalousScaling.TwoLevel.Defs.Box
public import AnomalousScaling.TwoLevel.Defs.Partition
public import AnomalousScaling.TwoLevel.B4.Psi
public import AnomalousScaling.TwoLevel.A1.ChainMajorant
public import AnomalousScaling.Root.Defs.Shell
public import AnomalousScaling.Prelim.Defs.Size
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.Section4.Support.NormalizedL2
public import Algsuperdiff.Section4.Support.AffineExcess
import AnomalousScaling.TwoLevel.B4.AssemblyBasics
import AnomalousScaling.TwoLevel.B4.AssemblyAlgebra
import AnomalousScaling.TwoLevel.B4.AssemblyParent
import AnomalousScaling.TwoLevel.B4.AssemblyDescent
import AnomalousScaling.TwoLevel.B4.RemainderSum
import AnomalousScaling.TwoLevel.B4.Geometry
import AnomalousScaling.TwoLevel.B4.PsiOscillation
import AnomalousScaling.TwoLevel.B4.Diffusivity
import AnomalousScaling.TwoLevel.B4.ErrorExpansion
import AnomalousScaling.TwoLevel.C.Remainders
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import AnomalousScaling.TwoLevel.B12.ConfigDipoles
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.LocalStability.Exact.Adjoint

/-!
# The pointwise bound for the remainder of the slope

AZ proof of Theorem `t.two.level`(b), Step 4 (`sections/09-two-levels.tex:552-564`): at a fixed
realization, the estimates of Lemmas `l.two.window` and `l.two.descent` and of part (a) turn
`(e.two.rem)` into `|Σ^rem e| ≤ C(∑_{Q,k} G_{Q,k} Y_{Q,k} + ∑_Q E_Q)` for unit vectors `e`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open DivergenceFormProcess.Form
open AnomalousScaling.Root AnomalousScaling.FirstOrder
open scoped ENNReal Pointwise

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} [NeZero d]

/-- The pointwise remainder bound of Step 4. `Yn₁, Y₁` and `Yn₂, Y₂` are the window variables of
the parent and of the child, `Yf` is the descent variable and `Y`, `DD` are `Y₁`, `𝔇` of part
(a). -/
theorem exists_twoRem_pointwise (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : 0 < cstar) (hκ : κ ∈ Set.Ioo (2 / 3 : ℝ) 1) (Nstar : ℕ) {s : ℝ}
    (hs : s ∈ Set.Ioc (0 : ℝ) (1 / 128)) (hsN : s * Nstar ≤ 1 / 128) :
    ∃ K γ₀ : ℝ, 0 < K ∧ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256) ∧
    ∀ M : ABKModel d, IsShellModel M M.gamma cstar → M.gamma ≤ γ₀ →
    ∀ h : ℕ, (h : ℤ) = blockLength κ M.gamma →
    ∀ (n : ℤ) (J0 h3 : ℕ) (L' L m : ℤ) (hsc : IsTwoScales n h J0 Nstar h3 L' L m)
      (i : pairIndex d n L' L m) (ω : ℤ → ShellField d), Cutoff.LowerTailGood ω →
    let c := L' - h3
    let b := latticePt n (0 : Fin d → ℤ)
    let y := latticePt n i.1.1
    let x := latticePt n i.1.2
    upperBandGradientSup M b L m ω ≠ ⊤ →
    ∀ Yn₁ Y₁ Yn₂ Y₂ Yf Y DD : ℝ≥0∞, Y + DD ≠ ⊤ → 1 + Yn₁ ≤ Y₁ → 1 + Yn₂ ≤ Y₂ →
    -- the window estimates on the parent and on the child
    (∀ (zΞ : Vec d) (mΞ : ℤ) (Yn Y0 : ℝ≥0∞),
      (zΞ = b ∧ mΞ = m ∧ Yn = Yn₁ ∧ Y0 = Y₁) ∨ (zΞ = y ∧ mΞ = L ∧ Yn = Yn₂ ∧ Y0 = Y₂) →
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
    (∀ (f : H1Function (cube y L)) (g₀ : Vec d → Vec d) (𝔡 : ℝ),
      cubeOscillation (cube y L) L f.toFun ≤ 𝔡 →
      IsDivFormWeakSolutionOn (coeffField M.nu L ω) (cube y L) f g₀ →
      (∀ (z : Vec d) (l : ℤ), cube z l ⊆ cube y L → l ≤ L →
        sizeDelta (sigmaBar M) l (cube z l) g₀ ≤
          ENNReal.ofReal (𝔡 * (3 : ℝ) ^ (-((7 / 8 - M.gamma) * ((L - l : ℤ) : ℝ))))) →
      ∀ l ∈ Set.Icc L' (L - 3),
        ENNReal.ofReal (cubeOscillation (cube x l) l f.toFun +
            (sigmaBar M c) ^ (-(1 / 2 : ℝ)) * Real.sqrt M.nu *
              normalizedL2On (cube x l) fun p ↦ vecNorm (f.grad p)) ≤
          Yf * ENNReal.ofReal 𝔡) →
    -- part (a)
    (∀ ξ : Vec d,
      normalizedSize (sigmaBar M) 1 L (cube y L) (twoW M hsc.order i ω ξ)
          (twoG M n L m i.1.1 ω ξ) ≤ Y * ENNReal.ofReal (vecNorm ξ) ∧
        ∀ (z : Vec d) (l : ℤ), l ≤ L → cube z l ⊆ cube y L →
          sizeDelta (sigmaBar M) l (cube z l) (twoG M n L m i.1.1 ω ξ) ≤
            DD * ENNReal.ofReal (vecNorm ξ) *
              ENNReal.ofReal ((3 : ℝ) ^ (-((7 / 8 - M.gamma) * ((L - l : ℤ) : ℝ))))) →
    ∀ e : Vec d, vecNorm e = 1 →
      let I := ((↑(Finset.Ioc (L - 5) m) : Type) ⊕ (↑(Finset.Ioc (L - 5) L) : Type)) ⊕
        (↑(Finset.Ioc L' (L - 5)) : Type)
      let scale : I → ℤ := Sum.elim (Sum.elim Subtype.val Subtype.val) Subtype.val
      let centre : I → Vec d := Sum.elim (Sum.elim
        (fun j ↦ parentChainCentre b x m j.1) (fun j ↦ parentChainCentre y x L j.1)) (fun _ ↦ x)
      let S (a : I) (k : ℤ) := cube (centre a) (scale a) + Set.univ.pi fun _ : Fin d ↦
        Set.Ioo (-(3 : ℝ) ^ (k + 1)) ((3 : ℝ) ^ (k + 1))
      let g (a : I) (k : ℤ) := (1 : ℝ) + ((scale a - k).toNat : ℝ)
      let G (a : I) (k : ℤ) :=
        ENNReal.ofReal (Real.sqrt M.gamma * (g a k) ^ (-(1 / 2 : ℝ))) *
          shellSize M.gamma k (S a k) (ω k)
      let T := ENNReal.ofReal (1 + matrixOperatorNorm (blockFresh M hsc.order i ω))
      let es (a : I) := ENNReal.ofReal (cubeError M (s / 8) (centre a) (scale a) c ω)
      let e16 (a : I) := ENNReal.ofReal (cubeError M (1 / 16) (centre a) (scale a) c ω)
      let P (a : I) := T * (ENNReal.ofReal ((3 / M.gamma) ^ (1 / 128 : ℝ)) *
          ((es a * (1 + es a)) * (Y₁ + Y₂)) +
        (Yn₁ + Yn₂ + upperBandGradientSup M b L m ω + ENNReal.ofReal (M.gamma * (h : ℝ) ^ 2)))
      let E : I → ℝ≥0∞ := Sum.elim
        (fun a ↦ T * (e16 (Sum.inl a) * (Y₁ + Y₂)))
        (fun a ↦ e16 (Sum.inr a) * (Yf * (Y + DD)) + es (Sum.inr a) * (1 + es (Sum.inr a)) * DD)
      ENNReal.ofReal (vecNorm (matVecMul
          (coarseSlope M hsc.order i ω - twoLinearSlope M hsc.order c i ω) e)) ≤
        ENNReal.ofReal K *
          ((∑ a, ∑ k ∈ Finset.Ioc c m, G a k * (ENNReal.ofReal ((g a k) ^ (1 / 2 : ℝ)) * P a)) +
            ∑ a, E a) := by
  have hs4 : s ∈ Set.Ioc (0 : ℝ) (1 / 4) := ⟨hs.1, hs.2.trans (by norm_num)⟩
  have hs8 : s ∈ Set.Ioc (0 : ℝ) (1 / 8) := ⟨hs.1, hs.2.trans (by norm_num)⟩
  obtain ⟨CR, hCR, HR⟩ := exists_twoRem_remainder_sum_le d hd hs8.1 hs8.2
  obtain ⟨Cp, hCp, HP⟩ := exists_twoRem_parent_cube (d := d) hs4
  obtain ⟨Cc, hCc, HC⟩ := exists_twoRem_child_cube (d := d) hs4
  obtain ⟨Cx, γx, hCx, hγx, HX⟩ := exists_twoRem_descent_cube (d := d) hs8 hcstar
  obtain ⟨Cψ, hCψ, Hψ⟩ := exists_twoRem_psi_averagedOscillation_le d
  obtain ⟨Cd, γd, hCd, hγd, Hd⟩ := exists_twoRem_diffusivity_bounds d Nstar hcstar hκ
  have hCp0 : 0 ≤ Cp := zero_le_one.trans hCp
  have hCc0 : 0 ≤ Cc := zero_le_one.trans hCc
  have hCx0 : 0 ≤ Cx := zero_le_one.trans hCx
  have hCd0 : 0 ≤ Cd := zero_le_one.trans hCd
  set M₁ := Cp * (1 + Cd + Cψ) + 1 + Cψ + Cd with hM₁
  have hCpM : 0 ≤ Cp * (1 + Cd + Cψ) := mul_nonneg hCp0 (by linarith only [hCd0, hCψ])
  have hM₁1 : 1 ≤ M₁ := by linarith only [hCpM, hCψ, hCd0, hM₁]
  have hM₁p : Cp * (1 + Cd + Cψ) ≤ M₁ := by linarith only [hCψ, hCd0, hM₁]
  have hM₁x : 1 + Cψ + Cd ≤ M₁ := by linarith only [hCpM, hM₁]
  set K₀ := (Cp * Cd + Cc * Cd + Cx * Cd + 1) * M₁ with hK₀
  have hCCd : 0 ≤ Cp * Cd ∧ 0 ≤ Cc * Cd ∧ 0 ≤ Cx * Cd :=
    ⟨mul_nonneg hCp0 hCd0, mul_nonneg hCc0 hCd0, mul_nonneg hCx0 hCd0⟩
  have hK₀1 : 1 ≤ K₀ :=
    one_le_mul_of_one_le_of_one_le (by linarith only [hCCd.1, hCCd.2.1, hCCd.2.2]) hM₁1
  have hKp : Cp * Cd * M₁ ≤ K₀ :=
    mul_le_mul_of_nonneg_right (by linarith only [hCCd.2.1, hCCd.2.2]) (zero_le_one.trans hM₁1)
  have hKc : Cc * Cd ≤ K₀ :=
    (le_mul_of_one_le_right hCCd.2.1 hM₁1).trans (mul_le_mul_of_nonneg_right
      (by linarith only [hCCd.1, hCCd.2.2]) (zero_le_one.trans hM₁1))
  have hKx : Cx * Cd * M₁ ≤ K₀ :=
    mul_le_mul_of_nonneg_right (by linarith only [hCCd.1, hCCd.2.1]) (zero_le_one.trans hM₁1)
  refine ⟨CR * K₀, min (min γx γd) (1 / 256), mul_pos hCR (zero_lt_one.trans_le hK₀1),
    ⟨lt_min (lt_min hγx hγd.1) (by norm_num), min_le_right _ _⟩, ?_⟩
  intro M hM hγ h hh n J0 h3 L' L m hsc i ω hω c b y x hΨ Yn₁ Y₁ Yn₂ Y₂ Yf Y DD hZ h1 h2 hwin
    hdesc hA e he I scale centre S g G T es e16 P E
  have hγ0 : 0 < M.gamma := M.shellPrefix.gamma_pos
  have hγ1 : M.gamma ≤ 1 := hγ.trans ((min_le_right _ _).trans (by norm_num))
  obtain ⟨hh6, -, Hdiff⟩ := Hd M hM (hγ.trans ((min_le_left _ _).trans (min_le_right _ _))) h hh
  have hsc' := hsc
  obtain ⟨-, hLm, -, -, hLL, -, -, -, hmc⟩ := hsc'
  have hcL' : c ≤ L' := sub_le_self _ (Int.natCast_nonneg _)
  have hL6 : L' + 6 ≤ L := by omega
  have hcL : c ≤ L := by omega
  have hmc' : m - c ≤ (Nstar : ℤ) * h := hmc
  set σ := sigmaBar M c with hσdef
  have hσ : 0 < σ := (Annealed.sigmaBar M c).2
  set A := (3 / M.gamma) ^ (1 / 128 : ℝ) with hAdef
  have hA0 : 0 ≤ A := Real.rpow_nonneg (div_nonneg zero_le_three hγ0.le) _
  set b₀ := Cd * Real.sqrt M.gamma with hb₀
  have hb0 : 0 ≤ b₀ := mul_nonneg hCd0 (Real.sqrt_nonneg _)
  have hbk : ∀ k, c < k → k ≤ m → σ⁻¹ * (3 : ℝ) ^ (M.gamma * (k : ℝ)) ≤ b₀ :=
    fun k hk hkm ↦ (Hdiff c k hk.le (by omega)).1
  have hAk : ∀ j k : ℤ, j ≤ m → c < k →
      (3 : ℝ) ^ (s * max ((j : ℝ) - k) 0) ≤ A := fun j k hj hk ↦
    twoRem_weight_le hγ0 hγ1 hκ hh hs.1.le hsN (by omega)
  have hδ : |1 - σ / sigmaBar M L| ≤ Cd * (M.gamma * (h : ℝ) ^ 2) := by
    rw [← mul_assoc]
    exact (Hdiff c L hcL (by omega)).2.2
  -- the solutions
  set τ := matVecMul (blockFresh M hsc.order i ω) e with hτ
  obtain ⟨e', he', hee⟩ := twoRem_exists_unit (e + τ)
  set t := vecNorm (e + τ) with ht
  have ht0 : 0 ≤ t := vecNorm_nonneg _
  have htT : ENNReal.ofReal t ≤ T := by
    refine ENNReal.ofReal_le_ofReal ((chain_vecNorm_add_le e τ).trans (add_le_add he.le ?_))
    refine (vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm _ _).trans_eq ?_
    rw [he, mul_one]
  have hT1 : 1 ≤ T := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (matrixOperatorNorm_nonneg _))
  have hbD := cube_isDomain b m
  have hyD := cube_isDomain y L
  obtain ⟨u, hu, hueq, hubc⟩ := twoRem_exists_solution_rep b m (coeffField M.nu m ω)
    (coeffField_isUniformlyElliptic M.nu_pos m ω hbD.2.1) e
  obtain ⟨v₁, hv₁, hveq, hvbc⟩ := twoRem_exists_solution_rep y L (coeffField M.nu L ω)
    (coeffField_isUniformlyElliptic M.nu_pos L ω hyD.2.1) e'
  have hu' : u.toFun =ᵐ[volume.restrict (cube b m)] twoU M n m ω e := hu
  have hv : (t • v₁).toFun =ᵐ[volume.restrict (cube y L)] twoV M hsc.order i ω e := by
    have h1T : matVecMul (1 + blockFresh M hsc.order i ω) e = t • e' := by
      rw [← hee, hτ]
      exact (Matrix.add_mulVec _ _ _).trans
        (congrArg (· + matVecMul (blockFresh M hsc.order i ω) e) (Matrix.one_mulVec e))
    have hlin := twoRem_solutionFun_smul y L (coeffField M.nu L ω)
      (coeffField_isUniformlyElliptic M.nu_pos L ω hyD.2.1) t e'
    rw [← h1T] at hlin
    filter_upwards [hlin, hv₁] with p h₁ h₂
    rw [H1Function.smul_toFun]
    dsimp only
    rw [h₂]
    exact h₁.symm
  obtain ⟨zψ, hzψ, -⟩ := ZeroTraceSobolev.exists_h10Function
    (LocalStability.isOpenBoundedConvexDomain_cube b m) (twoPsi M n L m ω e)
  set ψ := zψ.toH1Function with hψdef
  have hψ : ψ.toFun =ᵐ[volume.restrict (cube b m)]
      ZeroTraceSobolev.toL2 (twoPsi M n L m ω e) := by
    rw [← hzψ]
    exact zψ.toH1Function.coeFn_toScalarL2.symm
  have hwinP := hwin b m Yn₁ Y₁ (Or.inl ⟨rfl, rfl, rfl, rfl⟩) e he u hueq hubc
  have hwinC := hwin y L Yn₂ Y₂ (Or.inr ⟨rfl, rfl, rfl, rfl⟩) e' he' v₁ hveq hvbc
  set Ψ := upperBandGradientSup M b L m ω with hΨdef
  have hpsi : ∀ (z : Vec d) (r : ℤ), cube z r ⊆ cube b m →
      ∀ {V : Set (Vec d)}, MeasurableSet V → V ⊆ cube z r → ∀ l : ℤ,
      ENNReal.ofReal (averagedOscillation z r l ψ.toFun V) ≤ ENNReal.ofReal Cψ * Ψ := by
    intro z r hz V hV hVz l
    have h := Hψ M n L m hLm.le ω hω hΨ e ψ hψ z r hz hV hVz l
    rwa [he, ENNReal.ofReal_one, mul_one] at h
  -- geometry
  obtain ⟨hgm, hgL⟩ := twoRem_cube_grandchild_subset hLm i
  have hyb : cube y L ⊆ cube b m :=
    (subcube_subset_cube (x := 0) le_rfl hsc.order.2.2 (by simpa using i.2.1)).2.1
  obtain ⟨wy, wx, hwy, hwx⟩ := twoRem_pair_lattice_centres hsc i
  have hwb : b = latticePt (c - 2) (0 : Fin d → ℤ) :=
    (twoLevel_latticePt_zero n).trans (twoLevel_latticePt_zero (c - 2)).symm
  -- the equation of `w` and part (a)
  obtain ⟨-, ⟨F, hF, hFeq⟩, -⟩ := two_level_remainders d M n L' L m hsc.order i ω e
  set δ₀ := (Y + DD).toReal with hδ₀
  have hδ₀' : ENNReal.ofReal δ₀ = Y + DD := ENNReal.ofReal_toReal hZ
  have hAe := hA e
  rw [he, ENNReal.ofReal_one, mul_one] at hAe
  have hosc : cubeOscillation (cube y L) L F.toFun ≤ δ₀ := by
    rw [twoRem_cubeOscillation_congr hF, ← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
      hδ₀']
    exact (le_self_add.trans hAe.1).trans le_self_add
  have hsize : ∀ (z : Vec d) (l : ℤ), cube z l ⊆ cube y L → l ≤ L →
      sizeDelta (sigmaBar M) l (cube z l) (twoG M n L m i.1.1 ω e) ≤
        ENNReal.ofReal (δ₀ * (3 : ℝ) ^ (-((7 / 8 - M.gamma) * ((L - l : ℤ) : ℝ)))) := by
    intro z l hz hl
    have h := hAe.2 z l hl hz
    rw [mul_one] at h
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, hδ₀']
    exact h.trans (mul_le_mul' le_add_self le_rfl)
  have hflat := hdesc F _ δ₀ hosc hFeq hsize
  rw [hδ₀'] at hflat
  have hFgrad : F.grad =ᵐ[volume.restrict (cube y L)]
      fun p ↦ u.grad p - t • v₁.grad p := by
    have hyo := (LocalStability.isOpenBoundedConvexDomain_cube y L).isOpen
    have hae : F.toFun =ᵐ[volume.restrict (cube y L)]
        (u.restrict hyo hyb - t • v₁).toFun := by
      filter_upwards [hF, ae_restrict_of_ae_restrict_of_subset hyb hu', hv] with p h₁ h₂ h₃
      rw [h₁, H1Function.sub_toFun]
      change twoU M n m ω e p - twoV M hsc.order i ω e p = u.toFun p - (t • v₁).toFun p
      rw [h₂, h₃]
    refine (Homogenization.Book.Ch03.H1Function.grad_ae_eq_of_toFun_ae_eq hyo hae).trans
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [H1Function.sub_grad]
    rfl
  -- the defect of each cube
  have hdef : ∀ (a : I),
      ENNReal.ofReal (Sum.elim (Sum.elim
        (fun j : (↑(Finset.Ioc (L - 5) m) : Type) ↦ twoRemDOne s M.nu σ (sigmaBar M L) ω c L m
          b e u ψ.toFun (parentChainCentre b x m j) j)
        (fun j : (↑(Finset.Ioc (L - 5) L) : Type) ↦ twoRemDTwo s M.nu σ ω c L y (e + τ)
          (t • v₁) (parentChainCentre y x L j) j))
        (fun j : (↑(Finset.Ioc L' (L - 5)) : Type) ↦ twoRemDThree s M.nu σ (sigmaBar M L) ω c L
          m y e τ u (t • v₁) ψ.toFun x j) a) ≤
      ENNReal.ofReal K₀ * E a + ENNReal.ofReal (Real.sqrt M.gamma) *
        (∑ k ∈ Finset.Ioc c m, shellSize M.gamma k (S a k) (ω k)) *
          (ENNReal.ofReal K₀ * P a) := by
    rintro ((⟨j, hj⟩ | ⟨j, hj⟩) | ⟨j, hj⟩)
    · -- chain (1)
      have hj' := Finset.mem_Ioc.1 hj
      set z := parentChainCentre b x m j with hz
      have hzw : ∃ w : Fin d → ℤ, z = latticePt (c - 2) w := by
        rw [hz, parentChainCentre]
        split_ifs
        exacts [⟨0, hwb⟩, ⟨wx, hwx⟩]
      have hQ : cube z j ⊆ cube b m := by
        rw [hz, parentChainCentre]
        split_ifs with hjm
        · rw [hjm]
        · exact (chainA_cube_subset x (show j ≤ m - 1 by omega)).trans hgm
      have hcj : c < j := by omega
      have hQm : MeasurableSet (cube z j) := (isBox_cube z j).measurableSet
      obtain ⟨hen, hfr⟩ := twoRem_window_cube hσ hwinP.2.2.1 hwinP.2.2.2 hzw hQ hcj hj'.2
      have key := HP ω c L m b z j hQ hcL hLm.le hcj e he u ψ.toFun ψ.memL2 M.gamma M.nu σ
        (sigmaBar M L) b₀ A _ hσ hb0 hA0
        (fun k hk ↦ hbk k (Finset.mem_Ioc.1 hk).1 (Finset.mem_Ioc.1 hk).2)
        (fun k hk ↦ hAk j k hj'.2 (Finset.mem_Ioc.1 hk).1) hδ Yn₁ Y₁ (ENNReal.ofReal Cψ * Ψ) h1
        (fun l hl ↦ hwinP.2.1 _ j (isBox_cube z j) hQ l hl) hen hfr
        (fun l ↦ hpsi b m Set.Subset.rfl hQm hQ l)
      have res := twoRem_alg_parent (Y₂ := Y₂) (Yn₂ := Yn₂) (T := T) hCp0 hCd0 hCψ hM₁1 hM₁p
        hK₀1 hKp hT1 key
      beta_reduce at res
      rw [← twoRem_cubeError_of_above_cutoff M (1 / 16) z c j hcj,
        ← twoRem_cubeError_of_above_cutoff M (s / 8) z c j hcj] at res
      exact res
    · -- chain (2)
      have hj' := Finset.mem_Ioc.1 hj
      set z := parentChainCentre y x L j with hz
      have hzw : ∃ w : Fin d → ℤ, z = latticePt (c - 2) w := by
        rw [hz, parentChainCentre]
        split_ifs
        exacts [⟨wy, hwy⟩, ⟨wx, hwx⟩]
      have hQ : cube z j ⊆ cube y L := by
        rw [hz, parentChainCentre]
        split_ifs with hjL
        · rw [hjL]
        · exact (chainA_cube_subset x (show j ≤ L - 1 by omega)).trans hgL
      have hcj : c < j := by omega
      obtain ⟨hen, hfr⟩ := twoRem_window_cube hσ hwinC.2.2.1 hwinC.2.2.2 hzw hQ hcj hj'.2
      have key := HC ω c L y z j hQ hcj e' t ht0 v₁ M.gamma M.nu σ b₀ A hσ hb0 hA0
        (fun k hk ↦ hbk k (Finset.mem_Ioc.1 hk).1 ((Finset.mem_Ioc.1 hk).2.trans hLm.le))
        (fun k hk ↦ hAk j k (hj'.2.trans hLm.le) (Finset.mem_Ioc.1 hk).1) Yn₂ Y₂ h2
        (fun l hl ↦ hwinC.2.1 _ j (isBox_cube z j) hQ l hl) hen hfr
      rw [← hee] at key
      have res := twoRem_alg_child (Y₁ := Y₁) (Yn₁ := Yn₁) (Ψ := Ψ)
        (δ := ENNReal.ofReal (M.gamma * (h : ℝ) ^ 2)) (T := T) hCc0 hCd0 hK₀1 hKc htT
        (Finset.sum_le_sum_of_subset (Finset.Ioc_subset_Ioc_right hLm.le)) key
      beta_reduce at res
      rw [← twoRem_cubeError_of_above_cutoff M (1 / 16) z c j hcj,
        ← twoRem_cubeError_of_above_cutoff M (s / 8) z c j hcj] at res
      exact res
    · -- chain (3)
      have hj' := Finset.mem_Ioc.1 hj
      have hcj : c < j := by omega
      have hQ : cube x j ⊆ cube y L :=
        (chainA_cube_subset x (show j ≤ L - 1 by omega)).trans hgL
      have hQm : MeasurableSet (cube x j) := (isBox_cube x j).measurableSet
      have hfrP := (twoRem_window_cube hσ hwinP.2.2.1 hwinP.2.2.2 ⟨wx, hwx⟩ (hQ.trans hyb)
        hcj (by omega)).2
      have hfrC := (twoRem_window_cube hσ hwinC.2.2.1 hwinC.2.2.2 ⟨wx, hwx⟩ hQ hcj
        (by omega)).2
      have hen : ENNReal.ofReal (foEnergy σ M.nu (cube x j)
          (fun p ↦ u.grad p - t • v₁.grad p)) ≤ Yf * (Y + DD) := by
        rw [← twoRem_foEnergy_congr _ _ (ae_restrict_of_ae_restrict_of_subset hQ hFgrad),
          twoRem_foEnergy_eq _ _ hσ.le]
        refine (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left ?_)).trans
          (hflat j ⟨by omega, by omega⟩)
        exact mul_nonneg (zpow_nonneg zero_le_three _) (normalizedL2On_nonneg _ _)
      have hdr : sizeDelta (sigmaBar M) j (cube x j) (fun p ↦
          (u.toFun p - volumeAverage (cube y L) u.toFun) • bandForcing ω m L p) ≤ DD := by
        have huy := ae_restrict_of_ae_restrict_of_subset hyb hu'
        have havg : volumeAverage (cube y L) u.toFun =
            volumeAverage (cube y L) (twoU M n m ω e) := by
          unfold volumeAverage
          rw [integral_congr_ae huy]
        have hae : (fun p ↦ (u.toFun p - volumeAverage (cube y L) u.toFun) •
              bandForcing ω m L p) =ᵐ[volume.restrict (cube x j)] twoG M n L m i.1.1 ω e := by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hQ huy] with p hp
          rw [hp, havg]
          rfl
        rw [twoRem_sizeDelta_congr _ _ hae]
        have h := hAe.2 x j (by omega) hQ
        rw [mul_one] at h
        refine h.trans (mul_le_of_le_one_right' ?_)
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) ?_)
        have hLj : (0 : ℝ) ≤ ((L - j : ℤ) : ℝ) := by exact_mod_cast (show 0 ≤ L - j by omega)
        have h78 : (0 : ℝ) ≤ 7 / 8 - M.gamma := by
          have := hγ.trans (min_le_right _ _)
          linarith only [this]
        exact neg_nonpos.2 (mul_nonneg h78 hLj)
      have key := HX M hM (hγ.trans ((min_le_left _ _).trans (min_le_left _ _))) ω hω n L' L m c
        hLm i j hj'.2 hcj (by omega) hyb hQ e e' τ t ht0 he he' hee u v₁ ψ.toFun
        (ψ.memL2.mono_measure (Measure.restrict_mono hyb le_rfl)) (sigmaBar M L) b₀ A Cd _ hb0
        hA0
        (fun k hk ↦ hbk k (Finset.mem_Ioc.1 hk).1 ((Finset.mem_Ioc.1 hk).2.trans hLm.le))
        (fun k hk ↦ hAk j k (by omega) (Finset.mem_Ioc.1 hk).1) hCd0
        (Hdiff c (j + 2) (by omega) (by omega)).2.1 (Hdiff c j hcj.le (by omega)).2.1 hδ
        le_rfl Yn₁ Y₁ Yn₂ Y₂ Yf (Y + DD) DD (ENNReal.ofReal Cψ * Ψ) h1 h2 hwinP.1 hfrP
        (fun l hl ↦ hwinC.2.1 _ j (isBox_cube x j) hQ l hl) hfrC hen hdr
        (fun l ↦ hpsi y L hyb hQm hQ l)
      have res := twoRem_alg_descent (Z := Yf * (Y + DD)) (T := T) hCx0 hCd0 hCψ hM₁1 hM₁x
        hK₀1 hKx hT1 htT key
      beta_reduce at res
      rw [← twoRem_cubeError_of_above_cutoff M (1 / 16) x c j hcj,
        ← twoRem_cubeError_of_above_cutoff M (s / 8) x c j hcj] at res
      exact res
  have hsum := HR M n c L' L m hsc.order hcL hL6 hLm i ω hω e u (t • v₁) ψ hu' hv hψ
    (fun a ↦ ENNReal.ofReal K₀ * E a) (fun a ↦ ENNReal.ofReal K₀ * P a) (fun a ↦ by
      rw [he, ENNReal.ofReal_one, one_mul]
      exact hdef a)
  rw [he, ENNReal.ofReal_one, mul_one] at hsum
  refine hsum.trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul hCR.le, mul_assoc]
  congr 1
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  refine congr_arg₂ (· + ·) (Finset.sum_congr rfl fun a _ ↦ ?_) rfl
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    change G a k * (_ * (ENNReal.ofReal K₀ * P a)) = ENNReal.ofReal K₀ * (G a k * (_ * P a))
    ring

end AnomalousScaling.TwoLevel
