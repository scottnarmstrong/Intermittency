module

public import AnomalousScaling.Ext.Increment.Energy
public import AnomalousScaling.Ext.Increment.LocalError
public import Algsuperdiff.Section4.Support.AffineExcess
public import AnomalousScaling.Frozen.Defs.solutionFun
import AnomalousScaling.Ext.Increment.Comparison
import AnomalousScaling.Ext.Increment.Geometry
import AnomalousScaling.Ext.Increment.Iteration
import AnomalousScaling.Block.Defect12.Setup
import AnomalousScaling.Block.Defect12.Indicator
import AnomalousScaling.Block.Defect3.Affine
import AnomalousScaling.Block.Defect3.AffineSolution
import AnomalousScaling.Block.Defect3.EnergyMoment
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.A2.ParentReadout
import AnomalousScaling.TwoLevel.B4.AssemblyAlgebra
import AnomalousScaling.TwoLevel.Defs.Pythagoras
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepOddValue
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepSchauderBridge
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Excess moments in the first block windows

AZ, Section 14, lines 155–167. Iterating the harmonic comparison below the cutoff gives an excess
moment bound with the same scale growth as the energy.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open scoped ENNReal

namespace AnomalousScaling

open Root AnomalousScaling.FirstOrder TwoLevel Block

private theorem inc_growth_small {A γ p : ℝ} (hA : 0 ≤ A) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hp : 2 ≤ p) {g : ℕ} (h : p * γ * (2 + (g : ℝ)) ^ 2 ≤ 1 / (16 * (A + 1))) :
    let δ := Real.sqrt (A * p * γ) + γ
    0 ≤ δ ∧ δ ≤ 1 / 2 ∧ δ * (2 + (g : ℝ)) ≤ 1 / 2 := by
  intro δ
  have hp0 : 0 ≤ p := by linarith only [hp]
  let S := Real.sqrt ((A + 1) * p * γ)
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hS2 : S ^ 2 = (A + 1) * p * γ := Real.sq_sqrt (by positivity)
  have hδ : δ ≤ 2 * S := by
    have ha : Real.sqrt (A * p * γ) ≤ S := by
      apply Real.sqrt_le_sqrt
      nlinarith only [mul_nonneg hp0 hγ]
    have hb : γ ≤ S := by
      apply (sq_le_sq₀ hγ hS0).1
      rw [hS2]
      nlinarith only [mul_nonneg hγ (sub_nonneg.mpr hγ1),
        mul_nonneg hγ (show 0 ≤ p - 1 by linarith only [hp]),
        mul_nonneg (mul_nonneg hA hp0) hγ]
    dsimp only [δ]
    linarith only [ha, hb]
  have hG : (0 : ℝ) ≤ 2 + g := by positivity
  have hμ : 1 / 16 ≥ S ^ 2 * (2 + (g : ℝ)) ^ 2 := by
    have hc := mul_le_mul_of_nonneg_left h (show 0 ≤ A + 1 by positivity)
    have he : (A + 1) * (1 / (16 * (A + 1))) = 1 / 16 := by field_simp
    rw [he] at hc
    rw [hS2]
    convert hc using 1
    ring
  have hb : S * (2 + (g : ℝ)) ≤ 1 / 4 := by
    apply (sq_le_sq₀ (mul_nonneg hS0 hG) (by norm_num)).1
    rwa [mul_pow, show (1 / 4 : ℝ) ^ 2 = 1 / 16 by norm_num]
  have hδ0 : 0 ≤ δ := add_nonneg (Real.sqrt_nonneg _) hγ
  have h := (mul_le_mul_of_nonneg_right hδ hG).trans (show 2 * S * (2 + (g : ℝ)) ≤ 1 / 2 by
    linarith only [mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ 2 by norm_num)])
  exact ⟨hδ0, (le_mul_of_one_le_right hδ0 (by linarith only [Nat.cast_nonneg (α := ℝ) g])).trans h, h⟩

private theorem inc_energy_rescale {d : ℕ} {σ τ ν b : ℝ} {U : Set (Vec d)}
    {G : Vec d → Vec d} (hσ : 0 < σ) (hτ : 0 < τ) (hb : 1 ≤ b) (h : τ ≤ 2 * b ^ 2 * σ) :
    foEnergy σ ν U G ≤ 2 * b * foEnergy τ ν U G := by
  have hb0 := zero_le_one.trans hb
  have hs : Real.sqrt τ ≤ 2 * b * Real.sqrt σ := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1
    rw [mul_pow, mul_pow, Real.sq_sqrt hσ.le, Real.sq_sqrt hτ.le]
    nlinarith only [h, mul_nonneg (sq_nonneg b) hσ.le]
  have hinv : (Real.sqrt σ)⁻¹ ≤ 2 * b * (Real.sqrt τ)⁻¹ := by
    rw [← one_div (Real.sqrt σ), ← div_eq_mul_inv,
      div_le_div_iff₀ (Real.sqrt_pos.2 hσ) (Real.sqrt_pos.2 hτ), one_mul]
    exact hs
  simpa only [foEnergy, mul_assoc] using mul_le_mul_of_nonneg_right hinv
    (mul_nonneg (Real.sqrt_nonneg ν) (normalizedL2On_nonneg U _))

private theorem inc_excess_top {d : ℕ} {x y : Vec d} {m i : ℤ} {t : ℕ}
    (ht : m - i ≤ (t : ℤ)) (hsub : cube y i ⊆ cube x m)
    {F : Vec d → ℝ} (hF : MemLp F 2 (volume.restrict (cube x m))) (ξ : Vec d) :
    affineExcessScaled i (cube y i) F ≤
      ((3 : ℝ) ^ t * Real.sqrt (((3 : ℝ) ^ t) ^ d)) *
        ((3 : ℝ) ^ (-m) * normalizedL2On (cube x m) (fun z ↦ F z - vecDot ξ z)) := by
  have he := excess_le_of_subset_box (isBox_cube x m) (isBox_cube y i) hsub hF
  rw [chain_volume_cube, chain_volume_cube, ← div_pow, ← zpow_sub₀ three_ne_zero] at he
  have h3 := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) ht
  rw [zpow_natCast] at h3
  have hK := mul_le_mul h3 (Real.sqrt_le_sqrt (pow_le_pow_left₀ (by positivity) h3 d))
    (Real.sqrt_nonneg _) (by positivity)
  refine he.trans (mul_le_mul hK ?_ (mul_nonneg (zpow_nonneg zero_le_three _) (affineExcessRaw_nonneg _ _))
    (by positivity))
  exact mul_le_mul_of_nonneg_left
    (csInf_le (affineDistSet_bddBelow _ _) ⟨(0, ξ), by simp [affineDistOn, affineEval]⟩)
    (by positivity)

private theorem inc_solution_path {d : ℕ} [NeZero d] {ν : ℝ} (hν : 0 < ν)
    (x : Vec d) (m : ℤ) (ξ : Vec d) :
    let U := cube x m
    let a : (ℤ → ShellField d) → CoeffField d := fun ω ↦ coeffField ν m ω
    let hU := cube_isDomain x m
    let ha ω := coeffField_isUniformlyElliptic hν m ω hU.2.1
    ∃ ℓ : H1Function U, (∀ z, ℓ.toFun z = vecDot ξ z) ∧
      ∃ (f : (ℤ → ShellField d) → H10Function U),
      let u := fun ω ↦ ℓ + (f ω).toH1Function
      (∀ ω, IsDivFormWeakSolutionOn (a ω) U (u ω) 0) ∧
      (∀ ω, (u ω).toFun =ᵐ[volume.restrict U] solutionFun U hU (a ω) (ha ω) ξ 0) ∧
      (∀ ω, (u ω).grad =ᵐ[volume.restrict U] solutionGrad U hU (a ω) (ha ω) ξ 0) ∧
      (∀ ω, (f ω).toH1Function.toFun =ᵐ[volume.restrict U]
        (solutionZeroTrace U hU (a ω) (ha ω) ξ 0).toL2) := by
  intro U a hU ha
  obtain ⟨ℓ, hℓ, _, f, hval, _, _, hweak⟩ := blk_exists_measurable_affine_correction hν x m ξ
  refine ⟨ℓ, hℓ, f, hweak, ?_, ?_, ?_⟩
  · intro ω
    filter_upwards [(f ω).toH1Function.coeFn_toScalarL2] with z hz
    rw [hval ω] at hz
    simp only [H1Function.add_toFun, hℓ, solutionFun]
    exact congrArg (vecDot ξ z + ·) hz.symm
  · intro ω
    obtain ⟨v, hv, hvg, _, _⟩ :=
      exists_twoLevel_affine_h1 (compare_cube_domain x m).1 hU (a ω) (ha ω) ξ
    have hf : (ℓ + (f ω).toH1Function).toFun =ᵐ[volume.restrict U] v.toFun := by
      filter_upwards [hv, (f ω).toH1Function.coeFn_toScalarL2] with z hz hz'
      rw [hval ω] at hz'
      simp only [H1Function.add_toFun, hℓ, hz, solutionFun]
      exact congrArg (vecDot ξ z + ·) hz'.symm
    exact (Book.Ch03.H1Function.grad_ae_eq_of_toFun_ae_eq hU.1 hf).trans hvg
  · intro ω
    rw [← hval ω]
    exact (f ω).toH1Function.coeFn_toScalarL2.symm

/-- Uniform moments of the local excess and the comparison error times the
energy. One Sobolev representative works on all the cubes. -/
theorem inc_excess_majorant (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hκ : 2 / 3 < κ ∧ κ < 1) (J₀ : ℕ) :
    ∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ (γ p : ℝ), (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (g : ℕ), (g : ℤ) ≤ J₀ * blockLength κ γ →
    ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ 1 / 2 ∧ δ * (2 + (g : ℝ)) ≤ 1 / 2 ∧
    ∀ (x : Vec d) (m : ℤ) (ξ : Vec d), vecNorm ξ = 1 →
    let U := cube x m
    let hU := cube_isDomain x m
    let a := fun ω ↦ (coeffField M.nu m ω : CoeffField d)
    let ha ω := coeffField_isUniformlyElliptic M.nu_pos m ω hU.2.1
    ∃ u : (ℤ → ShellField d) → H1Function U,
      (∀ ω, IsDivFormWeakSolutionOn (a ω) U (u ω) 0) ∧
      (∀ ω, (u ω).toFun =ᵐ[volume.restrict U] solutionFun U hU (a ω) (ha ω) ξ 0) ∧
      (∀ ω, (u ω).grad =ᵐ[volume.restrict U] solutionGrad U hU (a ω) (ha ω) ξ 0) ∧
      ∀ y ∈ cube x (m - 1), ∀ q : ℝ, 1 ≤ q → q ≤ 16 * p →
        ∃ Z : ℤ → (ℤ → ShellField d) → ℝ, (∀ i, Measurable (Z i)) ∧ (∀ i ω, 0 ≤ Z i ω) ∧
          (∀ i ≤ m - 1, eLpNorm (Z i) (ENNReal.ofReal q) M.P.toMeasure ≤
            ENNReal.ofReal (C * Real.sqrt (q * γ) * (3 : ℝ) ^ (δ * ((m : ℝ) - i)))) ∧
          ∀ᵐ ω ∂M.P.toMeasure, ∀ i ≤ m - 1,
            affineExcessScaled i (cube y i) (u ω).toFun ≤ Z i ω ∧
            homogErrorS (1 / 16) 1 y i
                (fun z ↦ a ω z - rootCutoffShift M.nu 1 y i m ω) (Annealed.sigmaBar M i) *
              foEnergy (Annealed.sigmaBar M i) M.nu (cube y i) (u ω).grad ≤ Z i ω := by
  obtain ⟨Ce, A, γe, hCe, hA, hγe, hγemax, hen⟩ := inc_energy d cstar hcstar.1 κ hκ
  obtain ⟨Cr, c₀, hCr, hc₀, hc₀max, hroot⟩ := inc_local_error_moment d hd hcstar hκ
  obtain ⟨Cχ, γχ, hCχ, hγχ, hchi⟩ := blk_exists_affine_correction_moment d hd cstar hcstar.1
  obtain ⟨_, _, hdiff⟩ := Prelim.effectiveDiffusivity_comparisons d
  obtain ⟨γd, hγd, hdiff⟩ := hdiff cstar hcstar.1
  obtain ⟨t, ht, Cs, hCs, hstep⟩ := inc_excess_one_step d hd
  let K := max Cχ c₀⁻¹
  have hK : 0 < K := hCχ.trans_le (le_max_left _ _)
  obtain ⟨γs, hγs, _, hsmall⟩ := blk_exists_range_smallness d κ hκ.1 J₀ (1 / (16 * (A + 1)))
    K (by positivity) hK
  let D := (3 : ℝ) ^ t * Real.sqrt (((3 : ℝ) ^ t) ^ d) * Cχ
  let H := 8 * Cr * Ce
  have hD : 0 < D := by dsimp [D]; positivity
  have hH : 0 < H := by dsimp [H]; positivity
  refine ⟨D + 2 * (Cs * H) + H, c₀, by positivity, hc₀, hc₀max, ?_⟩
  intro c hc hcc
  obtain ⟨γr, hγr, _, hr⟩ := hroot c hc hcc
  let γ₀ := min γs (min γe (min γr (min γχ γd)))
  refine ⟨γ₀, lt_min hγs (lt_min hγe (lt_min hγr (lt_min hγχ hγd.1))),
    (min_le_right _ _).trans ((min_le_left _ _).trans hγemax), ?_⟩
  intro γ p hp M hM hR g hg
  have hγ := hp.1
  have hp2 := hp.2.2.1
  have hγbound (a : ℝ) (ha : γ₀ ≤ a) : (γ, p) ∈ admissibleRange κ c a :=
    ⟨hγ, hp.2.1.trans ha, hp.2.2⟩
  have hpe := hγbound γe ((min_le_right _ _).trans (min_le_left _ _))
  have hpr := hγbound γr ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hpχ := hγbound γχ ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hpd := hγbound γd ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  obtain ⟨hsmall', _, horder⟩ := hsmall c hc (hcc.trans hc₀max) γ p (hγbound γs (min_le_left _ _)) g hg
  let δ := Real.sqrt (A * p * γ) + γ
  obtain ⟨hδ, hδmax, hδg⟩ := inc_growth_small hA.le hγ.le
    (hpe.2.1.trans (hγemax.trans (by norm_num))) hp2 hsmall'
  have hh : 0 ≤ blockLength κ γ := Int.ceil_nonneg
    (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _))
  have hb : 0 ≤ (d : ℝ) * J₀ * blockLength κ γ :=
    mul_nonneg (by positivity) (by exact_mod_cast hh)
  have horder' : 1024 * p ≤ (K * γ)⁻¹ := by
    refine le_trans ?_ horder
    norm_num
    linarith only [hb]
  have horderχ : 1024 * p ≤ (Cχ * γ)⁻¹ :=
    horder'.trans (inv_anti₀ (by positivity)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hγ.le))
  have horderr : 1024 * p ≤ c₀ / γ := by
    refine horder'.trans ((inv_anti₀ (by positivity)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hγ.le)).trans_eq ?_)
    rw [mul_inv_rev, inv_inv, div_eq_mul_inv, mul_comm]
  refine ⟨δ, hδ, hδmax, hδg, ?_⟩
  intro x m ξ hξ U hU a ha
  obtain ⟨Θ, hΘ, hΘ₀, hΘn, hΘp⟩ := hen c hc (hcc.trans hc₀max) γ p hpe M hM hR x m
  obtain ⟨ℓ, hℓ, f, hu, huf, hug, hf⟩ := inc_solution_path M.nu_pos x m ξ
  let u := fun ω ↦ ℓ + (f ω).toH1Function
  refine ⟨u, hu, huf, hug, ?_⟩
  intro y hy q hq hqp
  let μ := M.P.toMeasure
  let τ := ENNReal.ofReal q
  let b := Real.sqrt (q * γ)
  let χ := fun ω ↦ (3 : ℝ) ^ (-m) * normalizedL2On U (f ω).toH1Function.toFun
  have hχ : eLpNorm χ τ μ ≤ ENNReal.ofReal (Cχ * b) := by
    have hh := hchi γ M hM hR hγ hpχ.2.1 x m ξ hξ q hq
      ((show 2 * q ≤ 1024 * p by linarith only [hqp, hp2]).trans horderχ)
    convert hh using 2
    funext ω
    dsimp only [χ]
    rw [normalizedL2On_congr_ae (hf ω)]
  have hχm := aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hχ)
  let B : (ℤ → ShellField d) → ℝ := ((3 : ℝ) ^ t * Real.sqrt (((3 : ℝ) ^ t) ^ d)) • fun ω ↦ ‖hχm.mk χ ω‖
  have hBm : Measurable B := hχm.stronglyMeasurable_mk.measurable.norm.const_smul _
  have hB₀ (ω) : 0 ≤ B ω := mul_nonneg (by positivity) (norm_nonneg _)
  have hBn : eLpNorm B τ μ ≤ ENNReal.ofReal (D * b) := by
    dsimp only [B]
    rw [eLpNorm_const_smul, eLpNorm_norm _ hχm.stronglyMeasurable_mk.aestronglyMeasurable,
      ← eLpNorm_congr_ae hχm.ae_eq_mk, Real.enorm_of_nonneg (by positivity),
      show D * b = ((3 : ℝ) ^ t * Real.sqrt (((3 : ℝ) ^ t) ^ d)) * (Cχ * b) by dsimp [D]; ring,
      ENNReal.ofReal_mul (p := ((3 : ℝ) ^ t * Real.sqrt (((3 : ℝ) ^ t) ^ d))) (by positivity)]
    exact mul_le_mul_right hχ _
  let i (k : ℕ) := m - 1 - (k : ℤ)
  have hi k : i k ≤ m - 1 := by dsimp [i]; omega
  have hsub k : cube y (i k) ⊆ U := inc_cube_subset hy (hi k)
  have hyU : y ∈ U := by
    exact (inc_cube_subset hy (le_refl (m - 1))) (by
      rw [Block.blk_cube_eq_ball]
      exact Metric.mem_ball_self (by positivity))
  let X (k : ℕ) := fun ω ↦ homogErrorS (1 / 16) 1 y (i k)
    (fun z ↦ a ω z - rootCutoffShift M.nu 1 y (i k) m ω) (Annealed.sigmaBar M (i k))
  have hX k := hr γ p hpr M hM hR y (i k) m (by have := hi k; omega)
  have hXn k : eLpNorm (X k) (ENNReal.ofReal (2 * q)) μ ≤ ENNReal.ofReal (2 * Cr * b) := by
    refine ((hX k).2.2 (2 * q) (by linarith only [hq])
      ((show 2 * q ≤ 1024 * p by linarith only [hqp, hp2]).trans horderr)).trans
        (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hs : Real.sqrt (2 : ℝ) ≤ 2 := (Real.sqrt_le_iff).2 (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_left hs (mul_nonneg hCr.le (Real.sqrt_nonneg (q * γ)))]
  have hΘq : eLpNorm Θ (ENNReal.ofReal (2 * q)) μ ≤ ENNReal.ofReal Ce :=
    (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal
      (by linarith only [hqp, hp2]))).trans hΘn
  let G (k : ℕ) := (4 : ℝ) • fun ω ↦ X k ω * Θ ω
  have hGm k : Measurable (G k) := ((hX k).1.mul hΘ).const_smul _
  have hG₀ k ω : 0 ≤ G k ω := mul_nonneg (by norm_num) (mul_nonneg ((hX k).2.1 ω) (hΘ₀ ω))
  have hGn k : eLpNorm (G k) τ μ ≤ ENNReal.ofReal (H * b) := by
    dsimp only [G]
    rw [eLpNorm_const_smul, Real.enorm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
      show H * b = 4 * ((2 * Cr * b) * Ce) by dsimp [H]; ring, ENNReal.ofReal_mul (by norm_num)]
    exact mul_le_mul_right (blk_eLpNorm_mul_le (by linarith only [hq])
      (hXn k) hΘq (by positivity)) _
  let ρ := (3 : ℝ) ^ δ
  have hρ : 1 ≤ ρ := Real.one_le_rpow (by norm_num) hδ
  have hρ2 : ρ ≤ 2 := (Real.rpow_le_rpow_of_exponent_le (by norm_num) hδmax).trans (by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]; norm_num)
  let E (k : ℕ) (ω) := affineExcessScaled (i k) (cube y (i k)) (u ω).toFun
  let T (k : ℕ) (ω) := X k ω * foEnergy (Annealed.sigmaBar M (i k)) M.nu (cube y (i k)) (u ω).grad
  have hT : ∀ᵐ ω ∂μ, ∀ k, T k ω ≤ ρ ^ k * G k ω := by
    filter_upwards [hΘp] with ω hω
    intro k
    have he := hω ξ hξ y hyU (i k) (by have := hi k; omega)
    rw [Set.inter_eq_left.2 (hsub k)] at he
    have heq := twoRem_foEnergy_congr (Annealed.sigmaBar M m) M.nu
      (ae_restrict_of_ae_restrict_of_subset (hsub k) (hug ω))
    have hr := ((hdiff γ M hM).2 hpd.2.1 (i k) m (by have := hi k; omega)).2.1
    let Bγ := (3 : ℝ) ^ (γ * ((m : ℝ) - i k))
    have hBγ : 1 ≤ Bγ := Real.one_le_rpow (by norm_num)
      (mul_nonneg hγ.le (sub_nonneg.mpr (by exact_mod_cast (show i k ≤ m from (hi k).trans (by omega)))))
    have hb' : (Annealed.sigmaBar M m : ℝ) ≤ 2 * Bγ ^ 2 * (Annealed.sigmaBar M (i k) : ℝ) := by
      exact hr.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_self_pow₀ hBγ two_ne_zero) (by norm_num))
        (Annealed.sigmaBar M (i k)).2.le)
    have hsc := inc_energy_rescale (Annealed.sigmaBar M (i k)).2 (Annealed.sigmaBar M m).2
      hBγ hb' (G := (u ω).grad) (U := cube y (i k)) (ν := M.nu)
    have hprod := mul_le_mul_of_nonneg_left
      (hsc.trans (mul_le_mul_of_nonneg_left (heq.trans_le he) (by positivity)))
      ((hX k).2.1 ω)
    have hexp : Bγ * (3 : ℝ) ^ (Real.sqrt (A * p * γ) * ((m : ℝ) - i k)) =
        ρ ^ k * ρ := by
      dsimp only [Bγ, ρ, δ, i]
      rw [← Real.rpow_add three_pos, ← Real.rpow_mul_natCast zero_le_three,
        ← Real.rpow_add three_pos]
      congr 1
      push_cast
      ring
    change T k ω ≤ ρ ^ k * (4 * (X k ω * Θ ω))
    refine hprod.trans ?_
    calc
      _ = ρ ^ k * (2 * ρ) * (X k ω * Θ ω) := by
        rw [show X k ω * (2 * Bγ * ((3 : ℝ) ^ (Real.sqrt (A * p * γ) * ((m : ℝ) - i k)) * Θ ω)) =
            2 * (Bγ * (3 : ℝ) ^ (Real.sqrt (A * p * γ) * ((m : ℝ) - i k))) *
              (X k ω * Θ ω) by ring, hexp]
        ring
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (by linarith only [hρ2]) (mul_nonneg ((hX k).2.1 ω) (hΘ₀ ω))) (by positivity)
  have hinit : ∀ᵐ ω ∂μ, ∀ k < t, E k ω ≤ B ω := by
    filter_upwards [hχm.ae_eq_mk] with ω hω
    intro k hk
    have he := inc_excess_top (t := t) (by dsimp [i]; omega)
      (hsub k) (u ω).memL2 ξ
    have hf' : (fun z ↦ (u ω).toFun z - vecDot ξ z) = (f ω).toH1Function.toFun := by
      funext z
      simp only [u, H1Function.add_toFun, hℓ, add_sub_cancel_left]
    rw [hf'] at he
    change E k ω ≤ _
    exact he.trans_eq (by
      change _ = _ * ‖hχm.mk χ ω‖
      rw [← hω, Real.norm_of_nonneg (mul_nonneg (zpow_nonneg zero_le_three _)
        (normalizedL2On_nonneg _ _))])
  have hrec : ∀ᵐ ω ∂μ, ∀ k,
      E (k + t) ω ≤ (1 / 3 : ℝ) * E k ω + ρ ^ k * (Cs • G k) ω := by
    filter_upwards [hT] with ω hω
    intro k
    obtain ⟨ha', hs, hsol⟩ := inc_local_equation M.nu_pos (hsub k) ω (hu ω)
    have hh := hstep y (i k) _ ha' M.nu M.nu_pos hs (Annealed.sigmaBar M (i k))
      (Annealed.sigmaBar M (i k)).2 _ hsol
    have hie : i (k + t) = i k - (t : ℤ) := by dsimp [i]; ring
    dsimp only [E]
    rw [hie]
    have he : Cs * (ρ ^ k * G k ω) = ρ ^ k * (Cs • G k) ω := by
      change Cs * (ρ ^ k * G k ω) = ρ ^ k * (Cs * G k ω)
      ring
    exact hh.trans (add_le_add_right ((mul_le_mul_of_nonneg_left (hω k) hCs).trans_eq he) _)
  have hGn' k : eLpNorm (Cs • G k) τ μ ≤ ENNReal.ofReal ((Cs * H) * b) := by
    rw [eLpNorm_const_smul, Real.enorm_of_nonneg hCs, mul_assoc, ENNReal.ofReal_mul hCs]
    exact mul_le_mul_right (hGn k) _
  obtain ⟨W, hWm, hW₀, hWn, hWp⟩ := inc_excess_iteration
    (ENNReal.one_le_ofReal.2 hq) (by omega) hρ (by positivity : 0 ≤ D * b)
    (by positivity : 0 ≤ Cs * H * b) hBm (fun k ↦ (hGm k).const_smul Cs)
    hB₀ (fun k ω ↦ mul_nonneg hCs (hG₀ k ω)) hBn hGn' hinit hrec
  let j (l : ℤ) := (m - 1 - l).toNat
  have hij (l : ℤ) (hl : l ≤ m - 1) : i (j l) = l := by dsimp [i, j]; omega
  let Z (l : ℤ) := W (j l) + ρ ^ (j l) • G (j l)
  refine ⟨Z, fun l ↦ (hWm _).add ((hGm _).const_smul _), fun l ω ↦
    add_nonneg (hW₀ _ _) (mul_nonneg (by positivity) (hG₀ _ _)), ?_, ?_⟩
  · intro l hl
    have hρj : ρ ^ (j l) ≤ (3 : ℝ) ^ (δ * ((m : ℝ) - l)) := by
      dsimp only [ρ]
      rw [← Real.rpow_mul_natCast zero_le_three]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      apply mul_le_mul_of_nonneg_left _ hδ
      have hh : (j l : ℤ) ≤ m - l := by dsimp [j]; omega
      exact_mod_cast (show ((j l : ℤ) : ℝ) ≤ ((m - l : ℤ) : ℝ) from by exact_mod_cast hh)
    have hs : eLpNorm (ρ ^ (j l) • G (j l)) τ μ ≤ ENNReal.ofReal (H * b * ρ ^ (j l)) := by
      rw [eLpNorm_const_smul, Real.enorm_of_nonneg (by positivity), mul_comm, ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul_left (hGn _) _
    refine (eLpNorm_add_le (ENNReal.one_le_ofReal.2 hq)).trans ((add_le_add (hWn _) hs).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]
    apply ENNReal.ofReal_le_ofReal
    convert mul_le_mul_of_nonneg_left hρj (show 0 ≤ (D * b + 2 * (Cs * H * b)) + H * b by positivity) using 1
    ring
  · filter_upwards [hT, hWp] with ω hTω hWω
    intro l hl
    have hw : E (j l) ω ≤ Z l ω := (hWω (j l)).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (hG₀ (j l) ω)))
    have hh : T (j l) ω ≤ Z l ω := (hTω (j l)).trans (le_add_of_nonneg_left (hW₀ (j l) ω))
    exact ⟨by simpa only [E, hij l hl] using hw, by simpa only [T, X, hij l hl] using hh⟩

end AnomalousScaling
