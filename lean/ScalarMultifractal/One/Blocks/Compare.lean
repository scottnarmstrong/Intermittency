module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.solutionGrad
public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.Prelim.Defs.Weighted
public import AnomalousScaling.TwoLevel.Defs.ShellBand
public import IntermittentField.Frozen.Defs.cubeError
public import IntermittentField.Frozen.Defs.energyTensor
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Root.ExpA.Far
import AnomalousScaling.TwoLevel.ChainA.Boxes
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.Defs.Pythagoras
import IntermittentField.Exponents.Projections.Coefficients
import IntermittentField.Exponents.Projections.Perturbation
import IntermittentField.Exponents.Second.Sol
import ScalarMultifractal.Dimension.Local.Setting.Geometry
import ScalarMultifractal.Dimension.Local.Setting.Objects
import ScalarMultifractal.Dimension.Local.Solution
import ScalarMultifractal.One.Blocks.Window

/-! # The comparison in a successful block (Section 14.1, Step 2d)

Source: `sections/14b-one.tex:80-99`. A cell `Q = x + □_r` with `9Q = x + □_{r+2}` and
`V = x + □_{r+2+b}`, on which the error tests (T1) hold, and a solution `u` with the full field on `V`
whose energy on `V` is at most `K²` times that on `Q`. Then the slope `ζ` of the affine function
closest to `u` on `9Q` is comparable with `θ`, and on every window `W = y + □_{r-s₀} ⊆ 9Q` with the
tests (i), (ii) the gradient of `u` is close to that of `F(W, ζ, 0; a_w)` on the central ninth. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.TwoLevel IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.One.Blocks

variable {d : ℕ}

/-- The size of `u - ℓ` on a subcube of scale `r - s₀` of a cube of scale `r + 2`. -/
private theorem normalized_sub_le {x y : Vec d} {r : ℤ} {s₀ : ℕ}
    (hsub : cube y (r - s₀) ⊆ cube x (r + 2)) {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (cube x (r + 2)))) :
    (3 : ℝ) ^ (-(r - s₀)) * normalizedL2On (cube y (r - s₀)) f ≤
      (3 : ℝ) ^ ((1 + d) * (s₀ + 2)) *
        ((3 : ℝ) ^ (-(r + 2)) * normalizedL2On (cube x (r + 2)) f) := by
  have hr : r + 2 = r - s₀ + (s₀ + 2 : ℕ) := by push_cast; ring
  have hv := Dimension.Local.volume_cube_add_nat x y (r - s₀) (s₀ + 2)
  rw [← hr] at hv
  have hpos : 0 < (volume (cube y (r - s₀))).toReal := by
    rw [chain_volume_cube]; positivity
  have h := compare_volumeAverage_le hsub le_rfl hpos hv.le le_rfl (by positivity)
    (f := fun p ↦ f p ^ 2) (fun p ↦ sq_nonneg _) hf.integrable_sq (compare_cube_domain x (r + 2)).2.2.1
  have h' : normalizedL2On (cube y (r - s₀)) f ≤
      (3 : ℝ) ^ (d * (s₀ + 2)) * normalizedL2On (cube x (r + 2)) f := by
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg (by positivity) (normalizedL2On_nonneg _ _), h.trans ?_⟩
    rw [mul_pow, normalizedL2On, Real.sq_sqrt (volumeAverage_sq_nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_pow₀ (by norm_num)) two_ne_zero)
      (volumeAverage_sq_nonneg _ _)
  have hz : (3 : ℝ) ^ (-(r - s₀)) = (3 : ℝ) ^ (s₀ + 2) * (3 : ℝ) ^ (-(r + 2)) := by
    rw [← zpow_natCast, ← zpow_add₀ three_ne_zero]
    congr 1
    push_cast
    ring
  refine (mul_le_mul_of_nonneg_left h' (by positivity)).trans_eq ?_
  rw [hz, add_mul, pow_add, one_mul]
  ring

/-- The choice of `η`, `b`, `ε₂` in Step 2d: `t₁ = min c (c η / D)`. -/
private theorem exists_parameters {η₀ CW β c D Cs K εs C : ℝ} (hη₀ : 0 < η₀) (hη₁ : η₀ ≤ 1)
    (hCW : 0 < CW) (hβ : 0 < β) (hc : 0 < c) (hD : 0 < D) (hCs : 0 < Cs) (hK : 0 < K) (hεs : 0 < εs)
    (hC : 0 < C) (b₀ : ℕ) :
    ∃ (η : ℝ) (b : ℕ) (ε₂ : ℝ), η ∈ Set.Ioc 0 η₀ ∧ b₀ ≤ b ∧ ε₂ ∈ Set.Ioc 0 εs ∧ C * b * ε₂ ≤ 1 ∧
      CW * (2 * η) ^ 2 ≤ β / 16 ∧ Cs * ((3 : ℝ) ^ (-((b : ℝ) / 4)) + ε₂) * K ≤ c ∧
      D * (Cs * ((3 : ℝ) ^ (-((b : ℝ) / 4)) + ε₂) * K) ≤ c * η := by
  let η := min η₀ (β / (64 * CW))
  have hη : 0 < η := lt_min hη₀ (by positivity)
  let t := min c (c * η / D)
  have ht : 0 < t := lt_min hc (by positivity)
  have hlim : Filter.Tendsto (fun b : ℕ ↦ (3 : ℝ) ^ (-((b : ℝ) / 4))) Filter.atTop (nhds 0) := by
    have h := (tendsto_rpow_atBot_of_base_gt_one 3 (by norm_num)).comp
      (Filter.tendsto_neg_atTop_atBot.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const (by norm_num : (0 : ℝ) < 4)))
    exact h
  obtain ⟨b, hb, hb₀⟩ := ((hlim.eventually (gt_mem_nhds (by positivity : 0 < t / (2 * Cs * K)))).and
    (Filter.eventually_ge_atTop b₀)).exists
  let ε₂ := min εs (min (t / (2 * Cs * K)) (1 / (C * (b + 1))))
  have hε : 0 < ε₂ := lt_min hεs (lt_min (by positivity) (by positivity))
  have hε₁ : ε₂ ≤ t / (2 * Cs * K) := (min_le_right _ _).trans (min_le_left _ _)
  have htt : Cs * ((3 : ℝ) ^ (-((b : ℝ) / 4)) + ε₂) * K ≤ t := by
    calc _ ≤ Cs * (t / (2 * Cs * K) + t / (2 * Cs * K)) * K := by gcongr
      _ = t := by field_simp; ring
  refine ⟨η, b, ε₂, ⟨hη, min_le_left _ _⟩, hb₀, ⟨hε, min_le_left _ _⟩, ?_, ?_,
    htt.trans (min_le_left _ _), ?_⟩
  · calc C * b * ε₂ ≤ C * (b + 1) * (1 / (C * (b + 1))) := by
          gcongr
          · linarith
          · exact (min_le_right _ _).trans (min_le_right _ _)
      _ = 1 := by field_simp
  · have h₁ : η * η ≤ 1 * (β / (64 * CW)) :=
      mul_le_mul ((min_le_left _ _).trans hη₁) (min_le_right _ _) hη.le zero_le_one
    calc CW * (2 * η) ^ 2 = 4 * CW * (η * η) := by ring
      _ ≤ 4 * CW * (1 * (β / (64 * CW))) := by gcongr
      _ = β / 16 := by field_simp; norm_num
  · calc D * (Cs * ((3 : ℝ) ^ (-((b : ℝ) / 4)) + ε₂) * K) ≤ D * (c * η / D) := by
          gcongr; exact htt.trans (min_le_right _ _)
      _ = c * η := by field_simp

/-- **(e.one0.slope), (e.one0.lower), (e.one0.close): the comparison in a successful block.** The
constants `C_*`, `c_z`, `γ₀` depend on `d` and `c_*`; then `η`, `b ≥ b₀` and `ε₂` depend also on `β`, on
the energy ratio `K` and on `s₀`. For `Q = x + □_r` with the tests (T1), a solution `u` on
`V = x + □_{r+2+b}`, `θ > 0` with `⨍_V ν|∇u|² ≤ K² σ̄_{r+2} θ²` and `σ̄_{r+2} θ² ≤ d ⨍_Q ν|∇u|²`, and
`ζ = ∇ℓ(u, 9Q)`: `|ζ| ≤ C_* K θ`, `c_z θ ≤ |ζ|`, and
`(ν/(σ̄_w |W|)) ∫_{W⁰} |∇u - ∇F(W, ζ, 0; a_w)|² ≤ (β/16) |ζ|²` on every window `W = y + □_w ⊆ 9Q`,
`w = r - s₀`, with the tests (i) and (ii). -/
theorem exists_block_comparison (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcs : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ Cs cz γ₀ : ℝ, 1 ≤ Cs ∧ 0 < cz ∧ γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
      ∀ (β K : ℝ) (s₀ b₀ : ℕ), 0 < β → 0 < K →
      ∃ (η : ℝ) (b : ℕ) (ε₂ : ℝ), η ∈ Set.Ioc 0 (1 / 2) ∧ b₀ ≤ b ∧ ε₂ ∈ Set.Ioc 0 1 ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ (r : ℤ), r ≤ -2 - b → ∀ (x : Vec d) (ω : ℤ → ShellField d),
      (∀ ρ ∈ Finset.Icc (r + 2) (r + 2 + b), cubeError M 0 x ρ (1 / 32) ω ≤ ε₂) →
      cubeError M (r + 2) x (r + 2) (1 / 32) ω ≤ ε₂ →
      ∀ u : H1Function (cube x (r + 2 + b)),
      IsDivFormWeakSolutionOn (coeffField M.nu 0 ω).toFun (cube x (r + 2 + b)) u 0 →
      ∀ θ : ℝ, 0 < θ →
      volumeAverage (cube x (r + 2 + b)) (fun y ↦ M.nu * vecNormSq (u.grad y)) ≤
        K ^ 2 * (sigmaBar M (r + 2) * θ ^ 2) →
      sigmaBar M (r + 2) * θ ^ 2 ≤ d * volumeAverage (cube x r) (fun y ↦ M.nu * vecNormSq (u.grad y)) →
      ∀ (c : ℝ) (ζ : Vec d), IsAffineMinimizer (cube x (r + 2)) u.toFun c ζ →
      vecNorm ζ ≤ Cs * K * θ ∧ cz * θ ≤ vecNorm ζ ∧
      ∀ y : Vec d, cube y (r - s₀) ⊆ cube x (r + 2) →
        cubeError M (r - s₀) y (r - s₀) (1 / 32) ω ≤ η →
        skewSize (sigmaBar M (r - s₀)) (r - s₀) (cube y (r - s₀)) (shellBand ω (r - s₀) 0) ≤
          ENNReal.ofReal η →
        (sigmaBar M (r - s₀) * (volume (cube y (r - s₀))).toReal)⁻¹ *
          ∫ p in cube y (r - s₀ - 2), M.nu * vecNormSq (u.grad p -
            solutionGrad (cube y (r - s₀)) (cube_isDomain y (r - s₀)) (coeffField M.nu (r - s₀) ω)
              (coeffField_isUniformlyElliptic M.nu_pos (r - s₀) ω (cube_isDomain y (r - s₀)).2.1)
              ζ 0 p) ≤ β / 16 * vecNorm ζ ^ 2 := by
  obtain ⟨_, εs, C', Cch, -, hεs, hC', hCch, H₁⟩ := Dimension.Local.exists_localComparison_solution d hd
  obtain ⟨Cc, γ₀, hCc, hγ₀, H₁⟩ := H₁ cstar hcs
  obtain ⟨C₂, hC₂, H₂⟩ := exproj_cacc (d := d)
  obtain ⟨η₀, CW, hη₀, hCW, H₃⟩ := exists_window_comparison d hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_neZero d
  have hCc0 : 0 < Cc := one_pos.trans_le hCc
  let cz := (Real.sqrt (32 * C₂ * d))⁻¹
  have hcz : 0 < cz := by positivity
  have hczs : cz ^ 2 * (32 * C₂ * d) = 1 := by
    rw [inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
  refine ⟨Cc ^ 2, cz, γ₀, one_le_pow₀ hCc, hcz, hγ₀, fun β K s₀ b₀ hβ hK ↦ ?_⟩
  obtain ⟨η, b, ε₂, hη, hb, hε, hCε, hβη, ht₀, ht₁⟩ := exists_parameters
    (D := (3 : ℝ) ^ ((1 + d) * (s₀ + 2))) (Cs := Cc ^ 2) (K := K) (C := 2 * C' * Cch) hη₀.1
    (hη₀.2.trans (by norm_num)) hCW hβ hcz (by positivity) (by positivity) hK hεs.1 (by positivity) b₀
  refine ⟨η, b, ε₂, ⟨hη.1, hη.2.trans hη₀.2⟩, hb, ⟨hε.1, hε.2.trans hεs.2⟩, ?_⟩
  intro γ M hM hγ r hr x ω hT hT' u hu θ hθ hV hQ c ζ hζ
  set t := Cc ^ 2 * ((3 : ℝ) ^ (-((b : ℝ) / 4)) + ε₂) * K with ht
  have hσ : 0 < sigmaBar M (r + 2) := (Annealed.sigmaBar M (r + 2)).2
  have hWV : cube x (r + 2) ⊆ cube x (r + 2 + b) := chainA_cube_subset x (by lia)
  obtain ⟨h₁, h₂, h₃, -⟩ := H₁ γ M hM hγ b r hr x ε₂ hε hCε ω hT hT' u hu c ζ hζ
  set N := cubeOscillation (cube x (r + 2 + b)) (r + 2 + b) u.toFun
  have hosc (i : ℤ) : 0 ≤ cubeOscillation (cube x i) i u.toFun :=
    mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)
  have hN : N ≤ Cc * K * θ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h := h₁.trans (mul_le_mul_of_nonneg_left hV hCc0.le)
    have h' : N ^ 2 ≤ Cc * (K * θ) ^ 2 := by
      refine le_of_mul_le_mul_left ?_ hσ
      linarith only [h]
    refine h'.trans ?_
    rw [mul_assoc, mul_pow Cc]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hCc two_ne_zero) (sq_nonneg _)
  have hz := vecNorm_nonneg ζ
  have hslope : vecNorm ζ ≤ Cc ^ 2 * K * θ := by
    have h := h₂ (r + 2) (Finset.mem_Icc.2 ⟨le_rfl, by lia⟩)
    have h' := mul_le_mul_of_nonneg_left hN hCc0.le
    linarith only [h, h', hosc (r + 2)]
  have hexc : affineExcessScaled (r + 2) (cube x (r + 2)) u.toFun ≤ t * θ := by
    refine h₃.trans ((mul_le_mul_of_nonneg_left hN (by have := hε.1; positivity)).trans_eq ?_)
    rw [ht]; ring
  have hexc₀ : affineExcessScaled (r + 2) (cube x (r + 2)) u.toFun =
      (3 : ℝ) ^ (-(r + 2)) * normalizedL2On (cube x (r + 2)) fun y ↦ u.toFun y - affineEval c ζ y := by
    rw [affineExcessScaled, ← hζ, affineDistOn]
  have hexc0 : 0 ≤ affineExcessScaled (r + 2) (cube x (r + 2)) u.toFun := by
    rw [hexc₀]; exact mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)
  have ht0 : 0 ≤ t := by have := hε.1; positivity
  let v : H1Function (cube x (r + 2)) := u.restrict (cube_isDomain x (r + 2)).1 hWV
  have hv : IsDivFormWeakSolutionOn (coeffField M.nu 0 ω).toFun (cube x (r + 2)) v 0 :=
    Algsuperdiff.Section4.Provider.ExcessDecay.isDivFormWeakSolutionOn_restrict
      (cube_isDomain x (r + 2)).1 hWV hu
  -- the lower bound for the slope
  have hlow : cz * θ ≤ vecNorm ζ := by
    have hen : volumeAverage (cube x r) (fun y ↦ M.nu * vecNormSq (u.grad y)) ≤
        16 * C₂ * sigmaBar M (r + 2) * cubeOscillation (cube x (r + 2)) (r + 2) u.toFun ^ 2 := by
      have h := H₂ x (r + 2)
      rw [compare_rotCube_one] at h
      have h := h _ (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain x (r + 2)).2.1)
        M.nu M.nu_pos (.of_forall fun p ↦ FirstOrder.osa_symmPart_coeffField M.nu 0 ω p) _
        (Root.rootCutoffShift_isSkew M.nu 1 x (r + 2) 0 ω) (sigmaBar M (r + 2)) 2 hσ
        (by
          have h' : homogErrorS (1 / 32) 1 x (r + 2) (fun p ↦ coeffField M.nu 0 ω p -
              Root.rootCutoffShift M.nu 1 x (r + 2) 0 ω) (sigmaBar M (r + 2)) ≤ ε₂ :=
            hT (r + 2) (Finset.mem_Icc.2 ⟨le_rfl, by lia⟩)
          linarith only [h', hε.2, hεs.2]) v hv x (by simp only [sub_self, norm_zero]; positivity)
      rw [compare_rotCube_one, add_sub_cancel_right] at h
      have hsm := volumeAverage_smul (cube x r) M.nu fun y ↦ vecNormSq (u.grad y)
      refine (hsm.trans_le h).trans_eq ?_
      change C₂ * 2 ^ 4 * _ * cubeOscillation (cube x (r + 2)) (r + 2) u.toFun ^ 2 = _
      ring
    have hbox : IsBox (cube x (r + 2)) (r + 2) := by
      refine ⟨_, _, chain_cube_eq_pi x (r + 2), fun k ↦ ?_⟩
      have h3 : (0 : ℝ) < (3 : ℝ) ^ (r + 2) := by positivity
      constructor <;> linarith only [h3]
    have hp := (two_pyth hbox v.memL2 (c := c) (g := ζ) hζ).2
    change cubeOscillation (cube x (r + 2)) (r + 2) u.toFun ^ 2 ≤
      affineExcessScaled (r + 2) (cube x (r + 2)) u.toFun ^ 2 + _ at hp
    rw [← vecNorm_sq_eq_vecNormSq] at hp
    have h₅ : affineExcessScaled (r + 2) (cube x (r + 2)) u.toFun ^ 2 ≤ (cz * θ) ^ 2 :=
      pow_le_pow_left₀ hexc0 (hexc.trans (mul_le_mul_of_nonneg_right ht₀ hθ.le)) 2
    have h₆ : θ ^ 2 ≤ 16 * C₂ * d * ((cz * θ) ^ 2 + vecNorm ζ ^ 2) := by
      refine le_of_mul_le_mul_left ?_ hσ
      have h₇ : cubeOscillation (cube x (r + 2)) (r + 2) u.toFun ^ 2 ≤
          (cz * θ) ^ 2 + vecNorm ζ ^ 2 := by linarith only [hp, h₅, sq_nonneg (vecNorm ζ)]
      have h₈ := mul_le_mul_of_nonneg_left (hen.trans (mul_le_mul_of_nonneg_left h₇
        (by positivity))) hd0.le
      linarith only [hQ, h₈]
    refine le_of_sq_le_sq ?_ hz
    have h₇ := mul_le_mul_of_nonneg_left h₆ (sq_nonneg cz)
    have h₈ : cz ^ 2 * (16 * C₂ * d * ((cz * θ) ^ 2 + vecNorm ζ ^ 2)) =
        1 / 2 * ((cz * θ) ^ 2 + vecNorm ζ ^ 2) := by
      linear_combination (1 / 2 * ((cz * θ) ^ 2 + vecNorm ζ ^ 2)) * hczs
    rw [h₈, ← mul_pow] at h₇
    linarith only [h₇]
  refine ⟨hslope, hlow, fun y hy he hq ↦ ?_⟩
  -- the windows
  have hσw : 0 < sigmaBar M (r - s₀) := (Annealed.sigmaBar M (r - s₀)).2
  have h := H₃ M ω y (r - s₀) (by lia) η hη he hq (v.restrict (cube_isDomain y (r - s₀)).1 hy)
    (Algsuperdiff.Section4.Provider.ExcessDecay.isDivFormWeakSolutionOn_restrict
      (cube_isDomain y (r - s₀)).1 hy hv) c ζ
  have hfin : volume (cube x (r + 2)) ≠ ∞ := (compare_cube_domain x (r + 2)).2.2.1
  have hmem : MemLp (fun p ↦ u.toFun p - affineEval c ζ p) 2 (volume.restrict (cube x (r + 2))) := by
    have : IsFiniteMeasure (volume.restrict (cube x (r + 2))) := isFiniteMeasure_restrict.2 hfin
    have hc : Continuous (affineEval c ζ) := by
      change Continuous fun p ↦ c + vecDot ζ p
      unfold vecDot
      fun_prop
    obtain ⟨B, hB⟩ := (cube_isDomain x (r + 2)).2.1.isCompact_closure.exists_bound_of_continuousOn
      hc.continuousOn
    exact v.memL2.sub (MemLp.of_bound hc.aestronglyMeasurable B
      (ae_restrict_of_forall_mem (cube_isDomain x (r + 2)).1.measurableSet
        fun p hp ↦ hB p (subset_closure hp)))
  have hsz := (normalized_sub_le hy hmem).trans (mul_le_mul_of_nonneg_left
    (hexc₀.symm.trans_le hexc) (by positivity))
  have hsz' : (3 : ℝ) ^ (-(r - s₀)) * normalizedL2On (cube y (r - s₀))
      (fun p ↦ u.toFun p - affineEval c ζ p) ≤ η * vecNorm ζ := by
    have h₁ := mul_le_mul_of_nonneg_right ht₁ hθ.le
    have h₂ := mul_le_mul_of_nonneg_left hlow hη.1.le
    linarith only [hsz, h₁, h₂]
  have hsq := pow_le_pow_left₀ (add_nonneg (mul_nonneg (by positivity) (normalizedL2On_nonneg _ _))
    (mul_nonneg hη.1.le hz)) (add_le_add hsz' le_rfl) 2
  have h := h.trans (mul_le_mul_of_nonneg_left hsq hCW.le)
  have hβ' := mul_le_mul_of_nonneg_right hβη (sq_nonneg (vecNorm ζ))
  refine le_trans ?_ ((h.trans_eq (by ring)).trans hβ')
  rw [mul_inv, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hσw).le
  refine mul_le_mul_of_nonneg_right ?_
    (integral_nonneg fun p ↦ mul_nonneg M.nu_pos.le (vecNormSq_nonneg _))
  have hpos : 0 < (volume (cube y (r - s₀ - 2))).toReal := by rw [chain_volume_cube]; positivity
  exact inv_anti₀ hpos (ENNReal.toReal_mono (compare_cube_domain y (r - s₀)).2.2.1
    (measure_mono (chainA_cube_subset y (by lia))))

/-- **Step 2d for the energy measure `τ_ν` on a block.** In the setting of `exists_block_comparison`,
let `V = x + □_{r+2+b} ⊆ U = z + □_{r+2+b+g} ⊆ D`, `tr 𝕐_Q > 0` and the density condition (e.one0.dens)
`tr 𝕐_U ≤ 2 A₀ tr 𝕐_Q`. With `θ² = σ̄_0 tr 𝕐_Q / σ̄_{r+2}` and `K₀² = 2 A₀ 3^{dg}`, there are a coordinate
vector `e_a` and `ζ` with (e.one0.slope), (e.one0.lower) and, on the windows, (e.one0.close) for
`u = u_0[e_a]`. -/
theorem exists_block_comparison_energy (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcs : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ Cs cz γ₀ : ℝ, 1 ≤ Cs ∧ 0 < cz ∧ γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
      ∀ (β A₀ : ℝ) (g s₀ b₀ : ℕ), 0 < β → 0 < A₀ →
      ∃ (η : ℝ) (b : ℕ) (ε₂ : ℝ), η ∈ Set.Ioc 0 (1 / 2) ∧ b₀ ≤ b ∧ ε₂ ∈ Set.Ioc 0 1 ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ (r : ℤ), r ≤ -2 - b → ∀ (x z : Vec d) (ω : ℤ → ShellField d),
      cube x (r + 2 + b) ⊆ cube z (r + 2 + b + g) → cube z (r + 2 + b + g) ⊆ cube 0 0 →
      (∀ ρ ∈ Finset.Icc (r + 2) (r + 2 + b), cubeError M 0 x ρ (1 / 32) ω ≤ ε₂) →
      cubeError M (r + 2) x (r + 2) (1 / 32) ω ≤ ε₂ →
      0 < Matrix.trace (energyTensor M 0 (cube x r) ω) →
      Matrix.trace (energyTensor M 0 (cube z (r + 2 + b + g)) ω) ≤
        2 * A₀ * Matrix.trace (energyTensor M 0 (cube x r) ω) →
      let θ := Real.sqrt (sigmaBar M 0 * Matrix.trace (energyTensor M 0 (cube x r) ω) /
        sigmaBar M (r + 2))
      ∃ (a : Fin d) (ζ : Vec d), vecNorm ζ ≤ Cs * Real.sqrt (2 * A₀ * 3 ^ (d * g)) * θ ∧
      cz * θ ≤ vecNorm ζ ∧
      ∀ y : Vec d, cube y (r - s₀) ⊆ cube x (r + 2) →
        cubeError M (r - s₀) y (r - s₀) (1 / 32) ω ≤ η →
        skewSize (sigmaBar M (r - s₀)) (r - s₀) (cube y (r - s₀)) (shellBand ω (r - s₀) 0) ≤
          ENNReal.ofReal η →
        (sigmaBar M (r - s₀) * (volume (cube y (r - s₀))).toReal)⁻¹ *
          ∫ p in cube y (r - s₀ - 2), M.nu * vecNormSq (
            solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
              (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1)
              (Pi.single a 1) 0 p -
            solutionGrad (cube y (r - s₀)) (cube_isDomain y (r - s₀)) (coeffField M.nu (r - s₀) ω)
              (coeffField_isUniformlyElliptic M.nu_pos (r - s₀) ω (cube_isDomain y (r - s₀)).2.1)
              ζ 0 p) ≤ β / 16 * vecNorm ζ ^ 2 := by
  obtain ⟨Cs, cz, γ₀, hCs, hcz, hγ₀, H⟩ := exists_block_comparison d hd cstar hcs
  refine ⟨Cs, cz, γ₀, hCs, hcz, hγ₀, fun β A₀ g s₀ b₀ hβ hA₀ ↦ ?_⟩
  obtain ⟨η, b, ε₂, hη, hb, hε, H⟩ := H β (Real.sqrt (2 * A₀ * 3 ^ (d * g))) s₀ b₀ hβ (by positivity)
  refine ⟨η, b, ε₂, hη, hb, hε, ?_⟩
  intro γ M hM hγ r hr x z ω hVU hU hT hT' hpos hdens θ
  have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_neZero d
  have hσ (m : ℤ) : 0 < sigmaBar M m := (Annealed.sigmaBar M m).2
  have hθ : 0 < θ := Real.sqrt_pos.2 (div_pos (mul_pos (hσ 0) hpos) (hσ _))
  have hθ2 : sigmaBar M (r + 2) * θ ^ 2 =
      sigmaBar M 0 * Matrix.trace (energyTensor M 0 (cube x r) ω) := by
    rw [Real.sq_sqrt (div_pos (mul_pos (hσ 0) hpos) (hσ _)).le, mul_div_cancel₀ _ (hσ _).ne']
  let G (a : Fin d) : Vec d → Vec d := solutionGrad (cube 0 0) (cube_isDomain 0 0)
    (coeffField M.nu 0 ω) (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1)
    (Pi.single a 1) 0
  have htr (S : Set (Vec d)) : sigmaBar M 0 * Matrix.trace (energyTensor M 0 S ω) =
      ∑ a, volumeAverage S fun y ↦ M.nu * vecNormSq (G a y) := by
    rw [← Dimension.Local.windowEnergyTensor_zero, Dimension.Local.trace_windowEnergyTensor,
      mul_inv_cancel_left₀ (hσ 0).ne']
  -- the direction with the largest energy on `Q`
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ
    (fun a ↦ volumeAverage (cube x r) fun y ↦ M.nu * vecNormSq (G a y)) Finset.univ_nonempty
  have hQ : sigmaBar M (r + 2) * θ ^ 2 ≤
      d * volumeAverage (cube x r) fun y ↦ M.nu * vecNormSq (G a y) := by
    rw [hθ2, htr]
    refine (Finset.sum_le_card_nsmul _ _ _ ha).trans_eq ?_
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  obtain ⟨u, hu, -, hgr⟩ := extwo_solution (coeffField M.nu 0 ω)
    (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) (Pi.single a 1)
  have hV := hVU.trans hU
  have hVo : IsOpen (cube x (r + 2 + b)) := (cube_isDomain x (r + 2 + b)).1
  have hWV : cube x (r + 2) ⊆ cube x (r + 2 + b) := chainA_cube_subset x (by lia)
  obtain ⟨c, hc⟩ := affineMinimizer_toLp (cube_isDomain x (r + 2))
    ((u.restrict hVo hV).restrict (cube_isDomain x (r + 2)).1 hWV).memL2
  have hcongr {S : Set (Vec d)} (hS : S ⊆ cube 0 0) (F : Vec d → Vec d) :
      ∫ y in S, M.nu * vecNormSq (u.grad y - F y) = ∫ y in S, M.nu * vecNormSq (G a y - F y) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hS hgr] with y hy
    rw [hy]
  have hcongr₀ {S : Set (Vec d)} (hS : S ⊆ cube 0 0) :
      volumeAverage S (fun y ↦ M.nu * vecNormSq (u.grad y)) =
        volumeAverage S fun y ↦ M.nu * vecNormSq (G a y) := by
    have h := hcongr hS 0
    simp only [Pi.zero_apply, sub_zero] at h
    rw [volumeAverage, h, volumeAverage]
  have hnn (F : Vec d → Vec d) (y : Vec d) : 0 ≤ M.nu * vecNormSq (F y) :=
    mul_nonneg M.nu_pos.le (vecNormSq_nonneg _)
  have hen : volumeAverage (cube x (r + 2 + b)) (fun y ↦ M.nu * vecNormSq (u.grad y)) ≤
      Real.sqrt (2 * A₀ * 3 ^ (d * g)) ^ 2 * (sigmaBar M (r + 2) * θ ^ 2) := by
    have hv := Dimension.Local.volume_cube_add_nat z x (r + 2 + b) g
    have hvpos : 0 < (volume (cube x (r + 2 + b))).toReal := by rw [chain_volume_cube]; positivity
    have h := compare_volumeAverage_le hVU le_rfl hvpos hv.le le_rfl (by positivity)
      (f := fun y ↦ M.nu * vecNormSq (u.grad y)) (hnn _)
      ((compare_integrable_vecNormSq (u.grad_memVectorL2.mono_measure
        (Measure.restrict_mono hU le_rfl))).const_mul M.nu) (compare_cube_domain z _).2.2.1
    rw [hcongr₀ hU] at h
    have h₁ : volumeAverage (cube z (r + 2 + b + g)) (fun y ↦ M.nu * vecNormSq (G a y)) ≤
        sigmaBar M 0 * Matrix.trace (energyTensor M 0 (cube z (r + 2 + b + g)) ω) := by
      rw [htr]
      exact Finset.single_le_sum (f := fun a ↦ volumeAverage (cube z (r + 2 + b + g))
        fun y ↦ M.nu * vecNormSq (G a y)) (fun a _ ↦ compare_average_nonneg (hnn _)) (Finset.mem_univ a)
    refine h.trans ((mul_le_mul_of_nonneg_left (h₁.trans
      (mul_le_mul_of_nonneg_left hdens (hσ 0).le)) (by positivity)).trans_eq ?_)
    rw [hθ2, Real.sq_sqrt (by positivity)]
    ring
  have hQ0 : cube x r ⊆ cube 0 0 := (chainA_cube_subset x (by lia)).trans hV
  obtain ⟨h₁, h₂, h₃⟩ := H γ M hM hγ r hr x ω hT hT' (u.restrict hVo hV)
    (Algsuperdiff.Section4.Provider.ExcessDecay.isDivFormWeakSolutionOn_restrict hVo hV hu)
    θ hθ hen (hQ.trans_eq (by rw [← hcongr₀ hQ0]; rfl)) c _ hc
  refine ⟨a, _, h₁, h₂, fun y hy he hq ↦ ?_⟩
  have h := h₃ y hy he hq
  have hS : cube y (r - s₀ - 2) ⊆ cube 0 0 :=
    (chainA_cube_subset y (by lia)).trans (hy.trans (hWV.trans hV))
  rw [← hcongr hS]
  exact h

end ScalarMultifractal.One.Blocks
