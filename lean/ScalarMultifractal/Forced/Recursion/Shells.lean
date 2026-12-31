module

public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.TwoLevel.Defs.ShellBand
public import AnomalousScaling.Weighted.Defs.ShellSums
public import ScalarMultifractal.Dimension.Local.Setting.Objects
public import ScalarMultifractal.Forced.Comparison.Stream
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Weighted.Shells.Tails
import IntermittentField.Exponents.Projections.ShellBudget
import IntermittentField.Exponents.Projections.ShellWeights
import ScalarMultifractal.ExceptionalLeaves.UpperShells
import ScalarMultifractal.Thin.Block.Shells

/-! # The shells above the unit scale (Proposition 13.6(c))

Source: `sections/14-forced.tex:243`. For the root cell `I₀ = z + □_{-2}` let
`κ̄_z = ∑_{k ≥ 1} 3^{-(1-γ)k} ζ_k`, with `ζ_k` the size of the shell `k` on a neighbourhood of
`z + □_0`. It has a Gaussian moment, and `Z_I ≤ Z⁺_I + d^{3/2} 3^{(1-γ)(l+2)} κ̄_z` for the cells
`I ⊆ I₀` of scale `l ≤ -4`. In the source `ζ_k` is the size on `z + □_k`; here it is the size on a
fixed neighbourhood, for which AZ has the moments. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField
  Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.TwoLevel AnomalousScaling.Weighted IntermittentField
open ScalarMultifractal.Dimension.Local
open scoped ENNReal Matrix.Norms.Elementwise

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- The window `z + □_0` around the root cell `z + □_{-2}`, `z = 3^{-2} i`. -/
@[expose] noncomputable def rootWindow (i : Fin d → ℤ) : Root.Window d where
  rot := 1
  centre := latticePt (-2) i
  scale := 0
  centre_mem := ⟨i, rfl⟩

/-- `κ̄_z = ∑_{k ≥ 1} 3^{-(1-γ)k} ζ_k`, the size of the shells above the unit scale at the root
cell. -/
@[expose] noncomputable def farShellSum (γ : ℝ) (i : Fin d → ℤ) (ω : ℤ → ShellField d) : ℝ :=
  ∑' k : {k : ℤ // 0 < k}, (3 : ℝ) ^ (-((1 - γ) * (k : ℝ))) * windowShellSize γ k (rootWindow i)
    (ω k)

/-- The series `κ̄_z` converges. -/
@[expose] def HasFarShellSum (γ : ℝ) (i : Fin d → ℤ) (ω : ℤ → ShellField d) : Prop :=
  Summable fun k : {k : ℤ // 0 < k} ↦ (3 : ℝ) ^ (-((1 - γ) * (k : ℝ))) * windowShellSize γ k
    (rootWindow i) (ω k)

theorem farShellSum_nonneg (γ : ℝ) (i : Fin d → ℤ) (ω : ℤ → ShellField d) : 0 ≤ farShellSum γ i ω :=
  tsum_nonneg fun _ ↦ mul_nonneg (by positivity) (windowShellSize_nonneg _ _ _ _)

/-- The shells `1, …, K` contribute at most `κ̄_z`. -/
theorem windowShellSum_le_farShellSum {γ : ℝ} {i : Fin d → ℤ} {ω : ℤ → ShellField d}
    (h : HasFarShellSum γ i ω)
    (K : ℤ) : windowShellSum γ K (rootWindow i) ω ≤ farShellSum γ i ω := by
  let e : Finset.Ioc 0 K ↪ {k : ℤ // 0 < k} :=
    ⟨fun k ↦ ⟨k.1, (Finset.mem_Ioc.1 k.2).1⟩, fun a b hab ↦ Subtype.ext (Subtype.mk.inj hab)⟩
  have hs := h.sum_le_tsum (Finset.univ.map e) fun _ _ ↦ mul_nonneg (by positivity)
    (windowShellSize_nonneg _ _ _ _)
  refine le_of_eq_of_le ?_ hs
  rw [Finset.sum_map, windowShellSum]
  change ∑ k ∈ Finset.Ioc 0 K, (3 : ℝ) ^ (-((1 - γ) * ((k : ℝ) - ((0 : ℤ) : ℝ)))) * _ = _
  simp only [Int.cast_zero, sub_zero]
  exact (Finset.sum_coe_sort (Finset.Ioc 0 K) fun k : ℤ ↦
    (3 : ℝ) ^ (-((1 - γ) * (k : ℝ))) * windowShellSize γ k (rootWindow i) (ω k)).symm

/-- **The Gaussian moment of `κ̄_z`**: `E exp(c κ̄_z²) ≤ 2` with `c = c(d) > 0`, and the series
converges a.s. -/
theorem farShellSum_gaussian (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (M : ABKModel d) (i : Fin d → ℤ),
      (∀ᵐ ω ∂M.P.toMeasure, HasFarShellSum M.gamma i ω) ∧ AEMeasurable (farShellSum M.gamma i)
        M.P.toMeasure ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp (c * farShellSum M.gamma i ω ^ 2)) ∂M.P.toMeasure ≤ 2 := by
  obtain ⟨c, hc, -, H⟩ := windowShellSum_gaussian d
  refine ⟨c, hc, fun M i ↦ ?_⟩
  have hw := exproj_shell_weights 0 M.shellPrefix.gamma_le_quarter
  simp only [neg_mul, sub_zero] at hw
  obtain ⟨h₁, h₂⟩ := (H M (rootWindow i)).1 (fun k ↦ (3 : ℝ) ^ (-((1 - M.gamma) * (k.1 : ℝ))))
    (fun _ ↦ by positivity) hw.1 hw.2
  refine ⟨h₁, ?_, h₂⟩
  have hm (k : {k : ℤ // 0 < k}) : Measurable fun ω : ℤ → ShellField d ↦
      (3 : ℝ) ^ (-((1 - M.gamma) * (k : ℝ))) * windowShellSize M.gamma k (rootWindow i) (ω k) :=
    ((measurable_windowShellSize _ _ _).comp (measurable_pi_apply k.1)).const_mul _
  refine ⟨fun ω ↦ (∑' k : {k : ℤ // 0 < k}, ENNReal.ofReal ((3 : ℝ) ^ (-((1 - M.gamma) * (k : ℝ))) *
    windowShellSize M.gamma k (rootWindow i) (ω k))).toReal,
    (Measurable.tsum fun k ↦ (hm k).ennreal_ofReal).ennreal_toReal, ?_⟩
  filter_upwards [h₁] with ω hω
  have h := ENNReal.ofReal_tsum_of_nonneg (fun k : {k : ℤ // 0 < k} ↦ mul_nonneg (by positivity)
    (windowShellSize_nonneg M.gamma k (rootWindow i) (ω k))) hω
  exact (ENNReal.toReal_ofReal (farShellSum_nonneg _ _ _)).symm.trans (congrArg ENNReal.toReal h)

/-- `x + □_{l+2} ⊆ z + □_0` for the cells `x + □_l` of `z + □_{-2}`, `l ≤ -4`. -/
private theorem cell_window_subset {i v : Fin d → ℤ} {l : ℤ} (hl : l ≤ -4)
    (hv : latticePt l v ∈ cube (latticePt (-2) i) (-2)) :
    cube (latticePt l v) (l + 2) ⊆ cube (latticePt (-2) i) 0 := fun y hy ↦ by
  rw [mem_cube_iff_norm_sub_lt] at hy hv ⊢
  have h₁ : (3 : ℝ) ^ (l + 2) ≤ 3 ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by lia)
  have h₂ := norm_sub_le_norm_sub_add_norm_sub y (latticePt l v) (latticePt (-2) i)
  norm_num at h₁ hv ⊢
  linarith only [h₁, h₂, hy, hv]

private theorem cube_subset_nbhd [NeZero d] (i : Fin d → ℤ) :
    cube (latticePt (-2) i) 0 ⊆ (rootWindow i).nbhd (Root.rhoC d + 3) := fun y hy ↦ by
  have hr : 0 < Root.rhoC d + 3 := by unfold Root.rhoC Root.rho2; positivity
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos d))
  refine ⟨y, ?_, ?_⟩
  · change y ∈ rotCube (1 : Mat d) _ _
    rwa [compare_rotCube_one]
  · rw [sub_self, vecNorm, WithLp.toLp_zero, norm_zero]
    positivity

/-- The size on `z + □_0` of the shells `1, …, K`. -/
private theorem skewSize_farShells_le [NeZero d] (γ : ℝ) (i : Fin d → ℤ) {K : ℤ} (hK : 0 ≤ K)
    (ω : ℤ → ShellField d) :
    skewSize ((3 : ℝ) ^ (γ * ((0 : ℤ) : ℝ))) 0 (cube (latticePt (-2) i) 0) (shellBand ω 0 K) ≤
      ENNReal.ofReal (windowShellSum γ K (rootWindow i) ω) := by
  have hD := cube_isDomain (latticePt (-2) i) 0
  have h := exproj_skewSize_discount_le (σ := (3 : ℝ) ^ (γ * ((0 : ℤ) : ℝ))) (by positivity) γ hK
    hD.1.measurableSet hD.2.1 (compare_cube_domain (latticePt (-2) i) 0).1.convex ω
  simp only [inv_mul_cancel₀ (show (3 : ℝ) ^ (γ * ((0 : ℤ) : ℝ)) ≠ 0 by positivity), one_mul] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have hS (f : Vec d → ℝ) (hf : Continuous f) (h0 : ∀ y, 0 ≤ f y) :
      sSup (f '' cube (latticePt (-2) i) 0) ≤ sSup (f '' (rootWindow i).nbhd (Root.rhoC d + 3)) :=
    Real.sSup_le (fun _ ⟨y, hy, h⟩ ↦ h ▸ le_csSup (bddAbove_image_nbhd hf _ _)
      (Set.mem_image_of_mem _ (cube_subset_nbhd i hy))) (Real.sSup_nonneg fun _ ⟨y, _, h⟩ ↦
        h ▸ h0 y)
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul (le_of_eq ?_) (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (hS _ ?_ fun _ ↦ matrixDerivativeNorm_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left (hS _ ?_ fun _ ↦ matrixSecondDerivativeNorm_nonneg _) (by
        positivity)))
      (by positivity)) ?_ (by positivity)
  · change _ = (3 : ℝ) ^ (-((1 - γ) * ((k : ℝ) - ((0 : ℤ) : ℝ))))
    push_cast
    rw [neg_mul]
  · exact matrixDerivativeNorm_continuous.comp (ω k).deriv.continuous
  · exact matrixSecondDerivativeNorm_continuous.comp (ω k).secondDeriv.continuous
  · refine mul_nonneg (by positivity)
      (add_nonneg (mul_nonneg (by positivity) ?_) (mul_nonneg (by positivity) ?_))
    · exact Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ matrixDerivativeNorm_nonneg _
    · exact Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ matrixSecondDerivativeNorm_nonneg _

/-- `Z_I ≤ Z⁺_I + d^{3/2} 3^{(1-γ)(l+2)} κ̄_z`, for a cell `I = x + □_l` of `z + □_{-2}`, `l ≤ -4`,
and the shells up to a scale `K ≥ 0`. -/
theorem shellFieldSize_le [NeZero d] (γ : ℝ) {i v : Fin d → ℤ} {l K : ℤ} (hl : l ≤ -4) (hK : 0 ≤ K)
    (hv : latticePt l v ∈ cube (latticePt (-2) i) (-2)) (ω : ℤ → ShellField d) :
    shellFieldSize γ (latticePt l v) l (shellBand ω (l + 2) K) ≤
      upperShellSize γ (latticePt l v) l ω +
      (d : ℝ) ^ (3 / 2 : ℝ) * (3 : ℝ) ^ ((1 - γ) * ((l + 2 : ℤ) : ℝ)) * windowShellSum γ K
        (rootWindow i) ω := by
  have hC (a b : ℤ) : ContDiff ℝ 2 (shellBand ω a b) :=
    contDiff_pi.2 fun i ↦ contDiff_pi.2 fun j ↦ contDiff_shellBand ω a b i j
  have hsplit : shellBand ω (l + 2) K = fun y ↦ shellBand ω (l + 2) 0 y + shellBand ω 0 K y :=
    funext fun y ↦ by
    simp only [shellBand]
    abel
  have hX := windowShellSum_nonneg γ K (rootWindow i) ω
  have hfin := (ofReal_upperShellSize γ (latticePt l v) (by lia : l + 2 ≤ 0) ω).1
  have h₁ := Thin.Block.skewSize_add_le (σ := (3 : ℝ) ^ (γ * ((l + 2 : ℤ) : ℝ))) (l := l + 2)
    (U := cube (latticePt l v) (l + 2)) (hC (l + 2) 0) (hC 0 K)
  have h₂ :=
    (Thin.Block.skewSize_descend_le (γ := γ) (by lia : l + 2 ≤ 0) (cell_window_subset hl hv)
    (shellBand ω 0 K)).trans (mul_le_mul' le_rfl (skewSize_farShells_le γ i hK ω))
  rw [← ENNReal.ofReal_mul (by positivity)] at h₂
  have h₃ := h₁.trans (add_le_add le_rfl h₂)
  rw [← hsplit] at h₃
  have h₄ := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, ENNReal.ofReal_ne_top⟩) h₃
  rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)] at h₄
  refine (mul_le_mul_of_nonneg_left h₄ (by positivity)).trans_eq ?_
  rw [mul_add, upperShellSize, mul_assoc ((d : ℝ) ^ (3 / 2 : ℝ)),
    show -((1 - γ) * (((0 : ℤ) : ℝ) - ((l + 2 : ℤ) : ℝ))) = (1 - γ) * ((l + 2 : ℤ) : ℝ) by
      push_cast; ring]

end ScalarMultifractal.Forced
