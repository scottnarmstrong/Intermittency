module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Prelim.Defs.Seminorms
public import IntermittentField.Frozen.Defs.chainOscillation
public import IntermittentField.Frozen.Defs.cubeError
public import IntermittentField.Frozen.Defs.cubeMatrix
public import LagrangianIntermittency.Frozen.Defs.continuousSolution
import AnomalousScaling.Block.Defect12.Indicator
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.A2.ChildPointwise
import AnomalousScaling.Weighted.Base.CellFlux
import IntermittentField.Frozen.eq_cubeMatrix_iff
import LagrangianIntermittency.Affine.Harmonic.Replacement
import LagrangianIntermittency.Affine.Harmonic.Sup
import LagrangianIntermittency.Paths.Measurable.Solution
import LagrangianIntermittency.Sobolev.Square.Equation

/-! # The affine function around a cell (`11-law.tex:13-21`)

`affHarm_remainder` is (e.law.remainder) for one environment `ω` and one cell `Q = y + □_n`, with
`V = y + □_{n+K}` and `j = n + 3K`: the error of `u = u_m[ξ]` relative to the affine function with
gradient `𝔹_Q ξ` on `V`. The only probabilistic input, the Hölder bound of `u` on `P_{j-1}`, is a
hypothesis with an arbitrary constant `H`; `affHarm_holder_of_rep` converts into it the almost sure
estimate of `liholder_main` (where `H = C_reg 3^{X/4}`). `affHarm_chainOscillation` identifies the
oscillations `M_l(Q)` with `chainOscillation`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise

namespace LagrangianIntermittency.Affine

variable {d : ℕ}

/-- The oscillations of the continuous representative on the cubes `3^n z + □_l ⊆ □_m` are the
quantities `M_l` of *The intermittent field* (`chainOscillation`). -/
theorem affHarm_chainOscillation [NeZero d] (M : ABKModel d) (m : ℤ) (ξ : Vec d) (n : ℤ)
    (z : Fin d → ℤ) (l : ℤ) (ω : ℤ → ShellField d) (h : cube (latticePt n z) l ⊆ cube 0 m) :
    cubeOscillation (cube (latticePt n z) l) l (continuousSolution M m ξ ω) =
      chainOscillation M m ξ n z l ω :=
  TwoLevel.twoLevel_cubeOscillation_congr l (ae_restrict_of_ae_restrict_of_subset h
    (Paths.isContinuousRep_continuousSolution M m ξ ω).2.2)

/-- **Transfer of the Hölder estimate to `continuousSolution`.** If some representative `v` of
`u_m[ξ]`, continuous on `P_{j-1} = y + □_{j-1}`, satisfies there the estimate of `liholder_main`
at `α = 1/2` with constant `H`, then so does the continuous representative `u`, with
`M_j = 3^{-j}‖u - (u)‖_{L̲²(P_j)}` computed from `u`. -/
theorem affHarm_holder_of_rep [NeZero d] (M : ABKModel d) (m : ℤ) (ξ : Vec d)
    (ω : ℤ → ShellField d) (y : Vec d) (j : ℤ) (H : ℝ) (hj : cube y j ⊆ cube 0 m)
    (h : ∃ v : Vec d → ℝ, ContinuousOn v (cube y (j - 1)) ∧
      v =ᵐ[volume.restrict (cube y (j - 1))] TwoLevel.solutionFun (cube (0 : Vec d) m)
        (cube_isDomain 0 m) (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0 ∧
      ∀ x ∈ cube y (j - 1), ∀ z ∈ cube y (j - 1),
        |v x - v z| ≤ H * ((3 : ℝ) ^ ((1 - 1 / 2) * (j : ℝ)) * cubeOscillation (cube y j) j
          (TwoLevel.solutionFun (cube (0 : Vec d) m) (cube_isDomain 0 m) (coeffField M.nu m ω)
            (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0)) *
          vecNorm (x - z) ^ (1 / 2 : ℝ)) :
    ∀ x ∈ cube y (j - 1), ∀ z ∈ cube y (j - 1),
      |continuousSolution M m ξ ω x - continuousSolution M m ξ ω z| ≤
        H * ((3 : ℝ) ^ ((j : ℝ) / 2) *
          cubeOscillation (cube y j) j (continuousSolution M m ξ ω)) *
          vecNorm (x - z) ^ (1 / 2 : ℝ) := by
  obtain ⟨v, hvc, hvae, hv⟩ := h
  have hu := Paths.isContinuousRep_continuousSolution M m ξ ω
  have hsub : cube y (j - 1) ⊆ cube (0 : Vec d) m :=
    (compare_cube_mono y (by omega : j - 1 ≤ j)).trans hj
  have heq : Set.EqOn v (continuousSolution M m ξ ω) (cube y (j - 1)) :=
    Measure.eqOn_open_of_ae_eq (hvae.trans (ae_restrict_of_ae_restrict_of_subset hsub hu.2.2.symm))
      (cube_isDomain y (j - 1)).1 hvc hu.1.continuousOn
  have hosc := TwoLevel.twoLevel_cubeOscillation_congr j
    (ae_restrict_of_ae_restrict_of_subset hj hu.2.2)
  intro x hx z hz
  rw [← heq hx, ← heq hz, hosc, show (j : ℝ) / 2 = (1 - 1 / 2) * (j : ℝ) by ring]
  exact hv x hx z hz

/-- `|f x - f z| ≤ d B ‖x - z‖` (sup norm) on a convex set where all `|∂_i f| ≤ B`. -/
private theorem affHarm_lipschitz {s : Set (Vec d)} (hs : Convex ℝ s) {f : Vec d → ℝ}
    (hf : Differentiable ℝ f) {B : ℝ} (hB : ∀ p ∈ s, ∀ i, |fderiv ℝ f p (basisVec i)| ≤ B)
    {x z : Vec d} (hx : x ∈ s) (hz : z ∈ s) : |f x - f z| ≤ d * B * ‖x - z‖ := by
  refine hs.norm_image_sub_le_of_norm_fderiv_le (fun p _ ↦ hf p) (fun p hp ↦ ?_) hz hx
  refine (norm_clm_le_sum_basisVec_apply _).trans ((Finset.sum_le_sum fun i _ ↦
    (Real.norm_eq_abs _).trans_le (hB p hp i)).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem affHarm_norm_sub_lt {x x' y : Vec d} {k : ℤ} (hx : x ∈ cube y k)
    (hx' : x' ∈ cube y k) : ‖x - x'‖ < (3 : ℝ) ^ k := by
  rw [mem_cube_iff_norm_sub_lt] at hx hx'
  have := norm_sub_le_norm_sub_add_norm_sub x y x'
  rw [norm_sub_rev y] at this
  linarith

/-- `|v · w| ≤ d A B` for `|v_i| ≤ A`, `|w_i| ≤ B`. -/
private theorem affHarm_abs_vecDot_le {v w : Vec d} {A B : ℝ} (hv : ∀ i, |v i| ≤ A)
    (hw : ∀ i, |w i| ≤ B) : |vecDot v w| ≤ d * (A * B) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ i : Fin d, |v i * w i| ≤ A * B := fun i ↦ by
    rw [abs_mul]
    exact mul_le_mul (hv i) (hw i) (abs_nonneg _) ((abs_nonneg _).trans (hv i))
  refine (Finset.sum_le_sum fun i _ ↦ this i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **(e.law.remainder)**, `11-law.tex:19-21`. There are `C` and `γ₀ > 0`, depending only on `d` and
`c*`, such that the following holds for every law with `γ ≤ γ₀`, all integers `m, n` and `K ≥ 1`,
with `j = n + 3K`, `P_l = y + □_l` and `P_{j+2} ⊆ □_m`, every `ω`, `ξ` and `H ≥ 1`. Let
`u = u_m[ξ]` satisfy the Hölder bound `3^{-j/2}[u]_{C^{0,1/2}(P_{j-1})} ≤ H M_j`. With
`M_l = 3^{-l}‖u - (u)_{P_l}‖_{L̲²(P_l)}`, `a = C ℰ_j (1+ℰ_{j+2})² M_{j+2}` (the bound for `a_w`) and
`μ = M_{j+2} + a`, for all `x, x' ∈ V = P_{n+K}`,
`3^{-n}|u x - u x' - 𝔹_Qξ·(x-x')| ≤ C (3^{4K} a^{1/(d+1)} (a + Hμ)^{d/(d+1)} + 3^{-K} μ)`. -/
theorem affHarm_remainder (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ C γ₀ : ℝ, 0 ≤ C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar →
      haveI : NeZero d := ⟨by omega⟩
      ∀ (m n K : ℤ), 1 ≤ K → ∀ y : Vec d, cube y (n + 3 * K + 2) ⊆ cube 0 m →
      ∀ (ω : ℤ → ShellField d) (ξ : Vec d) (H : ℝ), 1 ≤ H →
      let j := n + 3 * K
      let u := continuousSolution M m ξ ω
      (∀ x ∈ cube y (j - 1), ∀ z ∈ cube y (j - 1),
        |u x - u z| ≤ H * ((3 : ℝ) ^ ((j : ℝ) / 2) * cubeOscillation (cube y j) j u) *
          vecNorm (x - z) ^ (1 / 2 : ℝ)) →
      let N := cubeOscillation (cube y (j + 2)) (j + 2) u
      let a := C * cubeError M m y j (1 / 32) ω * (1 + cubeError M m y (j + 2) (1 / 32) ω) ^ 2 * N
      let μ := N + a
      ∀ x ∈ cube y (n + K), ∀ x' ∈ cube y (n + K),
        (3 : ℝ) ^ (-n) *
            |u x - u x' - vecDot (matVecMul (cubeMatrix M.nu_pos m 0 (cube y n) ω) ξ) (x - x')| ≤
          C * ((3 : ℝ) ^ (4 * K) * a ^ (1 / ((d : ℝ) + 1)) *
              (a + H * μ) ^ ((d : ℝ) / ((d : ℝ) + 1)) + (3 : ℝ) ^ (-K) * μ) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C₁, γ₀, hC₁, hγ₀, hharm⟩ := affHarm_harmonic d hd cstar hc
  obtain ⟨Cs, hCs, hsup⟩ := affHarm_sup d
  set L : ℝ := (3 : ℝ) ^ (d + 2) + d * C₁ with hLdef
  have hL0 : 0 ≤ L := by positivity
  set A : ℝ := Cs * (1 + L) with hAdef
  have hA0 : 0 ≤ A := mul_nonneg hCs (by linarith)
  set C : ℝ := max (C₁ ^ 2) (max ((2 + 2 * d) * A) (d ^ 2 * C₁)) with hCdef
  have hCa : C₁ ^ 2 ≤ C := le_max_left _ _
  have hCs' : (2 + 2 * d) * A ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCμ : (d : ℝ) ^ 2 * C₁ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC0 : 0 ≤ C := (sq_nonneg _).trans hCa
  refine ⟨C, γ₀, hC0, hγ₀, fun γ hγ hγle M hM m n K hK y hsub ω ξ H hH ↦ ?_⟩
  intro j u hHol N a μ x hx x' hx'
  have h3 : (3 : ℝ) ≠ 0 := by norm_num
  have h3j : (0 : ℝ) < (3 : ℝ) ^ j := zpow_pos (by norm_num) _
  obtain ⟨h, v, hrep⟩ := hharm γ hγ hγle M hM m j y hsub ω ξ
  obtain ⟨-, -, hX, haw, hvs, hvae, hvg, hv1, hv2⟩ := hrep
  set aw : ℝ := (3 : ℝ) ^ (-j) * normalizedL2On (cube y j) (fun p ↦ u p - h.toFun p) with hawdef
  have haw0 : 0 ≤ aw := mul_nonneg (zpow_nonneg (by norm_num) _) (normalizedL2On_nonneg _ _)
  have hN0 : 0 ≤ N := mul_nonneg (zpow_nonneg (by norm_num) _) (normalizedL2On_nonneg _ _)
  have hE (l : ℤ) : 0 ≤ cubeError M m y l (1 / 32) ω := by
    unfold cubeError
    exact homogErrorS_nonneg (by norm_num) ..
  have hawa : aw ≤ a := by
    refine haw.trans ?_
    refine (mul_le_mul_of_nonneg_left hX (mul_nonneg hC₁ (hE j))).trans ?_
    calc _ = C₁ ^ 2 * cubeError M m y j (1 / 32) ω *
          (1 + cubeError M m y (j + 2) (1 / 32) ω) ^ 2 * N := by ring
      _ ≤ a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCa (hE j)) (sq_nonneg _)) hN0
  have ha0 : 0 ≤ a := haw0.trans hawa
  have hμ0 : 0 ≤ μ := add_nonneg hN0 ha0
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  -- gradient bounds in terms of `μ`
  have hμw : C₁ * (N + aw) ≤ C₁ * μ := mul_le_mul_of_nonneg_left (add_le_add le_rfl hawa) hC₁
  have hconv (k : ℤ) : Convex ℝ (cube y k) := by
    rw [Block.blk_cube_eq_ball]
    exact convex_ball _ _
  have hvd : Differentiable ℝ v := hvs.differentiable (by simp)
  have hj1 : cube y (j - 1) ⊆ cube y (j + 2) := compare_cube_mono y (by omega)
  have hj0 : cube y j ⊆ cube y (j + 2) := compare_cube_mono y (by omega)
  have hP1j : cube y (j - 1) ⊆ cube y j := compare_cube_mono y (by omega)
  have hVP2 : cube y (n + K) ⊆ cube y (j - 2) := compare_cube_mono y (by omega)
  have hP21 : cube y (j - 2) ⊆ cube y (j - 1) := compare_cube_mono y (by omega)
  have hQV : cube y n ⊆ cube y (n + K) := compare_cube_mono y (by omega)
  have hV1 : cube y (n + K) ⊆ cube y (j - 1) := hVP2.trans hP21
  have hQ1 : cube y n ⊆ cube y (j - 1) := hQV.trans hV1
  have h1U : cube y (j - 1) ⊆ cube (0 : Vec d) m := hj1.trans hsub
  have hQU : cube y n ⊆ cube (0 : Vec d) m := hQ1.trans h1U
  obtain ⟨W, hWu, hWg, -⟩ := Sobolev.ljsq_exists_h1 M m ξ ω
  have hu := Paths.isContinuousRep_continuousSolution M m ξ ω
  set w : Vec d → ℝ := fun p ↦ u p - v p with hwdef
  have hwae : w =ᵐ[volume.restrict (cube y (j - 1))] fun p ↦ u p - h.toFun p :=
    hvae.mono fun p hp ↦ by simp only [hwdef, hp]
  -- Hölder bound for `w` on `P_{j-1}`
  set b : ℝ := L * (H * μ) with hbdef
  have hb0 : 0 ≤ b := mul_nonneg hL0 (mul_nonneg hH0 hμ0)
  have huL : MemLp u 2 (volume.restrict (cube y (j + 2))) := by
    have := (W.restrict (cube_isDomain y (j + 2)).1 hsub).memL2
    rwa [show (W.restrict (cube_isDomain y (j + 2)).1 hsub).toFun = u from hWu] at this
  have hMj : cubeOscillation (cube y j) j u ≤ (3 : ℝ) ^ (d + 2) * N :=
    affHarm_oscillation_child y j huL
  have hwHol : ∀ p ∈ cube y (j - 1), ∀ q ∈ cube y (j - 1),
      |w p - w q| ≤ (3 : ℝ) ^ ((j : ℝ) / 2) * b * vecNorm (p - q) ^ (1 / 2 : ℝ) := by
    intro p hp q hq
    set r : ℝ := vecNorm (p - q) ^ (1 / 2 : ℝ) with hr
    set s : ℝ := (3 : ℝ) ^ ((j : ℝ) / 2) with hs
    have hr0 : 0 ≤ r := Real.rpow_nonneg (vecNorm_nonneg _) _
    have hs0 : 0 ≤ s := Real.rpow_nonneg (by norm_num) _
    have hnorm : ‖p - q‖ ≤ s * r := by
      have h1 : ‖p - q‖ ≤ vecNorm (p - q) :=
        (pi_norm_le_iff_of_nonneg (vecNorm_nonneg _)).2 fun i ↦
          compare_abs_le_vecNorm (p - q) i
      have h2 : ‖p - q‖ ≤ (3 : ℝ) ^ j :=
        (affHarm_norm_sub_lt hp hq).le.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
      have e1 : ‖p - q‖ = ‖p - q‖ ^ (1 / 2 : ℝ) * ‖p - q‖ ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt (norm_nonneg _)]
      have e2 : ((3 : ℝ) ^ j) ^ (1 / 2 : ℝ) = s := by
        rw [hs, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num), mul_one_div]
      rw [e1, ← e2]
      exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) h2 (by norm_num))
        (Real.rpow_le_rpow (norm_nonneg _) h1 (by norm_num)) (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg h3j.le _)
    have huu : |u p - u q| ≤ H * (s * ((3 : ℝ) ^ (d + 2) * μ)) * r :=
      (hHol p hp q hq).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hMj.trans (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right ha0) (by positivity))) hs0) hH0) hr0)
    have hvv : |v p - v q| ≤ d * (C₁ * μ) * (s * r) :=
      (affHarm_lipschitz (hconv (j - 1)) hvd (fun z hz i ↦ (hv1 z hz i).trans hμw) hp hq).trans
        (mul_le_mul_of_nonneg_left hnorm (by positivity))
    have hvv' : |v p - v q| ≤ d * C₁ * (s * (H * μ)) * r := by
      refine hvv.trans ?_
      have : (d : ℝ) * (C₁ * μ) * (s * r) = d * C₁ * (s * (1 * μ)) * r := by ring
      rw [this]
      gcongr
    have e : w p - w q = (u p - u q) - (v p - v q) := by simp only [hwdef]; ring
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add huu hvv').trans_eq ?_)
    rw [hbdef, hLdef]
    ring
  -- (e.law.sup)
  set S : ℝ := a ^ (1 / ((d : ℝ) + 1)) * (a + H * μ) ^ ((d : ℝ) / ((d : ℝ) + 1)) with hSdef
  have hS0 : 0 ≤ S := mul_nonneg (Real.rpow_nonneg ha0 _)
    (Real.rpow_nonneg (add_nonneg ha0 (mul_nonneg hH0 hμ0)) _)
  set s : ℝ := (3 : ℝ) ^ j * (A * S) with hsdef
  have hwsup : ∀ p ∈ cube y (j - 2), |w p| ≤ s := by
    intro p hp
    have hw₀ : MemLp (fun q ↦ u q - h.toFun q) 2 (volume.restrict (cube y j)) :=
      (huL.mono_measure (Measure.restrict_mono hj0 le_rfl)).sub h.memL2
    have key := hsup y j w (fun q ↦ u q - h.toFun q) a b hw₀ hwae ha0 hb0 hawa hwHol p hp
    have hexp : 0 ≤ (d : ℝ) / ((d : ℝ) + 1) := by positivity
    have hHμ : 0 ≤ H * μ := mul_nonneg hH0 hμ0
    have hab : (a + b) ^ ((d : ℝ) / ((d : ℝ) + 1)) ≤
        (1 + L) * (a + H * μ) ^ ((d : ℝ) / ((d : ℝ) + 1)) := by
      have h1 : a + b ≤ (1 + L) * (a + H * μ) := by
        rw [hbdef]
        nlinarith only [mul_nonneg hL0 ha0, hHμ]
      refine (Real.rpow_le_rpow (add_nonneg ha0 hb0) h1 hexp).trans ?_
      rw [Real.mul_rpow (by linarith) (add_nonneg ha0 hHμ)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (add_nonneg ha0 hHμ) _)
      refine (Real.rpow_le_rpow_of_exponent_le (by linarith)
        (show (d : ℝ) / ((d : ℝ) + 1) ≤ 1 by
          rw [div_le_one (by positivity)]; linarith)).trans_eq (Real.rpow_one _)
    have h2 : (3 : ℝ) ^ (-j) * |w p| ≤ A * S := by
      refine key.trans ?_
      calc Cs * a ^ (1 / ((d : ℝ) + 1)) * (a + b) ^ ((d : ℝ) / ((d : ℝ) + 1))
          ≤ Cs * a ^ (1 / ((d : ℝ) + 1)) *
              ((1 + L) * (a + H * μ) ^ ((d : ℝ) / ((d : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hab (mul_nonneg hCs (Real.rpow_nonneg ha0 _))
        _ = A * S := by rw [hAdef, hSdef]; ring
    rwa [zpow_neg, inv_mul_le_iff₀ h3j] at h2
  have hs0 : 0 ≤ s := mul_nonneg h3j.le (mul_nonneg hA0 hS0)
  -- the face bound for `∇w = ∇u - ∇h` on `Q`
  set wH : H1Function (cube y (j - 1)) :=
    W.restrict (cube_isDomain y (j - 1)).1 h1U - h.restrict (cube_isDomain y (j - 1)).1 hP1j
    with hwH
  have hwHfun : wH.toFun = fun p ↦ u p - h.toFun p := by
    funext p
    rw [hwH, H1Function.sub_toFun]
    change W.toFun p - h.toFun p = _
    rw [hWu]
  have hface : ∀ i, |volumeAverage (cube y n) fun p ↦ wH.grad p i| ≤ 2 * s * (3 : ℝ) ^ (-n) := by
    intro i
    refine Weighted.abs_volumeAverage_grad_le_of_ae_cellBound
      (wH.restrict (cube_isDomain y n).1 hQ1) 0 hs0 ?_ i
    change ∀ᵐ p ∂volume.restrict (cube y n), |wH.toFun p - 0| ≤ s
    rw [hwHfun]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hQ1 hwae,
      ae_restrict_mem (cube_isDomain y n).1.measurableSet] with p hp hpQ
    rw [sub_zero, ← hp]
    exact hwsup p (hVP2 (hQV hpQ))
  set B : Vec d := matVecMul (cubeMatrix M.nu_pos m 0 (cube y n) ω) ξ with hBdef
  set g : Vec d := fun i ↦ volumeAverage (cube y n) fun p ↦ fderiv ℝ v p (basisVec i) with hgdef
  have hQfin : IsFiniteMeasure (volume.restrict (cube y n)) :=
    isFiniteMeasure_restrict.2 (compare_cube_domain y n).2.2.1
  have hQ0 : (volume (cube y n)).toReal ≠ 0 := by
    rw [(compare_cube_domain y n).2.2.2]; positivity
  have hdc (i : Fin d) : Continuous fun p ↦ fderiv ℝ v p (basisVec i) :=
    (hvs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hQint (i : Fin d) :
      IntegrableOn (fun p ↦ fderiv ℝ v p (basisVec i)) (cube y n) := by
    have hcpt : IsCompact (Metric.closedBall y ((3 : ℝ) ^ n / 2)) := isCompact_closedBall _ _
    refine ((hdc i).continuousOn.integrableOn_compact hcpt).mono_set ?_
    rw [Block.blk_cube_eq_ball]
    exact Metric.ball_subset_closedBall
  have hBg : ∀ i, |g i - B i| ≤ 2 * s * (3 : ℝ) ^ (-n) := by
    intro i
    have hBi : B i = volumeAverage (cube y n) fun p ↦ W.grad p i := by
      have e : B = cubeAverage M.nu_pos m 0 ω (cube y n) ξ :=
        (eq_cubeMatrix_iff M.nu_pos m 0 (cube y n) (cube_isDomain y n) hQU ω _).1 rfl ξ
      rw [e]
      show volumeAverage (cube y n) (fun p ↦ solutionGrad (cube 0 m) (cube_isDomain 0 m)
        (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0 p i) = _
      unfold volumeAverage
      simp only [hWg]
    have hgi : g i = volumeAverage (cube y n) fun p ↦ h.grad p i := by
      simp only [hgdef]
      unfold volumeAverage
      rw [integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hQ1 hvg).mono fun p hp ↦ hp i)]
    have hWi : IntegrableOn (fun p ↦ W.grad p i) (cube y n) := by
      have : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) m)) :=
        isFiniteMeasure_restrict.2 (compare_cube_domain 0 m).2.2.1
      exact IntegrableOn.mono_set ((W.gradMemL2 i).integrable one_le_two) hQU
    have hhi : IntegrableOn (fun p ↦ h.grad p i) (cube y n) :=
      (hQint i).congr ((ae_restrict_of_ae_restrict_of_subset hQ1 hvg).mono fun p hp ↦ hp i)
    have e : (fun p ↦ wH.grad p i) = (fun p ↦ W.grad p i) - fun p ↦ h.grad p i := by
      funext p
      rw [hwH, H1Function.sub_grad]
      rfl
    have := hface i
    rw [e, volumeAverage_sub hWi hhi, ← hBi, ← hgi, abs_sub_comm] at this
    exact this
  -- `|∇v - (∇v)_Q|` on `V`
  set δ : ℝ := d * (C₁ * μ * (3 : ℝ) ^ (-j)) * (3 : ℝ) ^ (n + K) with hδdef
  have hδ : ∀ z ∈ cube y (n + K), ∀ i, |fderiv ℝ v z (basisVec i) - g i| ≤ δ := by
    intro z hz i
    have hd2 : Differentiable ℝ fun p ↦ fderiv ℝ v p (basisVec i) :=
      ((hvs.fderiv_right (m := (⊤ : ℕ∞)) le_rfl).clm_apply contDiff_const).differentiable (by simp)
    have hlip : ∀ q ∈ cube y n,
        |fderiv ℝ v z (basisVec i) - fderiv ℝ v q (basisVec i)| ≤ δ := by
      intro q hq
      have h2 : ∀ p ∈ cube y (j - 2), ∀ k,
          |fderiv ℝ (fun p ↦ fderiv ℝ v p (basisVec i)) p (basisVec k)| ≤
            C₁ * μ * (3 : ℝ) ^ (-j) := by
        intro p hp k
        rw [zpow_neg, ← div_eq_mul_inv, le_div_iff₀ h3j, mul_comm]
        exact (hv2 p (hP21 hp) i k).trans hμw
      refine (affHarm_lipschitz (hconv (j - 2)) hd2 h2 (hVP2 hz) (hVP2 (hQV hq))).trans ?_
      exact mul_le_mul_of_nonneg_left (affHarm_norm_sub_lt hz (hQV hq)).le (by positivity)
    have hint : IntegrableOn
        (fun q ↦ fderiv ℝ v z (basisVec i) - fderiv ℝ v q (basisVec i)) (cube y n) :=
      (integrable_const _).sub (hQint i)
    have e : fderiv ℝ v z (basisVec i) - g i = volumeAverage (cube y n)
        fun q ↦ fderiv ℝ v z (basisVec i) - fderiv ℝ v q (basisVec i) := by
      change _ = volumeAverage (cube y n) ((fun _ ↦ fderiv ℝ v z (basisVec i)) -
        fun q ↦ fderiv ℝ v q (basisVec i))
      rw [volumeAverage_sub (integrable_const _) (hQint i), volumeAverage_const hQ0]
    have hV : 0 < (volume (cube y n)).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg hQ0.symm
    rw [e, volumeAverage, abs_mul, abs_inv, abs_of_pos hV, inv_mul_le_iff₀ hV,
      ← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (C := δ)
      (compare_cube_domain y n).2.2.1.lt_top fun q hq ↦ hlip q hq).trans_eq ?_
    rw [measureReal_def, mul_comm]
  -- assembly
  have hxx : ‖x - x'‖ ≤ (3 : ℝ) ^ (n + K) := (affHarm_norm_sub_lt hx hx').le
  have hmid : |(v x - vecDot g x) - (v x' - vecDot g x')| ≤ d * δ * (3 : ℝ) ^ (n + K) := by
    set ℓ : Vec d →L[ℝ] ℝ := ∑ i : Fin d, g i • ContinuousLinearMap.proj i with hℓ
    have hℓa : ∀ p : Vec d, ℓ p = vecDot g p := fun p ↦ by simp [hℓ, vecDot]
    have hφd : Differentiable ℝ fun p ↦ v p - ℓ p := hvd.sub ℓ.differentiable
    have hφ : ∀ p ∈ cube y (n + K), ∀ i,
        |fderiv ℝ (fun p ↦ v p - ℓ p) p (basisVec i)| ≤ δ := by
      intro p hp i
      have e : fderiv ℝ (fun p ↦ v p - ℓ p) p = fderiv ℝ v p - ℓ :=
        ((hvd p).hasFDerivAt.sub ℓ.hasFDerivAt).fderiv
      rw [e, sub_apply, hℓa]
      have : vecDot g (basisVec i) = g i := by
        simp [vecDot, basisVec, Pi.single_apply]
      rw [this]
      exact hδ p hp i
    have := affHarm_lipschitz (hconv (n + K)) hφd hφ hx hx'
    simp only [hℓa] at this
    exact this.trans (mul_le_mul_of_nonneg_left hxx
      (mul_nonneg (Nat.cast_nonneg _) (by positivity)))
  have hlast : |vecDot (g - B) (x - x')| ≤
      d * ((2 * s * (3 : ℝ) ^ (-n)) * (3 : ℝ) ^ (n + K)) :=
    affHarm_abs_vecDot_le hBg fun i ↦ by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm (x - x') i).trans hxx
  have htot : |u x - u x' - vecDot B (x - x')| ≤
      2 * s + d * δ * (3 : ℝ) ^ (n + K) +
        d * ((2 * s * (3 : ℝ) ^ (-n)) * (3 : ℝ) ^ (n + K)) := by
    have e : u x - u x' - vecDot B (x - x') =
        (w x - w x') + ((v x - vecDot g x) - (v x' - vecDot g x')) + vecDot (g - B) (x - x') := by
      have : vecDot (g - B) (x - x') = vecDot g x - vecDot g x' - vecDot B (x - x') := by
        simp only [vecDot, Pi.sub_apply, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [this]
      simp only [hwdef]
      ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ hmid)) hlast)
    refine (abs_sub _ _).trans ?_
    rw [two_mul]
    exact add_le_add (hwsup x (hVP2 hx)) (hwsup x' (hVP2 hx'))
  -- powers of `3`
  set t : ℝ := (3 : ℝ) ^ K with ht
  set τ : ℝ := (3 : ℝ) ^ n with hτ
  have ht1 : 1 ≤ t := one_le_zpow₀ (by norm_num) (by omega)
  have hτ0 : 0 < τ := zpow_pos (by norm_num) _
  have e1 : (3 : ℝ) ^ (n + K) = τ * t := zpow_add₀ h3 _ _
  have e2 : (3 : ℝ) ^ j = τ * t ^ 3 := by
    rw [show j = n + K + K + K by omega, zpow_add₀ h3, zpow_add₀ h3, zpow_add₀ h3]
    ring
  have e3 : (3 : ℝ) ^ (4 * K) = t ^ 4 := by
    rw [mul_comm, zpow_mul]
    rfl
  have e4 : (3 : ℝ) ^ (-n) = τ⁻¹ := zpow_neg _ _
  have e5 : (3 : ℝ) ^ (-K) = t⁻¹ := zpow_neg _ _
  have e6 : (3 : ℝ) ^ (-j) = (τ * t ^ 3)⁻¹ := by rw [zpow_neg, e2]
  have hAS : 0 ≤ A * S := mul_nonneg hA0 hS0
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hfin : τ⁻¹ * (2 * s + d * δ * (τ * t) + d * ((2 * s * τ⁻¹) * (τ * t))) =
      (2 * t ^ 3 + 2 * d * t ^ 4) * (A * S) + (d ^ 2 * C₁) * (t⁻¹ * μ) := by
    rw [hsdef, hδdef, e1, e2, e6]
    field_simp
    ring
  rw [e1, e4] at htot
  rw [e3, e4, e5]
  refine (mul_le_mul_of_nonneg_left htot (inv_nonneg.2 hτ0.le)).trans ?_
  rw [hfin, mul_add C, show t ^ 4 * a ^ (1 / ((d : ℝ) + 1)) *
    (a + H * μ) ^ ((d : ℝ) / ((d : ℝ) + 1)) = t ^ 4 * S by rw [hSdef]; ring]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right hCμ (mul_nonneg (inv_nonneg.2 ht0.le) hμ0))
  have h34 : t ^ 3 ≤ t ^ 4 := pow_le_pow_right₀ ht1 (by norm_num)
  calc (2 * t ^ 3 + 2 * d * t ^ 4) * (A * S) ≤ ((2 + 2 * d) * t ^ 4) * (A * S) :=
        mul_le_mul_of_nonneg_right (by linarith only [h34]) hAS
    _ = ((2 + 2 * d) * A) * (t ^ 4 * S) := by ring
    _ ≤ C * (t ^ 4 * S) :=
        mul_le_mul_of_nonneg_right hCs' (mul_nonneg (pow_nonneg ht0.le _) hS0)

end LagrangianIntermittency.Affine
