module

public import AnomalousScaling.Frozen.Defs.solutionFun
public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Frozen.cube_isDomain
public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Prelim.Defs.Seminorms
public import IntermittentField.Inviscid.Bridge.Diffusivity
public import SpontaneousStochasticity.CutoffRegularity.LiteralDepth
import LagrangianIntermittency.Peclet.Holder.Solution
import LagrangianIntermittency.Peclet.Holder.Tail
import SpontaneousStochasticity.CutoffRegularity.Regularity
import IntermittentField.Inviscid.Bridge.Cutoff
import IntermittentField.Inviscid.Cell.Cover
import IntermittentField.Inviscid.Cell.Div

/-! # The SS Hölder estimate on AZ carriers (`05-peclet.tex:35-46`, `06-floor.tex:15-23`)

`liholder_main` applies SS Propositions 2.2 and 3.12 (`cutoff_regularity`) to the laws of AZ
Definition 2.1: on the regularity event `OmegaReg` (probability one) the AZ field `a_m = ν I + k_m`
is the SS cutoff field (`ivbridge_cutoff_eq`), and `u_m[ξ]` restricted to `y + □_j ⊆ □_m` is an SS
weak solution (`liholder_localSolution`). The scale `X_j(y, α; ν)` is the SS `literalCutoffDepth`;
it does not depend on the cutoff `m ≥ j`. -/

public section

open MeasureTheory AnomalousScaling Homogenization Homogenization.Book.Ch02 SpontaneousStochasticity
open SpontaneousStochasticity.CutoffRegularity IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support

namespace LagrangianIntermittency

/-- The oscillation `‖f - (f)_Q‖_{L̲²(Q)}` depends only on the a.e. class of `f`. -/
theorem liholder_osc_congr {d : ℕ} {Q : Set (Vec d)} {f g : Vec d → ℝ}
    (h : f =ᵐ[volume.restrict Q] g) :
    normalizedL2On Q (fun x ↦ f x - volumeAverage Q f) =
      normalizedL2On Q (fun x ↦ g x - volumeAverage Q g) := by
  have hv : volumeAverage Q f = volumeAverage Q g :=
    congrArg (fun t ↦ (volume Q).toReal⁻¹ * t) (integral_congr_ae h)
  rw [hv]
  generalize volumeAverage Q g = b
  have hint : ∫ y in Q, (f y - b) ^ 2 = ∫ y in Q, (g y - b) ^ 2 :=
    integral_congr_ae (by filter_upwards [h] with y hy; simp only [hy])
  simp only [normalizedL2On, volumeAverage, hint]

/-- Dividing the Hölder bound by `3^{αj}`: the form with `M_j = 3^{-j}‖u-(u)‖_{L̲²}`. -/
private theorem liholder_cell_alg {C E N δ osc a α : ℝ} {j : ℤ}
    (h : (3 : ℝ) ^ (α * (j : ℝ)) * |a| ≤ C * E * N * δ) (hN : N = (3 : ℝ) ^ j * osc) :
    |a| ≤ C * E * ((3 : ℝ) ^ ((1 - α) * (j : ℝ)) * osc) * δ := by
  have h3 : (3 : ℝ) ^ ((1 - α) * (j : ℝ)) * (3 : ℝ) ^ (α * (j : ℝ)) = (3 : ℝ) ^ j := by
    rw [← Real.rpow_add (by norm_num), ← add_mul, sub_add_cancel, one_mul, Real.rpow_intCast]
  have hp : 0 < (3 : ℝ) ^ (α * (j : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  refine le_of_mul_le_mul_left ?_ hp
  calc _ ≤ C * E * N * δ := h
    _ = _ := by rw [hN, ← h3]; ring

private theorem liholder_cube_mono {d : ℕ} (y : Vec d) (j : ℤ) : cube y (j - 1) ⊆ cube y j := by
  intro x hx
  rw [mem_cube_iff_norm_sub_lt] at hx ⊢
  exact hx.trans_le (by gcongr <;> norm_num)

/-- **The scale separation, Hölder estimate and exponential moment of SS on AZ carriers.**
For `d`, `c*` there are `kC, C₁` and `C_reg ≥ 1`, `γ_SS ≤ 1/32` with `C_reg √γ_SS ≤ 1/4` such that for
every law `M` of Definition 2.1 with `γ ≤ γ_SS`, every `j ∈ ℤ` and `α ∈ (0, 1 - C_reg √γ]`, the SS
depth `X y = literalCutoffDepth … C₁ α kC j y` (the minimal scale separation `X_j(y, α; ν)` of the
cube `y + □_j`, `ν = M.nu`) satisfies:
* `X y` is measurable and stationary: `X (y + v) = X y ∘ translateSequence v`;
* (e.floor.tail) `P[X y ≥ N] ≤ C_reg exp(-(1-α)²(N - C_reg)/(C_reg γ))` for `N ∈ ℕ`
  (for `y = 0`, `j = m`, this is `P[Z_m(α) ≥ N]`);
* (e.pe.holder), (e.floor.max) for every `y`, every `m ≥ j` with `y + □_j ⊆ □_m`, almost surely,
  for every `ξ`: `u = u_m[ξ] = solutionFun (cube 0 m)` has a representative `v`, continuous on
  `y + □_{j-1}`, with `3^{αj} |v x - v z| ≤ C_reg 3^{(1-α)X/2} ‖u - (u)_{y+□_j}‖_{L̲²} |x - z|^α`;
  the second form divides by `3^{αj}` and writes `‖u - (u)‖_{L̲²} = 3^j M_j` with the cell
  oscillation `M_j = cubeOscillation`, so that (e.pe.cell) is the case `α = 1/2`, `j = n + 3`,
  `y = latticePt n z`, where `cubeOscillation … = chainOscillation M m ξ n z (n + 3) ω`;
* (e.pe.expmoment) for `α = 1/2` and `0 ≤ λ ≤ (8 C_reg γ)⁻¹`:
  `E[e^{λ X}] ≤ (1 + C_reg) e^{λ k_reg}` with `k_reg = ⌈C_reg⌉ + 1` (expectation as a lower integral). -/
theorem liholder_main (d : ℕ) [NeZero d] (cstar : ℝ) (hc : 0 < cstar) :
    ∃ (kC : ℕ) (C1 Creg γSS : ℝ), 11 ≤ kC ∧ 2 ≤ C1 ∧ 1 ≤ Creg ∧ 0 < γSS ∧ γSS ≤ 1 / 32 ∧
      Creg * Real.sqrt γSS ≤ 1 / 4 ∧
      ∀ γ : ℝ, γ ≤ γSS → ∀ M : ABKModel d, ∀ hM : IsShellModel M γ cstar,
        ∀ (j : ℤ) (α : ℝ), 0 < α → α ≤ 1 - Creg * Real.sqrt γ →
          let hP := ivbridge_shellLaw M hM hc
          let X := fun y ↦ literalCutoffDepth hP ⟨M.nu, M.nu_pos⟩ C1 α kC j y
          (∀ y, Measurable (X y)) ∧
          (∀ y v ω, X (y + v) ω = X y (ShellField.translateSequence v ω)) ∧
          (∀ y (N : ℕ), M.P.toMeasure {ω | N ≤ X y ω} ≤ ENNReal.ofReal (Creg * Real.exp
              (-((1 - α) ^ 2 * ((N : ℝ) - Creg)) / (Creg * γ)))) ∧
          (∀ y m, j ≤ m → cube y j ⊆ cube (0 : Vec d) m → ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d,
            let u := TwoLevel.solutionFun (cube (0 : Vec d) m) (cube_isDomain 0 m)
              (coeffField M.nu m ω)
              (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0
            ∃ v : Vec d → ℝ, ContinuousOn v (cube y (j - 1)) ∧
              v =ᵐ[volume.restrict (cube y (j - 1))] u ∧
              ∀ x ∈ cube y (j - 1), ∀ z ∈ cube y (j - 1),
                (3 : ℝ) ^ (α * (j : ℝ)) * |v x - v z| ≤ Creg * (3 : ℝ) ^ ((1 - α) * (X y ω : ℝ) / 2) *
                  normalizedL2On (cube y j) (fun x ↦ u x - volumeAverage (cube y j) u) *
                    vecNorm (x - z) ^ α ∧
                |v x - v z| ≤ Creg * (3 : ℝ) ^ ((1 - α) * (X y ω : ℝ) / 2) *
                  ((3 : ℝ) ^ ((1 - α) * (j : ℝ)) * cubeOscillation (cube y j) j u) *
                    vecNorm (x - z) ^ α) ∧
          (α = 1 / 2 → ∀ y (lam : ℝ), 0 ≤ lam → lam ≤ (8 * Creg * γ)⁻¹ →
            ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * X y ω)) ∂M.P.toMeasure ≤
              ENNReal.ofReal ((1 + Creg) * Real.exp (lam * ((⌈Creg⌉₊ + 1 : ℕ) : ℝ)))) := by
  obtain ⟨kC, C1, Creg, γ0, hkC, hC1, hCreg, hγ0, hγ32, hcap, hmain⟩ := cutoff_regularity d cstar hc
  refine ⟨kC, C1, Creg, γ0, hkC, hC1, hCreg, hγ0, hγ32, hcap, ?_⟩
  intro γ hγ M hM j α hα hα1
  obtain rfl : M.gamma = γ := hM.1
  intro hP X
  have key := fun y ↦ hmain hP hγ j y ⟨M.nu, M.nu_pos⟩ α hα hα1
  refine ⟨fun y ↦ (key y).2.2.1, fun y v ω ↦ (key y).2.2.2.1 v ω,
    fun y N ↦ (key y).2.2.2.2.1 N, fun y m hjm hsub ↦ ?_, fun hα2 y lam h0 hl ↦ ?_⟩
  swap
  · subst hα2
    exact liholder_expMoment_of_tail M.P.toMeasure (hX := (key y).2.2.1)
      hCreg M.shellPrefix.gamma_pos (fun N ↦ (key y).2.2.2.2.1 N) h0 hl
  filter_upwards [(key y).2.2.2.2.2] with ω ⟨hjE, hj, H⟩ ξ
  intro u
  obtain ⟨w, hw, hwu⟩ := liholder_localSolution M.nu_pos m j y hsub ω ξ
  have hdata : Holdercut.holdercutDataSeminorm (openCube y ((3 : ℝ) ^ j)) (0 : Vec d → Vec d) < ⊤ := by
    simp [Holdercut.holdercutDataSeminorm]
  have hγpos : 0 < M.gamma := M.shellPrefix.gamma_pos
  have hsol : IsDivFormWeakSolutionOn (fun x ↦ M.nu • (1 : Mat d) + (1 : ℝ) •
      (Cutoff.cutoff m (Gauge.cutoffSampleOfOmegaReg hγpos ⟨ω, hj⟩)).toFun x)
      (openCube y ((3 : ℝ) ^ j)) w 0 := by
    have : (coeffField M.nu m ω).toFun = fun x ↦ M.nu • (1 : Mat d) + (1 : ℝ) •
        (Cutoff.cutoff m (Gauge.cutoffSampleOfOmegaReg hγpos ⟨ω, hj⟩)).toFun x := by
      refine funext fun x ↦ ?_
      rw [one_smul]
      exact (ivbridge_coeffField_split M.nu m ω x).trans
        (congrArg _ (ivbridge_cutoff_eq M hγpos hj m x))
    rwa [this] at hw
  obtain ⟨⟨v, hva, hvc, -, hv⟩, -⟩ := H true (some m) (by simpa using hjm) 0 hdata w hsol _
    (Or.inl rfl)
  have hQ : cube y j = openCube y ((3 : ℝ) ^ j) := ivcell_cube_eq_openCube y j
  have hQ' : cube y (j - 1) = openCube y ((3 : ℝ) ^ (j - 1)) := ivcell_cube_eq_openCube y (j - 1)
  have hVQ : openCube y ((3 : ℝ) ^ (j - 1)) ⊆ openCube y ((3 : ℝ) ^ j) :=
    hQ' ▸ hQ ▸ liholder_cube_mono y j
  have hzero : Holdercut.holdercutDataSeminorm (openCube y ((3 : ℝ) ^ j)) (0 : Vec d → Vec d) = 0 := by
    simp [Holdercut.holdercutDataSeminorm]
  have hva' : v =ᵐ[volume.restrict (openCube y ((3 : ℝ) ^ (j - 1)))] u := by
    rw [Set.inter_eq_left.mpr hVQ] at hva
    exact hva.trans (ae_restrict_of_ae_restrict_of_subset (hQ ▸ hVQ) hwu)
  have hosc : normalizedL2On (cube y j) (fun x ↦ u x - volumeAverage (cube y j) u) =
      Holdercut.holdercutEstimateDatum j y (effectiveDiffusivity M.P hP j ⟨M.nu, M.nu_pos⟩ : ℝ)
        w.toFun 0 := by
    rw [Holdercut.holdercutEstimateDatum, hzero, hQ]
    simp only [ENNReal.toReal_zero, mul_zero, add_zero, Classical.normalizedCubeOscillation]
    have hr : volume.restrict (cube y j) = volume.restrict (openCube y ((3 : ℝ) ^ j)) := by
      rw [hQ]
    exact (liholder_osc_congr (by rw [← hr]; exact hwu)).symm
  rw [hQ']
  refine ⟨v, hvc, hva', fun x hx z hz ↦ ?_⟩
  rw [← ivcell_euclideanDist_eq]
  have h1 := hv x hx z hz
  rw [← hosc] at h1
  refine ⟨h1, liholder_cell_alg (osc := cubeOscillation (cube y j) j u) h1 ?_⟩
  rw [cubeOscillation, ← mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, one_mul]

end LagrangianIntermittency
