module

public import AnomalousScaling.Prelim.Defs.Weighted
public import AnomalousScaling.Exports.ABKCellP3
public import SpontaneousStochasticity.Perturb.DivergenceBound

/-!
# The divergence of the skew difference field on a cube

`sections/07-inviscid.tex:86`: for the skew field `δk = k_0 - k_n` and a convex open set `U` one has
`‖∇·δk‖_{L^∞(U)} ≤ C 3^{-n} H` and `[∇·δk]_{C^{0,1}(U)} ≤ C 3^{-2n} H`, where
`H = σ · skewSize σ n U δk = 3^n ‖∇δk‖_{L^∞(U)} + 3^{2n} ‖∇²δk‖_{L^∞(U)}`. For a `C²` field the
essential suprema over an open set are pointwise suprema.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section5.Support
open Algsuperdiff.Section3.Provider.BadEvents
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ}

/-- A continuous function bounded almost everywhere on an open set is bounded everywhere on it. -/
private theorem ivcell_le_of_ae {f : Vec d → ℝ} (hf : Continuous f) {U : Set (Vec d)}
    (hU : IsOpen U) {c : ℝ} (h : ∀ᵐ x ∂volume.restrict U, f x ≤ c) : ∀ x ∈ U, f x ≤ c := by
  intro x hx
  by_contra hlt
  rw [not_le] at hlt
  have hae := (ae_restrict_iff' hU.measurableSet).1 h
  have hopen : IsOpen (U ∩ {y | c < f y}) := hU.inter (isOpen_lt continuous_const hf)
  have hpos : 0 < volume (U ∩ {y | c < f y}) := hopen.measure_pos volume ⟨x, hx, hlt⟩
  refine hpos.ne' (measure_mono_null ?_ (ae_iff.1 hae))
  intro y hy h
  exact absurd (h hy.1) (not_le.2 hy.2)

/-- The two essential suprema of `skewSize` bound the first and second derivatives of `K`
pointwise on the open set `U`. -/
theorem ivcell_deriv_bounds {K : Vec d → Mat d} (hK : ContDiff ℝ 2 K) {σ : ℝ} (hσ : 0 < σ) (n : ℤ)
    {U : Set (Vec d)} (hU : IsOpen U) (hfin : skewSize σ n U K ≠ ⊤) :
    (∀ x ∈ U, (3 : ℝ) ^ n * ShellField.matrixDerivativeNorm (fderiv ℝ K x) ≤
        σ * (skewSize σ n U K).toReal) ∧
    ∀ x ∈ U, (3 : ℝ) ^ (2 * n) * ShellField.matrixSecondDerivativeNorm (fderiv ℝ (fderiv ℝ K) x) ≤
        σ * (skewSize σ n U K).toReal := by
  set S := skewSize σ n U K with hS
  have hS' : S = ENNReal.ofReal σ⁻¹ * (ENNReal.ofReal ((3 : ℝ) ^ n) *
      essSup (fun x ↦ ENNReal.ofReal (Algsuperdiff.Frozen.Section24.matrixDerivativeNorm
        (fderiv ℝ K x))) (volume.restrict U) + ENNReal.ofReal ((3 : ℝ) ^ (2 * n)) *
      essSup (fun x ↦ ENNReal.ofReal (Algsuperdiff.Frozen.Section24.matrixSecondDerivativeNorm
        (fderiv ℝ (fderiv ℝ K) x))) (volume.restrict U)) := rfl
  have hσ' : 0 < σ⁻¹ := inv_pos.2 hσ
  have h1 : ∀ᵐ x ∂volume.restrict U, ENNReal.ofReal (ShellField.matrixDerivativeNorm (fderiv ℝ K x)) ≤
      essSup (fun x ↦ ENNReal.ofReal (Algsuperdiff.Frozen.Section24.matrixDerivativeNorm
        (fderiv ℝ K x))) (volume.restrict U) := by
    filter_upwards [ae_le_essSup (μ := volume.restrict U)
      (f := fun x ↦ ENNReal.ofReal (Algsuperdiff.Frozen.Section24.matrixDerivativeNorm
        (fderiv ℝ K x)))] with x hx
    exact (ENNReal.ofReal_le_ofReal (frozen_matrixDerivativeNorm_eq _).ge).trans hx
  have h2 : ∀ᵐ x ∂volume.restrict U,
      ENNReal.ofReal (ShellField.matrixSecondDerivativeNorm (fderiv ℝ (fderiv ℝ K) x)) ≤
      essSup (fun x ↦ ENNReal.ofReal (Algsuperdiff.Frozen.Section24.matrixSecondDerivativeNorm
        (fderiv ℝ (fderiv ℝ K) x))) (volume.restrict U) := by
    filter_upwards [ae_le_essSup (μ := volume.restrict U)
      (f := fun x ↦ ENNReal.ofReal (Algsuperdiff.Frozen.Section24.matrixSecondDerivativeNorm
        (fderiv ℝ (fderiv ℝ K) x)))] with x hx
    exact (ENNReal.ofReal_le_ofReal (frozen_matrixSecondDerivativeNorm_eq _).ge).trans hx
  have hc1 : Continuous fun x ↦ ShellField.matrixDerivativeNorm (fderiv ℝ K x) :=
    ShellField.matrixDerivativeNorm_continuous.comp (hK.continuous_fderiv (by norm_num))
  have hc2 : Continuous fun x ↦ ShellField.matrixSecondDerivativeNorm (fderiv ℝ (fderiv ℝ K) x) :=
    ShellField.matrixSecondDerivativeNorm_continuous.comp
      ((hK.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num))
  refine ⟨?_, ?_⟩
  · have := ivcell_le_of_ae (f := fun x ↦ σ⁻¹ * ((3 : ℝ) ^ n *
      ShellField.matrixDerivativeNorm (fderiv ℝ K x))) (by fun_prop) hU (c := S.toReal) ?_
    · intro x hx
      have := this x hx
      have h3 := mul_le_mul_of_nonneg_left this hσ.le
      rwa [← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul] at h3
    · filter_upwards [h1] with x hx
      rw [← ENNReal.ofReal_le_iff_le_toReal hfin, hS']
      rw [ENNReal.ofReal_mul hσ'.le, ENNReal.ofReal_mul (by positivity)]
      gcongr
      exact le_self_add.trans' (by gcongr)
  · have := ivcell_le_of_ae (f := fun x ↦ σ⁻¹ * ((3 : ℝ) ^ (2 * n) *
      ShellField.matrixSecondDerivativeNorm (fderiv ℝ (fderiv ℝ K) x))) (by fun_prop) hU
      (c := S.toReal) ?_
    · intro x hx
      have := this x hx
      have h3 := mul_le_mul_of_nonneg_left this hσ.le
      rwa [← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul] at h3
    · filter_upwards [h2] with x hx
      rw [← ENNReal.ofReal_le_iff_le_toReal hfin, hS']
      rw [ENNReal.ofReal_mul hσ'.le, ENNReal.ofReal_mul (by positivity)]
      gcongr
      exact le_add_self.trans' (by gcongr)

theorem ivcell_euclideanDist_eq (x y : Vec d) : euclideanDist x y = vecNorm (x - y) := by
  rw [← sq_eq_sq₀ (euclideanDist_nonneg _ _) (vecNorm_nonneg _), euclideanDist_sq,
    vecNorm_sq_eq_vecNormSq]

/-- **(e.inv.cell), the bound on the divergence of the perturbation**: with `H = σ · skewSize`,
`|∇·K| ≤ d² 3^{-n} H` and `∇·K` is `d⁵ 3^{-2n} H`-Lipschitz on the convex open set `U`. -/
theorem ivcell_div_bounds [NeZero d] {K : Vec d → Mat d} (hK : ContDiff ℝ 2 K) {σ : ℝ} (hσ : 0 < σ) (n : ℤ)
    {U : Set (Vec d)} (hU : IsOpen U) (hUc : Convex ℝ U) (hfin : skewSize σ n U K ≠ ⊤) :
    (∀ x ∈ U, ‖HilbertVec.ofVec (matFieldDiv K x)‖ ≤
      (d : ℝ) ^ 2 * (3 : ℝ) ^ (-n) * (σ * (skewSize σ n U K).toReal)) ∧
    ∀ x ∈ U, ∀ y ∈ U, ‖HilbertVec.ofVec (matFieldDiv K x) - HilbertVec.ofVec (matFieldDiv K y)‖ ≤
      (d : ℝ) ^ 5 * (3 : ℝ) ^ (-(2 * n)) * (σ * (skewSize σ n U K).toReal) * euclideanDist x y := by
  obtain ⟨h1, h2⟩ := ivcell_deriv_bounds hK hσ n hU hfin
  set H := σ * (skewSize σ n U K).toReal with hH
  have hK1 : ContDiffOn ℝ 1 K (closure U) := (hK.of_le (by norm_num)).contDiffOn
  obtain ⟨hd1, hd2⟩ := SpontaneousStochasticity.Perturb.perturb_matFieldDiv_bounds hU hK1
  have hfd (x : Vec d) (hx : x ∈ U) :
      fderivWithin ℝ K (closure U) x = fderiv ℝ K x :=
    fderivWithin_of_mem_nhds (Filter.mem_of_superset (hU.mem_nhds hx) subset_closure)
  have h3 : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  have hdn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hD (x : Vec d) (hx : x ∈ U) : ShellField.matrixDerivativeNorm (fderiv ℝ K x) ≤
      (3 : ℝ) ^ (-n) * H := by
    rw [zpow_neg, le_inv_mul_iff₀ h3]
    exact (h1 x hx).trans' (by rw [mul_comm])
  have hD2 (x : Vec d) (hx : x ∈ U) : ShellField.matrixSecondDerivativeNorm
      (fderiv ℝ (fderiv ℝ K) x) ≤ (3 : ℝ) ^ (-(2 * n)) * H := by
    rw [zpow_neg, le_inv_mul_iff₀ (by positivity)]
    exact (h2 x hx).trans' (by rw [mul_comm])
  have hK2 : ContDiff ℝ 1 (fderiv ℝ K) := hK.fderiv_right (m := 1) (by norm_num)
  refine ⟨fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · refine (hd1 x hx).trans ?_
    rw [hfd x hx]
    calc (d : ℝ) ^ 2 * ShellField.matrixDerivativeNorm (fderiv ℝ K x)
        ≤ (d : ℝ) ^ 2 * ((3 : ℝ) ^ (-n) * H) := by gcongr; exact hD x hx
      _ = _ := by ring
  · refine (hd2 x hx y hy).trans ?_
    rw [hfd x hx, hfd y hy]
    have hmv := hUc.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fderiv ℝ K) (f' := fderiv ℝ (fderiv ℝ K))
      (C := (d : ℝ) * ((3 : ℝ) ^ (-(2 * n)) * H))
      (fun w _ ↦ ((hK2.differentiable (by norm_num)) w).hasFDerivAt.hasFDerivWithinAt)
      (fun w hw ↦ (norm_le_dim_mul_matrixSecondDerivativeNorm _).trans (by gcongr; exact hD2 w hw)) hy hx
    calc (d : ℝ) ^ 2 * ShellField.matrixDerivativeNorm (fderiv ℝ K x - fderiv ℝ K y)
        ≤ (d : ℝ) ^ 2 * ((d : ℝ) ^ 2 * ‖fderiv ℝ K x - fderiv ℝ K y‖) := by
          gcongr; exact ShellField.matrixDerivativeNorm_le_sq_mul_norm _
      _ ≤ (d : ℝ) ^ 2 * ((d : ℝ) ^ 2 * ((d : ℝ) * ((3 : ℝ) ^ (-(2 * n)) * H) * ‖x - y‖)) := by
          gcongr
          exact hmv
      _ ≤ (d : ℝ) ^ 2 * ((d : ℝ) ^ 2 * ((d : ℝ) * ((3 : ℝ) ^ (-(2 * n)) * H) * euclideanDist x y)) := by
          rw [ivcell_euclideanDist_eq]
          gcongr
          exact ShellField.norm_vec_le_vecNorm _
      _ = _ := by ring

end IntermittentField
