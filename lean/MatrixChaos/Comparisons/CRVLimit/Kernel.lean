module

public import MatrixChaos.Comparisons.CRVTwoPoint.Psi
public import MatrixChaos.Frozen.Defs.IsCRVData
import MatrixChaos.Comparisons.CRVTwoPoint.Limit
import MatrixChaos.Separable.KernelEst.Integrability
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Bounds of the kernels `K`, `K_ε` of [CRV13]

`e^{|K_ε(z)|}` and `e^{|K(z)|}` are at most `C (|z| ∧ 1)^{-g_*}`, uniformly in `ε`; the function
`(x, y) ↦ Ψ(K(x - y))` is therefore integrable on `A × A` for bounded `A` if `g_* < d`. Its
integral `crvLimitMoment` is the limiting second moment. -/

public section

open MeasureTheory Filter Topology Metric Set

namespace MatrixChaos.Comparisons

variable {d : ℕ} {θ gstar L : ℝ} {K : EuclideanSpace ℝ (Fin d) → ℝ}
  {Keps : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}

/-- The limiting second moment `∬_{A × A} Ψ(K(x - y)) dx dy`. -/
@[expose] noncomputable def crvLimitMoment (θ : ℝ) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∫ p in A ×ˢ A, crvPsi d θ (K (p.1 - p.2))

theorem measurable_crvK (h : IsCRVData θ gstar L K Keps) : Measurable K := by
  obtain ⟨g, hg, -, hK⟩ := h.exists_g
  have e : K = fun z => if z ∈ ({0} : Set (EuclideanSpace ℝ (Fin d))) then K 0 else
      gstar * max (Real.log (L / ‖z‖)) 0 + g z := by
    funext z
    split_ifs with hz
    · rw [mem_singleton_iff.1 hz]
    · exact hK z hz
  have := hg.measurable
  rw [e]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)

private theorem exp_sub_log_eq (M g : ℝ) {r : ℝ} (hr : 0 < r) :
    Real.exp (M - g * Real.log r) = Real.exp M * r ^ (-g) := by
  rw [Real.rpow_def_of_pos hr, ← Real.exp_add]
  congr 1
  ring

/-- `e^{|K(z)|} ≤ C (|z| ∧ 1)^{-g_*}`, and the same for `K_ε`, uniformly in `ε`, if
`|K_ε(z)| ≤ K_ε(0)`. -/
theorem exists_exp_crvK_le (h : IsCRVData θ gstar L K Keps) : ∃ C : ℝ, 0 < C ∧ ∀ z, z ≠ 0 →
    Real.exp |K z| ≤ C * (min ‖z‖ 1) ^ (-gstar) ∧
    ∀ ε ∈ Ioo 0 L, |Keps ε z| ≤ Keps ε 0 →
      Real.exp |Keps ε z| ≤ C * (min ‖z‖ 1) ^ (-gstar) := by
  obtain ⟨g, -, ⟨B, hB⟩, hK⟩ := h.exists_g
  have hg := h.gstar_pos
  have hL := h.L_pos
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  refine ⟨Real.exp (gstar * (|Real.log L| + 1) + B), Real.exp_pos _, fun z hz => ?_⟩
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hm : 0 < min ‖z‖ 1 := lt_min hr one_pos
  have hm1 : Real.log (min ‖z‖ 1) ≤ 0 := Real.log_nonpos hm.le (min_le_right _ _)
  have hm2 : Real.log (min ‖z‖ 1) ≤ Real.log ‖z‖ := Real.log_le_log hm (min_le_left _ _)
  have hK1 : Real.exp |K z| ≤ Real.exp (gstar * (|Real.log L| + 1) + B) *
      (min ‖z‖ 1) ^ (-gstar) := by
    rw [← exp_sub_log_eq _ _ hm, Real.exp_le_exp, hK z hz]
    have h1 : max (Real.log (L / ‖z‖)) 0 ≤ |Real.log L| + 1 - Real.log (min ‖z‖ 1) := by
      rw [Real.log_div hL.ne' hr.ne']
      exact max_le (by linarith [le_abs_self (Real.log L)])
        (by linarith [abs_nonneg (Real.log L)])
    have h2 := mul_le_mul_of_nonneg_left h1 hg.le
    have h3 := abs_add_le (gstar * max (Real.log (L / ‖z‖)) 0) (g z)
    rw [abs_of_nonneg (mul_nonneg hg.le (le_max_right _ _))] at h3
    linarith [hB z]
  refine ⟨hK1, fun ε hε hle => ?_⟩
  rcases lt_or_ge ε ‖z‖ with hz1 | hz1
  · rwa [h.Keps_eq ε hε z hz1]
  · rw [← exp_sub_log_eq _ _ hm, Real.exp_le_exp]
    refine hle.trans ?_
    rw [h.Keps_zero ε hε, Real.log_div hL.ne' hε.1.ne']
    have h1 : Real.log L - Real.log ε + 1 ≤ |Real.log L| + 1 - Real.log (min ‖z‖ 1) := by
      linarith [le_abs_self (Real.log L), Real.log_le_log hr hz1]
    linarith [mul_le_mul_of_nonneg_left h1 hg.le]

/-- The dominating function is integrable on `A × A` for bounded `A`. -/
theorem integrableOn_crvBound (hd : 2 ≤ d) (hg : gstar < d) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : Bornology.IsBounded A) (C : ℝ) :
    IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      C * (min ‖p.1 - p.2‖ 1) ^ (-gstar)) (A ×ˢ A) :=
  ((Separable.integrableOn_min_norm_sub_rpow_neg (by omega) hA.isCompact_closure hg).mono_set
    (prod_mono subset_closure subset_closure)).const_mul C

/-- `Ψ(k) ≤ C e^{|k|}`. -/
theorem exists_crvPsi_le (hd : 2 ≤ d) (hθ : θ ∈ Ioc (-1 : ℝ) (1 / ((d : ℝ) - 1))) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, crvPsi d θ k ≤ C * Real.exp |k| := by
  obtain ⟨C, hC, h⟩ := exists_crvTwoPoint_le hd hθ
  refine ⟨C, hC, fun k => le_of_tendsto (tendsto_crvTwoPoint hd hθ k) ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop |k|] with s h1 h2
  exact h s k h1 h2

/-- Almost every pair is off the diagonal. -/
theorem ae_sub_ne_zero (hd : 0 < d) (A : Set (EuclideanSpace ℝ (Fin d))) :
    ∀ᵐ p ∂(volume : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).restrict
      (A ×ˢ A), p.1 - p.2 ≠ 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rwa [finrank_euclideanSpace_fin])
  refine ae_restrict_of_ae ?_
  have hm : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      p.1 - p.2 ≠ 0} := (measurableSet_eq_fun (by fun_prop) measurable_const).compl
  rw [Measure.volume_eq_prod]
  refine (Measure.ae_prod_iff_ae_ae hm).2 ?_
  refine Eventually.of_forall fun x => ?_
  filter_upwards [Measure.ae_ne volume x] with y hy
  exact sub_ne_zero.2 hy.symm

theorem crvLimitMoment_nonneg (hd : 0 < d) (θ : ℝ) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) : 0 ≤ crvLimitMoment θ K A :=
  integral_nonneg fun _ => (crvPsi_pos hd _ _).le

end MatrixChaos.Comparisons
