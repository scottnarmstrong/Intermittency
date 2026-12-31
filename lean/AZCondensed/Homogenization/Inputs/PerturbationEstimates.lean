module

public import AZCondensed.Frozen.Defs.coarseShellAverage
public import Algsuperdiff.Section3.Provider.Stream.ShellSum
public import Homogenization.Sobolev.WeakDerivatives
import AZCondensed.Homogenization.Inputs.AtomMoments
import AZCondensed.Model.Basic.Domains
import Homogenization.Sobolev.H1.BasicLemmas
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Weak derivatives and moment estimates for skew perturbation -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section3.Provider.Stream
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed

/-- A cubic perturbation bound in terms of the moment at triple the order. -/
theorem perturbation_cubic_moment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {t : Ω → ℝ≥0∞} (ht : AEMeasurable t μ)
    {q : ℝ} (hq : 1 ≤ q) {K : ℝ≥0∞} (hK : K ≠ ⊤) :
    (∫⁻ ω, (K * t ω * (1 + t ω) ^ (2 : ℕ)) ^ q ∂μ) ^ (1 / q) ≤
      let S := (∫⁻ ω, t ω ^ (3 * q) ∂μ) ^ (1 / (3 * q))
      (4 * K) * (S + S ^ (3 : ℕ)) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hpoly (x : ℝ≥0∞) : K * x * (1 + x) ^ (2 : ℕ) ≤ (4 * K) * (x + x ^ (3 : ℕ)) := by
    rcases le_total x 1 with h | h
    · calc
        _ ≤ K * x * (1 + 1) ^ (2 : ℕ) :=
          mul_le_mul' le_rfl (pow_le_pow_left' (add_le_add le_rfl h) _)
        _ = (4 * K) * x := by ring
        _ ≤ _ := mul_le_mul' le_rfl le_self_add
    · calc
        _ ≤ K * x * (x + x) ^ (2 : ℕ) :=
          mul_le_mul' le_rfl (pow_le_pow_left' (add_le_add h le_rfl) _)
        _ = (4 * K) * x ^ (3 : ℕ) := by ring
        _ ≤ _ := mul_le_mul' le_rfl le_add_self
  refine (ENNReal.rpow_le_rpow (lintegral_mono fun ω ↦
    ENNReal.rpow_le_rpow (hpoly (t ω)) hq0.le) (by positivity)).trans ?_
  rw [cutoff_moment_mul_const _ (by finiteness) _ hq0]
  refine mul_le_mul' le_rfl ((ENNReal.lintegral_Lp_add_le ht (ht.pow_const 3) hq).trans ?_)
  refine add_le_add ?_ ?_
  · have hl (r : ℝ) (hr : 0 < r) := eLpNorm_eq_lintegral_rpow_enorm_toReal
      (f := t) (μ := μ) (p := ENNReal.ofReal r) (by simp [hr]) ENNReal.ofReal_ne_top
      ht.aestronglyMeasurable
    have hh := eLpNorm_le_eLpNorm_of_exponent_le (f := t) (μ := μ)
      (ENNReal.ofReal_le_ofReal (show q ≤ 3 * q by linarith only [hq]))
    rw [hl q hq0, hl (3 * q) (by positivity)] at hh
    simpa only [enorm_eq_self, ENNReal.toReal_ofReal hq0.le,
      ENNReal.toReal_ofReal (show 0 ≤ 3 * q by positivity)] using hh
  · simp_rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    rw [show (↑(3 : ℕ) : ℝ) * q = 3 * q by norm_num,
      show (1 / (3 * q)) * (↑(3 : ℕ) : ℝ) = 1 / q by push_cast; ring]

private theorem continuous_memLp_top_on_cube {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : Vec d → E} (hf : Continuous f) (z : Vec d) (m : ℤ) :
    MemLp f ⊤ (volume.restrict (cube z m)) := by
  have hQ := Model.cube_isDomain z m
  have hK : IsCompact (closure (cube z m)) := hQ.2.1.isCompact_closure
  obtain ⟨B, hB⟩ := (hK.image hf.norm).bddAbove
  refine memLp_top_of_bound hf.aestronglyMeasurable B
    (ae_restrict_of_forall_mem hQ.1.measurableSet fun x hx ↦ ?_)
  exact hB ⟨x, subset_closure hx, rfl⟩

/-- The centered finite shell sum has bounded weak derivatives through order two on its cube. -/
theorem centered_shell_weak_derivs {d : ℕ} (z : Vec d) (m L : ℤ)
    (ω : ℤ → ShellField d) :
    let Q := cube z m
    let H := fun x ↦ finiteShellIncrement ω m L x - coarseShellAverage z m L ω
    let g := shellIncrement ω m L
    MemLp H ⊤ (volume.restrict Q) ∧
    MemLp (ShellField.deriv g) ⊤ (volume.restrict Q) ∧
    MemLp (ShellField.secondDeriv g) ⊤ (volume.restrict Q) ∧
    (∀ i j l, HasWeakPartialDerivOn Q l (fun x ↦ H x i j)
      (fun x ↦ ShellField.deriv g x (basisVec l) i j)) ∧
    (∀ i j l r, HasWeakPartialDerivOn Q r (fun x ↦ ShellField.deriv g x (basisVec l) i j)
      (fun x ↦ ShellField.secondDeriv g x (basisVec r) (basisVec l) i j)) := by
  intro Q H g
  have hH : H = fun x ↦ g x - coarseShellAverage z m L ω := by
    funext x
    rw [show g x = finiteShellIncrement ω m L x from shellIncrement_apply ω m L x]
  have hcont : ContDiff ℝ 1 H := by
    rw [hH]
    exact (g.contDiff_two.of_le (by norm_num)).sub contDiff_const
  refine ⟨continuous_memLp_top_on_cube hcont.continuous z m,
    continuous_memLp_top_on_cube (g.deriv.continuous) z m,
    continuous_memLp_top_on_cube (g.secondDeriv.continuous) z m, ?_, ?_⟩
  · intro i j l
    let π : Mat d →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ Fin d → ℝ) i)
    have h := HasWeakPartialDerivOn.of_contDiff (U := Q) (i := l) (π.contDiff.comp hcont)
    have hderiv : (fun x ↦ fderiv ℝ (π ∘ H) x (basisVec l)) =
        fun x ↦ g.deriv x (basisVec l) i j := by
      funext x
      have hh : HasFDerivAt H (g.deriv x) x := by
        rw [hH]
        exact (g.hasFDerivAt x).sub_const _
      rw [(π.hasFDerivAt.comp x hh).fderiv]
      rfl
    exact Eq.mp (congrArg (HasWeakPartialDerivOn Q l (π ∘ H)) hderiv) h
  · intro i j l r
    let π : Mat d →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ Fin d → ℝ) i)
    have hcont' : ContDiff ℝ 1 (fun x ↦ π (g.deriv x (basisVec l))) :=
      π.contDiff.comp (g.contDiff_deriv.clm_apply contDiff_const)
    have h := HasWeakPartialDerivOn.of_contDiff (U := Q) (i := r) hcont'
    have hderiv : (fun x ↦ fderiv ℝ (fun y ↦ π (g.deriv y (basisVec l))) x (basisVec r)) =
        fun x ↦ g.secondDeriv x (basisVec r) (basisVec l) i j := by
      funext x
      let πl := π.comp (ContinuousLinearMap.apply ℝ (Mat d) (basisVec l))
      have hh := πl.hasFDerivAt.comp x (g.deriv_hasFDerivAt x)
      exact congrArg (fun T : Vec d →L[ℝ] ℝ ↦ T (basisVec r)) hh.fderiv
    rwa [hderiv] at h

/-- Minkowski’s inequality for the error and the three weighted cutoff norms. -/
theorem cutoff_sum_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f f₀ f₁ f₂ : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) (h₀ : AEMeasurable f₀ μ)
    (h₁ : AEMeasurable f₁ μ) (h₂ : AEMeasurable f₂ μ)
    {c w v : ℝ≥0∞} (hc : c ≠ ⊤) (hw : w ≠ ⊤) (hv : v ≠ ⊤)
    {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, (f x + c * (f₀ x + w * f₁ x + v * f₂ x)) ^ p ∂μ) ^ (1 / p) ≤
      (∫⁻ x, f x ^ p ∂μ) ^ (1 / p) +
        c * ((∫⁻ x, f₀ x ^ p ∂μ) ^ (1 / p) + w * (∫⁻ x, f₁ x ^ p ∂μ) ^ (1 / p) +
          v * (∫⁻ x, f₂ x ^ p ∂μ) ^ (1 / p)) := by
  have hp0 := zero_lt_one.trans_le hp
  have h₁' : AEMeasurable (fun x ↦ w * f₁ x) μ := aemeasurable_const.mul h₁
  have h₂' : AEMeasurable (fun x ↦ v * f₂ x) μ := aemeasurable_const.mul h₂
  have hV : AEMeasurable (fun x ↦ f₀ x + w * f₁ x + v * f₂ x) μ :=
    (h₀.add h₁').add h₂'
  have hscaled : AEMeasurable (fun x ↦ c * (f₀ x + w * f₁ x + v * f₂ x)) μ :=
    aemeasurable_const.mul hV
  have ha := ENNReal.lintegral_Lp_add_le hf hscaled hp
  have hb := ENNReal.lintegral_Lp_add_le (h₀.add h₁') h₂' hp
  have hd := ENNReal.lintegral_Lp_add_le h₀ h₁' hp
  simp only [Pi.add_apply] at ha hb hd
  rw [cutoff_moment_mul_const c hc _ hp0] at ha
  have hV' := hb.trans (add_le_add hd le_rfl)
  rw [cutoff_moment_mul_const w hw _ hp0, cutoff_moment_mul_const v hv _ hp0] at hV'
  exact ha.trans (add_le_add le_rfl (mul_le_mul' le_rfl hV'))


end AZCondensed
