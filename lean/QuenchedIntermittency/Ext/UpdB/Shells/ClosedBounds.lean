module

public import QuenchedIntermittency.Frozen.Defs.IsDivFormShell
import QuenchedIntermittency.Ext.UpdB.Shells.WeakPotentials
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import AnomalousScaling.Exports.ShellPolish

/-!
# Closedness of the divergence-form shell class

The pointwise bound and the divergence potential in Step A1 of
`sections/13-bshells.tex`.
-/

public section

open MeasureTheory Filter Homogenization Homogenization.Book.Ch02
open scoped ENNReal NNReal Topology
open Algsuperdiff.Frozen.Assumptions

namespace QuenchedIntermittency

/-- The uniform bound on the shell and its first two derivatives is closed in the shell topology. -/
theorem isClosed_boundedShell (d : ℕ) (M : ℝ) :
    IsClosed {j : ShellField d | IsBoundedShell j M} := by
  rw [show {j : ShellField d | IsBoundedShell j M} =
      ⋂ x : Vec d, {j : ShellField d | matrixOperatorNorm (j.val.1 x) +
        ShellField.matrixDerivativeNorm (ShellField.deriv j x) +
          ShellField.matrixSecondDerivativeNorm (ShellField.secondDeriv j x) ≤ M} from
    Set.ext fun j ↦ by rw [Set.mem_iInter]; rfl]
  refine isClosed_iInter fun x ↦ isClosed_le (Continuous.add (Continuous.add ?_ ?_) ?_) continuous_const
  · exact ShellField.continuous_matrixOperatorNorm.comp (ShellField.continuous_eval x)
  · exact ShellField.matrixDerivativeNorm_continuous.comp (ShellField.continuous_eval_deriv x)
  · exact ShellField.matrixSecondDerivativeNorm_continuous.comp (ShellField.continuous_eval_secondDeriv x)

/-- The divergence-form shell class is closed at fixed potential and shell bounds. -/
theorem isClosed_divFormShell (d : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    IsClosed {j : ShellField d | IsDivFormShell j M} := by
  apply isSeqClosed_iff_isClosed.mp
  intro j j₀ hj hj₀
  have hb (n : ℕ) : IsBoundedShell (j n) M := (hj n).1
  have hb₀ : IsBoundedShell j₀ M :=
    (isClosed_boundedShell d M).isSeqClosed hb hj₀
  choose T hT hbound hdiv using fun n ↦ (hj n).2
  let I := Fin d × Fin d × Fin d
  let E := EuclideanSpace ℝ I
  let F (n : ℕ) (x : Vec d) : E :=
    WithLp.toLp 2 fun i : I ↦ T n x i.1 i.2.1 i.2.2
  have hnorm (v : E) : ‖v‖ = Real.sqrt (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
      (v (a, b, c)) ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Real.norm_eq_abs, sq_abs]
  have hF (n : ℕ) : AEStronglyMeasurable (F n) volume := by
    have hc : Continuous (fun t : Fin d → Fin d → Fin d → ℝ ↦
        (WithLp.toLp 2 fun i : I ↦ t i.1 i.2.1 i.2.2 : E)) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
        (continuous_apply i.2.2).comp ((continuous_apply i.2.1).comp (continuous_apply i.1)))
    exact hc.comp_aestronglyMeasurable (hT n)
  have hn (n : ℕ) : ∀ᵐ x ∂volume, ‖F n x‖ ≤ (Real.toNNReal M : ℝ) := by
    rw [Real.coe_toNNReal _ hM]
    have hg : eLpNorm (fun x ↦ ‖F n x‖) ⊤ volume ≤ ENNReal.ofReal M := by
      simpa only [hnorm] using hbound n
    rw [eLpNorm_exponent_top (hF n).norm] at hg
    filter_upwards [ae_le_eLpNormEssSup (μ := volume) (f := fun x ↦ ‖F n x‖)] with x hx
    rw [← ofReal_norm, Real.norm_of_nonneg (norm_nonneg _)] at hx
    exact (ENNReal.ofReal_le_ofReal_iff hM).1 (hx.trans hg)
  obtain ⟨U, τ, hτ, hU, hUbound, hUtest⟩ :=
    exists_shellPotential_weak_subseq F M.toNNReal hF hn
  let S (x : Vec d) (a b c : Fin d) : ℝ := U x (a, b, c)
  have hS : AEStronglyMeasurable S volume :=
    (continuous_pi fun a ↦ continuous_pi fun b ↦ continuous_pi fun c ↦
      (EuclideanSpace.proj (a, b, c) : E →L[ℝ] ℝ).continuous).comp_aestronglyMeasurable hU
  refine ⟨hb₀, S, hS, ?_, ?_⟩
  · have hboundU : ∀ᵐ x ∂volume, ‖‖U x‖‖ ≤ M := by
      filter_upwards [hUbound] with x hx
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      rwa [Real.coe_toNNReal _ hM] at hx
    have hh := eLpNorm_le_of_ae_bound (p := ⊤) hU.norm hboundU
    simpa only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul, hnorm, S] using hh
  · intro φ hφ hφc a b
    have hcont (u : ShellField d) : Continuous (fun x ↦ u.val.1 x a b) :=
      (continuous_apply_apply a b).comp u.val.1.continuous
    have hleft : Tendsto (fun n ↦ ∫ x, (j (τ n)).val.1 x a b * φ x)
        atTop (𝓝 (∫ x, j₀.val.1 x a b * φ x)) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ M * |φ x|)
        (fun n ↦ ((hcont (j (τ n))).mul hφ.continuous).aestronglyMeasurable)
        ((hφ.continuous.abs.integrable_of_hasCompactSupport hφc.abs).const_mul _) ?_ ?_
      · intro n
        apply ae_of_all
        intro x
        rw [Real.norm_eq_abs, abs_mul]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        apply (abs_entry_le_matrixOperatorNorm _ _ _).trans
        exact (le_add_of_nonneg_right (ShellField.matrixDerivativeNorm_nonneg _)).trans
          ((le_add_of_nonneg_right (ShellField.matrixSecondDerivativeNorm_nonneg _)).trans (hb (τ n) x))
      · apply ae_of_all
        intro x
        have h := ((continuous_apply_apply a b).comp (ShellField.continuous_eval x)).tendsto j₀
        exact (h.comp (hj₀.comp hτ.tendsto_atTop)).mul_const (φ x)
    have htest (c : Fin d) :
        Tendsto (fun n ↦ ∫ x, T (τ n) x a b c * fderiv ℝ φ x (Pi.single c 1))
          atTop (𝓝 (∫ x, S x a b c * fderiv ℝ φ x (Pi.single c 1))) := by
      let g (x : Vec d) := fderiv ℝ φ x (Pi.single c 1)
      let e : E := EuclideanSpace.single (a, b, c) 1
      let ψ (x : Vec d) : E := g x • e
      have hg : Continuous g := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
      have hψ : Continuous ψ := hg.smul continuous_const
      have hψc : HasCompactSupport ψ := (hφc.fderiv_apply ℝ _).smul_right
      have he (v : E) : inner ℝ e v = v (a, b, c) := by
        change inner ℝ (EuclideanSpace.single (a, b, c) (1 : ℝ)) v = _
        rw [EuclideanSpace.inner_single_left]
        simp only [map_one, one_mul]
      have ht := hUtest ψ hψ hψc
      simp only [ψ, real_inner_smul_left, he] at ht
      simpa only [g, F, S, mul_comm] using ht
    have hright := (tendsto_finsetSum Finset.univ fun c _ ↦ htest c).neg
    simp_rw [hdiv (τ _) φ hφ hφc a b] at hleft
    exact tendsto_nhds_unique hleft hright

end QuenchedIntermittency
