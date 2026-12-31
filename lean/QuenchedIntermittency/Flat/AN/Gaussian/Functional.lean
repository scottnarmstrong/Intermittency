module

public import QuenchedIntermittency.Frozen.Defs.IsCentredGaussianProcess
public import QuenchedIntermittency.Flat.AN.Gaussian.Entries
public import QuenchedIntermittency.Flat.AN.Gaussian.Dual
public import AnomalousScaling.Exports.ShellPolish
import QuenchedIntermittency.Flat.Banach.Closed
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # Continuous linear functionals of a Gaussian shell are centred Gaussian

If the point values of a random shell `Y` form a centred Gaussian process, then `ℓ (restrictShell Y)` is
centred Gaussian for every `ℓ ∈ 𝓑*` (`qianG_functional_cgauss`).  The point values and their finite
combinations are centred Gaussian; the derivative entries are pointwise limits of difference quotients
(`qianG_entry1_mem`, `qianG_entry2_mem`) and `ℓ` is a pointwise limit of finite combinations of the
entries (`qianG_dual`); `qianG_clos_cgauss` keeps the Gaussianity along limits.
Source: *Quenched intermittency*, `sections/07-flat.tex:98-100`. -/

public section

open Filter Topology MeasureTheory ProbabilityTheory Homogenization Algsuperdiff.Frozen.Assumptions
open scoped Matrix.Norms.Elementwise

namespace QuenchedIntermittency

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Finite combinations of the values of a centred Gaussian process are centred Gaussian. -/
theorem qianG_span_cgauss {T : Type*} {P : Measure Ω} [IsProbabilityMeasure P] {X : T → Ω → ℝ}
    (hG : IsCentredGaussianProcess X P) (hm : ∀ t, Measurable (X t)) :
    ∀ Z ∈ Submodule.span ℝ (Set.range X), Measurable Z ∧ QianGCGauss P Z := by
  intro Z hZ
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hZ
  have hZe : (c.sum fun t a ↦ a • X t) = fun ω ↦ ∑ t ∈ c.support, c t • X t ω := by
    funext ω; simp [Finsupp.sum]
  rw [hZe]
  refine ⟨Finset.measurable_sum _ fun t _ ↦ (hm t).const_smul (c t), ?_⟩
  have hL := (hG.1.smul c).hasGaussianLaw_fun_sum (I := c.support)
  have h0 : P[fun ω ↦ ∑ t ∈ c.support, c t • X t ω] = 0 := by
    have hi (t : T) : Integrable (fun ω ↦ c t • X t ω) P :=
      ((hG.1.hasGaussianLaw_eval t).integrable).smul (c t)
    simp only
    rw [integral_finsetSum _ fun t _ ↦ hi t]
    exact Finset.sum_eq_zero fun t _ ↦ by simp [integral_const_mul, hG.2 t]
  exact ⟨_, by rw [hL.map_eq_gaussianReal, h0]⟩

omit [MeasurableSpace Ω] in
private theorem qianG_dual_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {W : ι → Type*}
    [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)] (𝒲 : Submodule ℝ (Ω → ℝ))
    (F : Ω → ∀ i, W i) (h : ∀ i (a : StrongDual ℝ (W i)), (fun ω ↦ a (F ω i)) ∈ 𝒲)
    (a : StrongDual ℝ (∀ i, W i)) : (fun ω ↦ a (F ω)) ∈ 𝒲 := by
  have : (fun ω ↦ a (F ω)) = ∑ i, fun ω ↦ (a.comp (ContinuousLinearMap.single ℝ W i)) (F ω i) := by
    funext ω
    simp only [Finset.sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply]
    rw [← map_sum, Finset.univ_sum_single]
  rw [this]
  exact Submodule.sum_mem _ fun i _ ↦ h i _

omit [MeasurableSpace Ω] in
private theorem qianG_dual_real (𝒲 : Submodule ℝ (Ω → ℝ)) {G : Ω → ℝ} (hG : G ∈ 𝒲)
    (a : StrongDual ℝ ℝ) : (fun ω ↦ a (G ω)) ∈ 𝒲 := by
  have : (fun ω ↦ a (G ω)) = a 1 • G := by
    funext ω
    have h := a.map_smul (G ω) 1
    rw [smul_eq_mul, mul_one] at h
    rw [h]; simp [mul_comm]
  rw [this]
  exact 𝒲.smul_mem _ hG

private theorem qianG_val_measurable {Y : Ω → ShellField d} (hY : Measurable Y)
    (t : Vec d × Fin d × Fin d) : Measurable (qianGVal Y t) := by
  have : Continuous fun j : ShellField d ↦ j.val.1 t.1 t.2.1 t.2.2 :=
    (continuous_id.matrix_elem t.2.1 t.2.2).comp
      ((continuous_eval_const t.1).comp (continuous_fst.comp continuous_subtype_val))
  exact this.measurable.comp hY

/-- **The functionals of a Gaussian shell.** If the point values of a random shell `Y` form a centred
Gaussian process, then `ℓ (restrictShell Y)` is centred Gaussian for every `ℓ ∈ 𝓑*`. -/
theorem qianG_functional_cgauss {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ShellField d}
    (hY : Measurable Y)
    (hG : IsCentredGaussianProcess
      (fun (t : Vec d × Fin d × Fin d) (ω : Ω) ↦ (Y ω).val.1 t.1 t.2.1 t.2.2) P)
    (ℓ : StrongDual ℝ (SkewC2 d)) : QianGCGauss P (fun ω ↦ ℓ (restrictShell (Y ω))) := by
  set H₀ := Submodule.span ℝ (Set.range (qianGVal Y)) with hH₀
  have h0 := qianG_span_cgauss (X := qianGVal Y) hG (qianG_val_measurable hY)
  have h1 := qianG_clos_cgauss h0
  have h2 := qianG_clos_cgauss h1
  have h3 := qianG_clos_cgauss h2
  have hv (t : Vec d × Fin d × Fin d) : qianGVal Y t ∈ qianGClos (qianGClos H₀) :=
    qianG_le_clos _ (qianG_le_clos _ (Submodule.subset_span ⟨t, rfl⟩))
  have he1 (x : Vec d) (l i k : Fin d) : (fun ω ↦ ((Y ω).val.2.1 x (Pi.single l 1)) i k) ∈
      qianGClos (qianGClos H₀) := qianG_le_clos _ (qianG_entry1_mem Y x l i k)
  obtain ⟨s, hs, hlim⟩ := qianG_dual ℓ
  let Λ : (C2Triple d → ℝ) →ₗ[ℝ] (Ω → ℝ) :=
    LinearMap.funLeft ℝ ℝ (fun ω ↦ restrictShellTriple (Y ω))
  have hgen : ∀ φ ∈ qianGEval d, Λ φ ∈ qianGClos (qianGClos H₀) := by
    rintro φ (⟨x, a, rfl⟩ | ⟨x, a, rfl⟩ | ⟨x, a, rfl⟩)
    · exact qianG_dual_pi _ (fun ω ↦ (restrictShellTriple (Y ω)).1 x) (fun i a' ↦
        qianG_dual_pi _ (fun ω ↦ (restrictShellTriple (Y ω)).1 x i) (fun k a'' ↦
          qianG_dual_real _ (hv (x, i, k)) a'') a') a
    · exact qianG_dual_pi _ (fun ω ↦ (restrictShellTriple (Y ω)).2.1 x) (fun l a' ↦
        qianG_dual_pi _ (fun ω ↦ (restrictShellTriple (Y ω)).2.1 x l) (fun i a'' ↦
          qianG_dual_pi _ (fun ω ↦ (restrictShellTriple (Y ω)).2.1 x l i) (fun k a''' ↦
            qianG_dual_real _ (he1 x l i k) a''') a'') a') a
    · exact qianG_dual_pi _ (fun ω ↦ (restrictShellTriple (Y ω)).2.2 x) (fun l a' ↦
        qianG_dual_pi _ (fun ω ↦ (restrictShellTriple (Y ω)).2.2 x l) (fun m a'' ↦
          qianG_dual_pi _ (fun ω ↦ (restrictShellTriple (Y ω)).2.2 x l m) (fun i a''' ↦
            qianG_dual_pi _ (fun ω ↦ (restrictShellTriple (Y ω)).2.2 x l m i) (fun k a'''' ↦
              qianG_dual_real _ (qianG_entry2_mem Y x m l i k) a'''') a''') a'') a') a
  have hle : Submodule.span ℝ (qianGEval d) ≤ (qianGClos (qianGClos H₀)).comap Λ :=
    Submodule.span_le.2 hgen
  exact h3 _ ⟨fun n ↦ Λ (s n), fun n ↦ hle (hs n), fun ω ↦ hlim (restrictShell (Y ω))⟩ |>.2

end QuenchedIntermittency
