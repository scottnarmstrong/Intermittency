module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Independent Gaussian vectors avoid linear relations (Lemma 16.1)

`sections/13-tree.tex:14-15`: "this limit is a centred Gaussian vector whose covariance is a
positive multiple of the identity, so it is not zero for almost every value of `(N_l)_{l<r}`". For a
nonzero coefficient vector `a`, a.e. `ν = (N_l)` satisfies `∑ a_l N_l ≠ 0`. -/

public section

open MeasureTheory ProbabilityTheory

namespace LagrangianIntermittency.Tree

/-- If `a ≠ 0`, then `∑ a_l N_l ≠ 0` for almost every family of independent standard Gaussian
vectors `N_l` of `ℝ^d`, `d ≥ 1`. -/
theorem ae_sum_smul_ne_zero {d : ℕ} (hd : 0 < d) {ι : Type*} [Fintype ι] (a : ι → ℝ) (ha : a ≠ 0) :
    ∀ᵐ ν ∂(Measure.pi fun _ : ι ↦ Measure.pi fun _ : Fin d ↦ gaussianReal 0 1),
      ∑ l, a l • ν l ≠ (0 : Fin d → ℝ) := by
  classical
  set G : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1 with hGdef
  obtain ⟨l₀, hl₀⟩ := Function.ne_iff.1 ha
  have hl₀' : a l₀ ≠ 0 := hl₀
  have hG : ∀ x, G {x} = 0 := fun x ↦ by
    rw [hGdef, Measure.pi_singleton]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hd⟩)
      (gaussianReal_absolutelyContinuous 0 one_ne_zero (Real.volume_singleton))
  set P := Measure.pi fun _ : ι ↦ G with hP
  have hind : iIndepFun (fun l (ν : ι → Fin d → ℝ) ↦ a l • ν l) P :=
    iIndepFun_pi (X := fun l (v : Fin d → ℝ) ↦ a l • v) fun l ↦ (measurable_const_smul _).aemeasurable
  have hmeas : ∀ l, Measurable (fun ν : ι → Fin d → ℝ ↦ a l • ν l) := fun l ↦
    (measurable_const_smul _).comp (measurable_pi_apply l)
  have h1 := hind.indepFun_finsetSum_of_notMem hmeas (Finset.notMem_erase l₀ Finset.univ)
  set U : (ι → Fin d → ℝ) → Fin d → ℝ := ∑ l ∈ Finset.univ.erase l₀, fun ν ↦ a l • ν l with hU
  set V : (ι → Fin d → ℝ) → Fin d → ℝ := fun ν ↦ a l₀ • ν l₀ with hV
  have hUm : Measurable U := by
    have : U = fun ν ↦ ∑ l ∈ Finset.univ.erase l₀, a l • ν l := by
      ext ν; simp [hU, Finset.sum_apply]
    rw [this]; exact Finset.measurable_sum _ fun l _ ↦ hmeas l
  have hVm : Measurable V := hmeas l₀
  have hsum : ∀ ν, ∑ l, a l • ν l = U ν + V ν := fun ν ↦ by
    rw [hU, hV, Finset.sum_apply, add_comm]
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ l₀)).symm
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hUm.aemeasurable hVm.aemeasurable).1 h1
  rw [ae_iff]
  show P {ν | ¬ ∑ l, a l • ν l ≠ 0} = 0
  simp_rw [not_not, hsum]
  have hT : MeasurableSet {p : (Fin d → ℝ) × (Fin d → ℝ) | p.1 + p.2 = 0} :=
    measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const
  have : P {ν | U ν + V ν = 0} =
      (P.map fun ν ↦ (U ν, V ν)) {p : (Fin d → ℝ) × (Fin d → ℝ) | p.1 + p.2 = 0} := by
    rw [Measure.map_apply (hUm.prodMk hVm) hT]; rfl
  rw [this, hmap, Measure.prod_apply hT]
  have hz : ∀ x : Fin d → ℝ, (P.map V) (Prod.mk x ⁻¹' {p | p.1 + p.2 = 0}) = 0 := fun x ↦ by
    have e : Prod.mk x ⁻¹' {p : (Fin d → ℝ) × (Fin d → ℝ) | p.1 + p.2 = 0} = {-x} := by
      ext v; simp [add_eq_zero_iff_eq_neg']
    rw [e, Measure.map_apply hVm (measurableSet_singleton _)]
    have e2 : V ⁻¹' {-x} = (fun ν : ι → Fin d → ℝ ↦ ν l₀) ⁻¹' {(a l₀)⁻¹ • -x} := by
      ext ν
      simp only [hV, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro h; rw [← h, smul_smul, inv_mul_cancel₀ hl₀', one_smul]
      · intro h; rw [h, smul_smul, mul_inv_cancel₀ hl₀', one_smul]
    rw [e2, (measurePreserving_eval (fun _ : ι ↦ G) l₀).measure_preimage
      (measurableSet_singleton _).nullMeasurableSet]
    exact hG _
  exact (lintegral_congr hz).trans lintegral_zero

end LagrangianIntermittency.Tree
