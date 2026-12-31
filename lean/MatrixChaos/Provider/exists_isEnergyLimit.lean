module

public import MatrixChaos.Frozen.Defs.IsEnergyLimit
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
import MatrixChaos.Energy.Vague.Limit
import MatrixChaos.Energy.Vague.Martingale
import MatrixChaos.Energy.Vague.Versions
import MatrixChaos.Frozen.SatisfiesK2_apply_zero
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Frozen.exists_isContJointVersion_sepChaos
import MatrixChaos.Frozen.martingale_energyM
import MatrixChaos.Separable.ContVersion.Pairing
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Proof of `MatrixChaos.exists_isEnergyLimit`: Theorem 4.5(iii): under (K2), `σ_S² > 0` and `β ≠ 0`, `𝓜_t` converges
vaguely almost surely to a Radon measure `𝓜_∞` with values in `Sym₊(d)`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal CompactlySupported

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

variable {hX : IsSepNoise P X σS2 σΩ2 k₀} {β : ℝ}
  {E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

omit [MeasurableSpace Ω] in
private theorem vague_posSemidef_energyDensity (t : ℝ≥0) (ω : Ω)
    (x : EuclideanSpace ℝ (Fin d)) : (energyDensity σS2 σΩ2 β E t ω x).PosSemidef := by
  unfold energyDensity
  apply PosSemidef.smul _ (Real.exp_nonneg _)
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact posSemidef_conjTranspose_mul_self _

private theorem ae_vague_locallyIntegrable_energyDensity (hd : 2 ≤ d) (hS : 0 < σS2)
    (hΩ : 0 ≤ σΩ2) (hk₁ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hE : IsContJointVersion hX β E) :
    ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (i j : Fin d),
      LocallyIntegrable (fun x => energyDensity σS2 σΩ2 β E t ω x i j) volume := by
  let K (N : ℕ) := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) N
  let f (N : ℕ) := (K N).indicator (fun _ => (1 : ℝ))
  have hk (N : ℕ) : IsCompact (K N) := isCompact_closedBall _ _
  have hf (N : ℕ) : Integrable (f N) :=
    (integrableOn_const (C := (1 : ℝ)) (hk N).measure_lt_top.ne).integrable_indicator
      (hk N).measurableSet
  filter_upwards [ae_all_iff.2 fun N =>
    Separable.ae_exists_integrable_dominating_contVersion hd hS.le hΩ hne hk₁ hk₀1 hE (hf N)]
    with ω hω
  intro t i j
  refine locallyIntegrable_iff.2 fun s hs => ?_
  obtain ⟨r, hr⟩ := hs.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  obtain ⟨N, hN⟩ := exists_nat_ge r
  refine IntegrableOn.mono_set (t := K N) ?_ (hr.trans (Metric.closedBall_subset_closedBall hN))
  obtain ⟨g, hg0, hgi, hg⟩ := hω N t
  have hgOn : IntegrableOn g (K N) := by
    refine (integrable_indicator_iff (hk N).measurableSet).1 ?_
    convert hgi using 1
    ext x
    by_cases hx : x ∈ K N <;> simp [f, Set.indicator, hx]
  let c := Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * t))
  have hme : Measurable (fun x => E t ω x) :=
    (hE.2.2.1 t).comp measurable_prodMk_left
  have hm : Measurable (fun x => energyDensity σS2 σΩ2 β E t ω x i j) := by
    change Measurable (fun x => c * ((E t ω x)ᵀ * E t ω x) i j)
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact (Finset.measurable_sum _ fun a _ => (hme.eval.eval).mul (hme.eval.eval)).const_mul c
  refine (hgOn.const_mul c).mono' hm.aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  refine (posSemidef_abs_apply_le_trace
    (vague_posSemidef_energyDensity (σS2 := σS2) (σΩ2 := σΩ2) (β := β) (E := E) t ω x)
    i j).trans ?_
  rw [energyDensity, trace_smul, smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  rw [Finset.sum_comm]
  exact hg t le_rfl x

private theorem vague_posSemidef_matrixIntegral
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A : α → Matrix (Fin d) (Fin d) ℝ}
    (hi : ∀ i j, Integrable (fun x => A x i j) μ) (hp : ∀ x, (A x).PosSemidef) :
    (matrixIntegral μ A).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg (IsHermitian.ext fun i j => ?_) fun e => ?_
  · rw [star_trivial]
    exact integral_congr_ae (.of_forall fun x => by
      simpa only [star_trivial] using (hp x).isHermitian.apply i j)
  · have hq (B : Matrix (Fin d) (Fin d) ℝ) :
        e ⬝ᵥ (B *ᵥ e) = ∑ i, ∑ j, (e i * e j) * B i j := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hij (i j : Fin d) : Integrable (fun x => (e i * e j) * A x i j) μ :=
      (hi i j).const_mul _
    rw [star_trivial, hq]
    have heq : ∑ i, ∑ j, (e i * e j) * matrixIntegral μ A i j =
        ∫ x, ∑ i, ∑ j, (e i * e j) * A x i j ∂μ := by
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hij i j]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => hij i j]
      exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
    rw [heq]
    exact integral_nonneg fun x => by
      rw [← hq]
      change 0 ≤ e ⬝ᵥ (A x *ᵥ e)
      simpa only [star_trivial] using (hp x).dotProduct_mulVec_nonneg e

/-- Theorem 4.5(iii): under (K2) (with `κ₀ = 1`), `σ_S² > 0` and `β ≠ 0`, almost surely `𝓜_t`
converges vaguely as `t → ∞` to a Radon measure `𝓜_∞` with values in `Sym₊(d)`. -/
theorem exists_isEnergyLimit (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0) :
    ∃ (ν : Ω → Measure (EuclideanSpace ℝ (Fin d)))
      (dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
      IsEnergyLimit hX β ν dens := by
  classical
  have hd0 : 0 < d := by omega
  have hne : (σS2, σΩ2) ≠ (0, 0) := fun he => hS.ne' (congrArg Prod.fst he)
  have hk₁ := hk₀.satisfiesK1 hd
  have hk₀1 := hk₀.apply_zero hd
  obtain ⟨E, hE⟩ := exists_isContJointVersion_sepChaos hd hS.le hΩ hne hk₁ hk₀1 hX β
  obtain ⟨g, hg, htests⟩ := Energy.exists_matrix_vague_convergence_tests hd0
  have hmart (n : ℕ ⊕ (ℕ × ℕ)) :
      ∀ᵐ ω ∂P, ∃ A : Matrix (Fin d) (Fin d) ℝ,
        Tendsto (fun t => energyM σS2 σΩ2 β E t (g n) ω) atTop (𝓝 A) := by
    let f := g n
    have hfb : ∃ C, ∀ x, |f x| ≤ C := ⟨‖f.toBoundedContinuousFunction‖, fun x => by
      simpa only [Real.norm_eq_abs, CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply]
        using f.toBoundedContinuousFunction.norm_coe_le_norm x⟩
    obtain ⟨hm, hp, _⟩ := martingale_energyM hd hS hΩ hk₁ hk₀1 hX hβ hE.2.2
      f.continuous.measurable hfb
      (f.hasCompactSupport.isCompact.isBounded.subset (subset_tsupport _)) (hg n)
    exact Energy.ae_exists_tendsto_posSemidef_martingale hm hp
      (Separable.ae_continuous_energyM hd hS.le hΩ hne hk₁ hk₀1 hE
        (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport))
  let C := C_c(EuclideanSpace ℝ (Fin d), ℝ)
  let V := EuclideanSpace ℝ (Fin d)
  let converges (ω : Ω) (ν : Measure V) (dens : V → Matrix (Fin d) (Fin d) ℝ) :=
    ∀ f : C, Tendsto (fun t => energyM σS2 σΩ2 β E t f ω) atTop
      (𝓝 (matrixIntegral ν fun x => f x • dens x))
  have hgood : ∀ᵐ ω ∂P, ∃ (ν : Measure V) (dens : V → Matrix (Fin d) (Fin d) ℝ),
      IsSymPosRadon ν dens ∧ converges ω ν dens := by
    filter_upwards [ae_all_iff.2 hmart,
      ae_vague_locallyIntegrable_energyDensity hd hS hΩ hk₁ hk₀1 hne hE]
      with ω hω hi
    have hint (t : ℝ≥0) (f : C) (i j : Fin d) :
        Integrable (fun x => f x * energyDensity σS2 σΩ2 β E t ω x i j) :=
      (hi t i j).integrable_smul_left_of_hasCompactSupport f.continuous f.hasCompactSupport
    let L (t : ℝ≥0) : C →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
      { toFun := fun f => energyM σS2 σΩ2 β E t f ω
        map_add' := fun f g => by
          ext i j
          change (∫ x, (f x + g x) * energyDensity σS2 σΩ2 β E t ω x i j) =
            (∫ x, f x * energyDensity σS2 σΩ2 β E t ω x i j) +
              ∫ x, g x * energyDensity σS2 σΩ2 β E t ω x i j
          simp_rw [add_mul]
          exact integral_add (hint t f i j) (hint t g i j)
        map_smul' := fun a f => by
          ext i j
          change (∫ x, (a * f x) * energyDensity σS2 σΩ2 β E t ω x i j) =
            a * ∫ x, f x * energyDensity σS2 σΩ2 β E t ω x i j
          simp_rw [mul_assoc]
          exact integral_const_mul _ _ }
    exact htests atTop L (fun t f hf => vague_posSemidef_matrixIntegral (hint t f)
      (fun x => (vague_posSemidef_energyDensity (β := β) t ω x).smul (hf x))) hω
  have hzero : ∃ dens : V → Matrix (Fin d) (Fin d) ℝ, IsSymPosRadon (0 : Measure V) dens := by
    let i : Fin d := ⟨0, hd0⟩
    let A : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (Pi.single i 1)
    refine ⟨fun _ => A, ⟨inferInstance, measurable_const, fun _ => .diagonal ?_, fun _ => ?_⟩⟩
    · intro j
      by_cases h : j = i <;> simp [h]
    · simp [A, Matrix.trace_diagonal]
  have hall (ω : Ω) : ∃ (ν : Measure V) (dens : V → Matrix (Fin d) (Fin d) ℝ),
      IsSymPosRadon ν dens ∧
        ((∃ (ν' : Measure V) (dens' : V → Matrix (Fin d) (Fin d) ℝ),
          IsSymPosRadon ν' dens' ∧ converges ω ν' dens') → converges ω ν dens) := by
    by_cases hw : ∃ (ν' : Measure V) (dens' : V → Matrix (Fin d) (Fin d) ℝ),
        IsSymPosRadon ν' dens' ∧ converges ω ν' dens'
    · obtain ⟨ν', dens', hp, hl⟩ := hw
      exact ⟨ν', dens', hp, fun _ => hl⟩
    · obtain ⟨D, hD⟩ := hzero
      exact ⟨0, D, hD, fun h => (hw h).elim⟩
  choose ν dens hν using hall
  refine ⟨ν, dens, fun ω => (hν ω).1, fun E' hE' => ?_⟩
  filter_upwards [hgood, Energy.ae_energyM_eq_of_contJointVersion hE hE'] with ω hw heq
  intro f hfc hfs
  exact ((hν ω).2 hw ⟨⟨f, hfc⟩, hfs⟩).congr fun t => heq t f

end MatrixChaos.Provider
