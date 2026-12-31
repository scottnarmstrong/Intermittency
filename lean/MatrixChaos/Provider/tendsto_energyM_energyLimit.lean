module

public import MatrixChaos.Frozen.Defs.energyM
public import MatrixChaos.Frozen.Defs.energyExponent
public import MatrixChaos.Frozen.Defs.symRadonApply
public import MatrixChaos.Frozen.Defs.IsEnergyLimit
public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.matrixIntegral

import MatrixChaos.Energy.Sub.TestLimits
import MatrixChaos.Energy.Sub.DensityBounds
import MatrixChaos.Energy.SubLimit.Identification
import MatrixChaos.Frozen.exists_isContJointVersion_sepChaos
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Kernel.K2
import Mathlib.MeasureTheory.Integral.Prod

/-! Proof of `MatrixChaos.tendsto_energyM_energyLimit`: Theorem 4.5(v), first sentence: `𝓜_t(A) → 𝓜_∞(A)` in `L^q` for
some `q > 1`, and almost surely along the integers, so `E[𝓜_∞(A)] = |A| Id`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

private theorem ae_eq_energyM_of_joint_versions
    {β : ℝ} {hX : IsSepNoise P X σS2 σΩ2 k₀}
    {E E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE : IsJointVersion hX β E) (hE' : IsJointVersion hX β E')
    (t : ℝ≥0) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    (fun ω => energyM σS2 σΩ2 β E' t f ω) =ᵐ[P] fun ω => energyM σS2 σΩ2 β E t f ω := by
  have he (i j : Fin d) : ∀ᵐ ω ∂P, ∀ᵐ x ∂volume,
      energyDensity σS2 σΩ2 β E' t ω x i j = energyDensity σS2 σΩ2 β E t ω x i j := by
    have hm : MeasurableSet {p : Ω × EuclideanSpace ℝ (Fin d) |
        energyDensity σS2 σΩ2 β E' t p.1 p.2 i j =
          energyDensity σS2 σΩ2 β E t p.1 p.2 i j} :=
      measurableSet_eq_fun (Energy.measurable_energyDensity_apply hE' t i j)
        (Energy.measurable_energyDensity_apply hE t i j)
    refine (Measure.ae_ae_comm (μ := P) (ν := volume) hm).2 (.of_forall fun x => ?_)
    filter_upwards [(hE'.2 t x).trans (hE.2 t x).symm] with ω hω
    simp only [energyDensity, hω]
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (he i)] with ω hω
  ext i j
  exact integral_congr_ae ((hω i j).mono fun x hx => congrArg (f x * ·) hx)

/-- Theorem 4.5(v), first sentence: under (K2), `σ_S² > 0`, `β ≠ 0` and `a_E < 2d`, there is
`q > 1` such that for every bounded Borel set `A`, `𝓜_t(A) → 𝓜_∞(A)` in `L^q(P)` as `t → ∞` and
almost surely as `t → ∞` along the integers; in particular `E[𝓜_∞(A)] = |A| Id`. -/
theorem tendsto_energyM_energyLimit (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0)
    (haE : energyExponent d σS2 β < 2 * d) :
    ∃ q : ℝ, 1 < q ∧ ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A →
      Bornology.IsBounded A →
      ∀ (ν : Ω → Measure (EuclideanSpace ℝ (Fin d)))
        (dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
        IsEnergyLimit hX β ν dens →
        (∀ i j, MemLp (fun ω => symRadonApply (ν ω) (dens ω) A i j) (ENNReal.ofReal q) P) ∧
        (∀ E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ,
          IsJointVersion hX β E' →
          (∀ i j, Tendsto (fun t : ℝ≥0 => eLpNorm (fun ω =>
              energyM σS2 σΩ2 β E' t (A.indicator 1) ω i j - symRadonApply (ν ω) (dens ω) A i j)
              (ENNReal.ofReal q) P) atTop (𝓝 0)) ∧
          ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => energyM σS2 σΩ2 β E' n (A.indicator 1) ω) atTop
            (𝓝 (symRadonApply (ν ω) (dens ω) A))) ∧
        matrixIntegral P (fun ω => symRadonApply (ν ω) (dens ω) A) =
          (volume A).toReal • (1 : Matrix (Fin d) (Fin d) ℝ) :=by
  have hapos : 0 < energyExponent d σS2 β := by
    unfold energyExponent tensorB
    positivity
  obtain ⟨r, hr, hr'⟩ := exists_between (show 1 < 2 * (d : ℝ) / energyExponent d σS2 β by
    rw [lt_div_iff₀ hapos, one_mul]
    exact haE)
  let q := min r 2
  have hq : 1 < q := lt_min hr (by norm_num)
  have hq' : q ≤ 2 := min_le_right _ _
  have hsub : energyExponent d σS2 β * q < 2 * d := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (min_le_left r 2) hapos.le).trans_lt
      ((lt_div_iff₀ hapos).mp hr')
  refine ⟨q, hq, ?_⟩
  intro A hA hb ν dens hν
  have hne : (σS2, σΩ2) ≠ (0, 0) := fun h => hS.ne' (congrArg Prod.fst h)
  obtain ⟨E, hE⟩ := exists_isContJointVersion_sepChaos hd hS.le hΩ hne
    (SatisfiesK2.satisfiesK1 hd hk₀) (Kernel.k2_apply_zero hk₀) hX β
  let g : EuclideanSpace ℝ (Fin d) → ℝ := A.indicator 1
  have hg (x) : g x ∈ Set.Icc (0 : ℝ) 1 := by by_cases hx : x ∈ A <;> simp [g, hx]
  have hgs : Bornology.IsBounded (Function.support g) := hb.subset fun _ hx =>
    Set.support_indicator_subset hx
  let S (ω : Ω) := symRadonApply (ν ω) (dens ω) A
  have hentry (i j : Fin d) :
      MemLp (fun ω => S ω i j) (ENNReal.ofReal q) P ∧
      Tendsto (fun t : ℝ≥0 => eLpNorm (fun ω => energyM σS2 σΩ2 β E t g ω i j - S ω i j)
        (ENNReal.ofReal q) P) atTop (𝓝 0) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => energyM σS2 σΩ2 β E n g ω i j) atTop (𝓝 (S ω i j))) ∧
      (∫ ω, S ω i j ∂P) = (volume A).toReal * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
    obtain ⟨L, hL, ht, hae, hmean⟩ := Energy.exists_tendsto_energyM_test hd hS hΩ hk₀ hβ hE.2.2
      hq hq' hsub (show Measurable g from measurable_const.indicator hA) (fun x => (hg x).1) (fun x => (hg x).2) hgs i j
    have he := Energy.ae_eq_symRadonApply_of_tendsto_energyM_indicator hd hS hΩ hk₀ hβ
      hν hE hq hq' hsub hA hb i j hL.aestronglyMeasurable.aemeasurable hae
    refine ⟨hL.ae_eq he, ht.congr (fun t => eLpNorm_congr_ae (he.mono fun ω hω => ?_)),
      ?_, (integral_congr_ae he.symm).trans ?_⟩
    · exact congrArg (energyM σS2 σΩ2 β E t g ω i j - ·) hω
    · filter_upwards [hae, he] with ω hω heω
      change Tendsto _ _ (𝓝 (symRadonApply (ν ω) (dens ω) A i j))
      rw [← heω]
      exact hω
    · have hgintegral : (∫ x, g x) = (volume A).toReal := integral_indicator_one hA
      exact hmean.trans (congrArg (· * (1 : Matrix (Fin d) (Fin d) ℝ) i j) hgintegral)
  refine ⟨fun i j => (hentry i j).1, ?_, ?_⟩
  · intro E' hE'
    have he (t : ℝ≥0) := ae_eq_energyM_of_joint_versions hE.2.2 hE' t g
    refine ⟨fun i j => (hentry i j).2.1.congr fun t => eLpNorm_congr_ae
      ((he t).mono fun ω hω => congrArg (fun M => M i j - S ω i j) hω.symm), ?_⟩
    filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 fun j => (hentry i j).2.2.1,
      ae_all_iff.2 fun n : ℕ => he n] with ω hω heω
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => (hω i j).congr fun n => ?_
    exact congrArg (fun M => M i j) (heω n).symm
  · ext i j
    exact (hentry i j).2.2.2

end MatrixChaos.Provider
