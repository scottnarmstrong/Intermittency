module

public import MatrixChaos.Frozen.Defs.IsEnergyLimit
public import MatrixChaos.Separable.Restart.Noise
import MatrixChaos.Energy.Restart.Integrability
import MatrixChaos.Separable.Restart.Chaos
import MatrixChaos.Common.Radon.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.Matrix

/-! The restart identity for the vague energy limit, tested against compactly supported
continuous functions. The restart noise is written in rescaled spatial coordinates. -/

public section

open MeasureTheory Matrix Filter Topology
open scoped NNReal BigOperators

namespace MatrixChaos.Energy

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}

private theorem restart_integral_conj_apply {V : Type*} [MeasurableSpace V] {μ : Measure V}
    (f : V → ℝ) (A B : V → Matrix (Fin d) (Fin d) ℝ) (i j : Fin d)
    (hi : ∀ a b, Integrable (fun y => (f y * A y a i * A y b j) * B y a b) μ) :
    (matrixIntegral μ (fun y => f y • ((A y)ᵀ * B y * A y))) i j =
      ∑ b, ∑ a, ∫ y, (f y * A y a i * A y b j) * B y a b ∂μ := by
  change (∫ y, f y * ((A y)ᵀ * B y * A y) i j ∂μ) = _
  have he (y : V) : f y * ((A y)ᵀ * B y * A y) i j =
      ∑ b, ∑ a, (f y * A y a i * A y b j) * B y a b := by
    simp only [Matrix.mul_apply, transpose_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
  simp_rw [he]
  rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun a _ => hi a b]
  exact Finset.sum_congr rfl fun b _ => integral_finsetSum _ fun a _ => hi a b

private theorem restart_volume_factor (s : ℝ≥0) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∫ x, g (Real.exp (s : ℝ) • x)) =
      Real.exp (-(d * (s : ℝ))) * ∫ x, g x := by
  rw [Measure.integral_comp_smul_of_nonneg volume g _ (hR := (Real.exp_pos _).le),
    finrank_euclideanSpace_fin, ← Real.exp_nat_mul, ← Real.exp_neg, smul_eq_mul]

/-- For a fixed split time, the cocycle gives the energy restart identity on a common
event for all continuous, compactly supported tests. The field A supplies the spatially
continuous version at the split time. The volume factor converts the rescaled coordinates
of the restarted noise back to the original coordinates. -/
theorem energyLimit_restart (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1) (s : ℝ≥0)
    {E A ER : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE : IsContJointVersion hX β E) (hA : IsJointVersion hX β A)
    (hAs : ∀ᵐ ω ∂P, Continuous (A s ω))
    (hER : IsContJointVersion (Separable.isSepNoise_restart hX s hk₀.1) β ER)
    {ν νs : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {dens denss : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hL : IsEnergyLimit hX β ν dens)
    (hLs : IsEnergyLimit (Separable.isSepNoise_restart hX s hk₀.1) β νs denss) :
    ∀ᵐ ω ∂P, ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ), Continuous f → HasCompactSupport f →
      matrixIntegral (ν ω) (fun x => f x • dens ω x) =
        (Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * s)) * Real.exp (-(d * (s : ℝ)))) •
          matrixIntegral (νs ω) (fun y =>
            f (Real.exp (-(s : ℝ)) • y) •
              ((A s ω (Real.exp (-(s : ℝ)) • y))ᵀ * denss ω y *
                A s ω (Real.exp (-(s : ℝ)) • y))) := by
  let V := EuclideanSpace ℝ (Fin d)
  let a (y : V) := Real.exp (-(s : ℝ)) • y
  let b (x : V) := Real.exp (s : ℝ) • x
  have hab (x : V) : a (b x) = x := by
    simp only [a, b, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  have hcoc (n : ℕ) : ∀ᵐ ω ∂P, ∀ᵐ x ∂volume,
      E (s + n) ω x = ER n ω (b x) * A s ω x := by
    have hm₁ : Measurable fun p : Ω × V => E (s + n) p.1 p.2 := hE.2.2.1 _
    have hm₂ : Measurable fun p : Ω × V => ER n p.1 (b p.2) :=
      (hER.2.2.1 (n : ℝ≥0)).comp (measurable_fst.prodMk
        (measurable_snd.const_smul (Real.exp (s : ℝ))))
    have hm₃ : Measurable fun p : Ω × V => A s p.1 p.2 := hA.1 _
    have hm₄ (i j : Fin d) : Measurable fun p : Ω × V =>
        (ER n p.1 (b p.2) * A s p.1 p.2) i j := by
      simp only [mul_apply]
      exact Finset.measurable_sum _ fun k _ =>
        ((hm₂.eval (a := i)).eval (a := k)).mul ((hm₃.eval (a := k)).eval (a := j))
    have he : MeasurableSet {p : Ω × V | E (s + n) p.1 p.2 = ER n p.1 (b p.2) * A s p.1 p.2} := by
      have hs : {p : Ω × V | E (s + n) p.1 p.2 = ER n p.1 (b p.2) * A s p.1 p.2} =
          ⋂ i : Fin d, ⋂ j : Fin d, {p | E (s + n) p.1 p.2 i j =
            (ER n p.1 (b p.2) * A s p.1 p.2) i j} := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        exact ⟨fun h i j => congrArg (fun M => M i j) h, Matrix.ext⟩
      rw [hs]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        measurableSet_eq_fun ((hm₁.eval (a := i)).eval (a := j)) (hm₄ i j)
    refine (Measure.ae_ae_comm he).2 (.of_forall fun x => ?_)
    filter_upwards [Separable.sepChaos_restart_ae hX hk₀ hk₀1 β s n x, hE.2.2.2 (s + n) x,
      hER.2.2.2 n (b x), hA.2 s x] with ω h hs ht hAω
    rw [hs, ht, hAω]
    exact h
  have hi (n : ℕ) := ae_locallyIntegrable_energyDensity hd hS hΩ hk₀ hk₀1 hER.2.2 n
  filter_upwards [hL.2 E hE, hLs.2 ER hER, ae_all_iff.2 hcoc, ae_all_iff.2 hi, hAs]
    with ω hω hωs hcω hiω hAω
  intro f hf hfs
  let f' (y : V) := f (a y)
  let A' (y : V) := A s ω (a y)
  let q (n : ℕ) (y : V) := energyDensity σS2 σΩ2 β ER n ω y
  let c := Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * s)) * Real.exp (-(d * (s : ℝ)))
  ext i j
  let g (l k : Fin d) (y : V) := f' y * A' y l i * A' y k j
  have hca : Continuous a := continuous_id.const_smul (Real.exp (-(s : ℝ)))
  have hcg (l k : Fin d) : Continuous (g l k) :=
    ((hf.comp hca).mul ((hAω.comp hca).matrix_elem l i)).mul ((hAω.comp hca).matrix_elem k j)
  have hsg (l k : Fin d) : HasCompactSupport (g l k) := by
    change HasCompactSupport ((f' * fun y => A' y l i) * fun y => A' y k j)
    exact (hfs.comp_smul (Real.exp_ne_zero (-(s : ℝ)))).mul_right.mul_right
  have hz (n : ℕ) : energyM σS2 σΩ2 β E (s + n) f ω i j =
      c * ∑ k, ∑ l, ∫ y, g l k y * q n y l k := by
    let ψ (y : V) := f' y * ((A' y)ᵀ * q n y * A' y) i j
    have he : energyM σS2 σΩ2 β E (s + n) f ω i j =
        Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * s)) * ∫ x, ψ (b x) := by
      rw [← integral_const_mul]
      change (∫ x, f x * energyDensity σS2 σΩ2 β E (s + n) ω x i j) = _
      apply integral_congr_ae
      filter_upwards [hcω n] with x hx
      simp only [ψ, f', A', hab, q, energyDensity, hx, transpose_mul, NNReal.coe_add,
        NNReal.coe_natCast, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
      rw [show -(tensorC σS2 σΩ2 * β ^ 2 * ((s : ℝ) + n)) =
        -(tensorC σS2 σΩ2 * β ^ 2 * s) + -(tensorC σS2 σΩ2 * β ^ 2 * n) by ring,
        Real.exp_add]
      simp only [Matrix.mul_assoc]
      ring
    rw [he, restart_volume_factor s ψ, ← mul_assoc]
    congr 1
    exact restart_integral_conj_apply f' A' (q n) i j
      (fun l k => (hiω n l k).integrable_smul_left_of_hasCompactSupport (hcg l k) (hsg l k))
  have hs : Tendsto (fun n : ℕ => s + (n : ℝ≥0)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left (zero_le : 0 ≤ s))
      tendsto_natCast_atTop_atTop
  have hl := ((continuous_id.matrix_elem i j).tendsto _).comp ((hω f hf hfs).comp hs)
  have hr (l k : Fin d) :
      Tendsto (fun n : ℕ => ∫ y, g l k y * q n y l k) atTop
        (𝓝 (∫ y, g l k y * denss ω y l k ∂νs ω)) :=
    ((continuous_id.matrix_elem l k).tendsto _).comp
      ((hωs (g l k) (hcg l k) (hsg l k)).comp tendsto_natCast_atTop_atTop)
  have hr' := (tendsto_finsetSum Finset.univ fun k _ =>
    tendsto_finsetSum Finset.univ fun l _ => hr l k).const_mul c
  have hEq := tendsto_nhds_unique hl (hr'.congr fun n => (hz n).symm)
  dsimp only [id_eq] at hEq
  rw [hEq, Matrix.smul_apply, smul_eq_mul]
  congr 1
  have : IsLocallyFiniteMeasure (νs ω) := (hLs.1 ω).locallyFinite
  exact (restart_integral_conj_apply f' A' (denss ω) i j (fun l k =>
    (hLs.1 ω).integrable_mul_apply ((hcg l k).integrable_of_hasCompactSupport (hsg l k)) l k)).symm

end MatrixChaos.Energy
