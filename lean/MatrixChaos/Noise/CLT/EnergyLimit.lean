module

public import MatrixChaos.Frozen.Defs.IsEnergyLimit
public import MatrixChaos.Frozen.Defs.energyM
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.frob
public import MatrixChaos.Frozen.Defs.frobNorm
public import MatrixChaos.Frozen.Defs.energyDensity
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Common.Radon.Basic
import MatrixChaos.Energy.Sub.DensityBounds
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Frozen.exists_isContJointVersion_sepChaos
import MatrixChaos.Kernel.K2
import MatrixChaos.Noise.CLT.EnergyMean

/-! # The vague limit of the energy, tested against `Φᵗ Φ`

`sections/10-pf-noise.tex:54–55`: `V_s = (c/d) ∫ tr(Φᵗ Φ 𝓟_s) dx → (c/d) ∫ tr(Φᵗ Φ Π) dν` almost
surely along the integers, for `Φ ∈ C_c`, by `IsEnergyLimit`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Noise

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ} {hX : IsSepNoise P X (1 / 2) (1 / 2) k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- Two jointly measurable versions agree, at a fixed time, for almost every `(ω, x)`. -/
theorem ae_ae_eq_of_isJointVersion {E'' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsJointVersion hX β E') (hE'' : IsJointVersion hX β E'') (t : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), E' t ω x = E'' t ω x := by
  have hm : MeasurableSet {p : Ω × EuclideanSpace ℝ (Fin d) | E' t p.1 p.2 = E'' t p.1 p.2} := by
    have hs : {p : Ω × EuclideanSpace ℝ (Fin d) | E' t p.1 p.2 = E'' t p.1 p.2} =
        ⋂ i : Fin d, ⋂ j : Fin d, {p | E' t p.1 p.2 i j = E'' t p.1 p.2 i j} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h i j => congrArg (fun A => A i j) h, Matrix.ext⟩
    rw [hs]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurableSet_eq_fun ((hE'.1 t).eval.eval) ((hE''.1 t).eval.eval)
  exact (Measure.ae_ae_comm hm).2 <|
    ae_of_all _ fun x => (hE'.2 t x).trans (hE''.2 t x).symm


/-- `V_n → V_∞` almost surely, for `Φ ∈ C_c` vanishing outside the ball `B(0, R)`. -/
theorem ae_tendsto_integral_frob_energyDensity (hd : 2 ≤ d) (hk : SatisfiesK2 k₀ 1 φ)
    (hE' : IsJointVersion hX β E') {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hν : IsEnergyLimit hX β ν dens) {Φ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hΦc : Continuous Φ) (hΦs : HasCompactSupport Φ) {F : ℝ} (hΦb : ∀ x, frobNorm (Φ x) ≤ F)
    {R : ℝ} (hR : ∀ x, x ∉ Metric.ball 0 R → Φ x = 0) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => ∫ x in Metric.ball 0 R,
        frob ((Φ x)ᵀ * Φ x) (energyDensity (1 / 2) (1 / 2) β E' n ω x)) atTop
      (𝓝 (∫ x, frob ((Φ x)ᵀ * Φ x) (dens ω x) ∂ν ω)) := by
  have hk1 := SatisfiesK2.satisfiesK1 hd hk
  have hk0 : k₀ 0 = 1 := Kernel.k2_apply_zero hk
  obtain ⟨E'', hE''⟩ := exists_isContJointVersion_sepChaos hd (by norm_num) (by norm_num)
    (by simp) hk1 hk0 hX β
  let g (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) : ℝ := ((Φ x)ᵀ * Φ x) i j
  have hgc (i j : Fin d) : Continuous (g i j) := by
    simp only [g, Matrix.mul_apply, transpose_apply]
    exact continuous_finsetSum _ fun k _ => ((hΦc.matrix_elem k i).mul (hΦc.matrix_elem k j))
  have hgs (i j : Fin d) : HasCompactSupport (g i j) :=
    hΦs.mono fun x hx => by
      intro h
      apply hx
      simp [g, h]
  have hg0 (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) (hx : x ∉ Metric.ball 0 R) : g i j x = 0 := by
    simp [g, hR x hx]
  have hΦm : Measurable Φ := hΦc.measurable
  have hb : Bornology.IsBounded (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) := Metric.isBounded_ball
  have hint (n : ℕ) (i j : Fin d) : ∀ᵐ ω ∂P, Integrable (fun x => g i j x *
      energyDensity (1 / 2) (1 / 2) β E' n ω x i j) (volume.restrict (Metric.ball 0 R)) :=
    (integrable_prod_gram_energyDensity hX hd hk hE' hΦm hΦb hb n i j).prod_right_ae
  have hee (n : ℕ) := ae_ae_eq_of_isJointVersion hE' hE''.2.2 (n : ℝ≥0)
  filter_upwards [hν.2 E'' hE'', ae_all_iff.2 hee, ae_all_iff.2 fun n => ae_all_iff.2 fun i =>
    ae_all_iff.2 (hint n i)] with ω hω hee hint
  have hsum (n : ℕ) : ∫ x in Metric.ball 0 R,
      frob ((Φ x)ᵀ * Φ x) (energyDensity (1 / 2) (1 / 2) β E' n ω x) =
      ∑ i, ∑ j, energyM (1 / 2) (1 / 2) β E'' n (g i j) ω i j := by
    simp only [frob_eq_sum_entries]
    rw [integral_sum_sum Finset.univ Finset.univ _ (fun i j => hint n i j)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [energyM, matrixIntegral, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    have h1 : ∫ x in Metric.ball 0 R, g i j x * energyDensity (1 / 2) (1 / 2) β E' n ω x i j =
        ∫ x in Metric.ball 0 R, g i j x * energyDensity (1 / 2) (1 / 2) β E'' n ω x i j :=
      setIntegral_congr_ae Metric.isOpen_ball.measurableSet
        ((hee n).mono fun x hx _ => by simp only [energyDensity, hx])
    rw [h1]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun x => g i j x *
      energyDensity (1 / 2) (1 / 2) β E'' n ω x i j) fun x hx => by simp [hg0 i j x hx]
  simp only [hsum]
  have hlim (i j : Fin d) : Tendsto (fun n : ℕ => energyM (1 / 2) (1 / 2) β E'' n (g i j) ω i j)
      atTop (𝓝 ((matrixIntegral (ν ω) fun x => g i j x • dens ω x) i j)) :=
    (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (hω (g i j) (hgc i j) (hgs i j)) i) j).comp
      tendsto_natCast_atTop_atTop
  have h : Tendsto (fun n : ℕ => ∑ i, ∑ j, energyM (1 / 2) (1 / 2) β E'' n (g i j) ω i j) atTop
      (𝓝 (∑ i, ∑ j, (matrixIntegral (ν ω) fun x => g i j x • dens ω x) i j)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => hlim i j
  convert h using 2
  have := (hν.1 ω).locallyFinite
  have hI (i j : Fin d) : Integrable (fun x => g i j x * dens ω x i j) (ν ω) :=
    (hν.1 ω).integrable_mul_apply ((hgc i j).integrable_of_hasCompactSupport (hgs i j)) i j
  simp only [frob_eq_sum_entries]
  rw [integral_sum_sum Finset.univ Finset.univ _ hI]
  simp only [matrixIntegral, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, g]

end MatrixChaos.Noise
