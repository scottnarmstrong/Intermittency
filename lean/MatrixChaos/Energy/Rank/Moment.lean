module

public import MatrixChaos.Energy.Rank.Algebra
public import MatrixChaos.Separable.Restart.Noise
public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.energyDensity
import MatrixChaos.Separable.Mart.Moments
import MatrixChaos.Separable.Restart.Chaos
import MatrixChaos.Frozen.integral_wedgeNorm_leftBrownian
import MatrixChaos.Frozen.sepChaos_eq_leftBrownian
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Instances.Matrix

/-! The area and trace moments used when testing the restarted energy measure. -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal

namespace MatrixChaos.Energy

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}

theorem continuous_coordinateWedge (e : Fin 2 → Fin d) :
    Continuous (fun H : Matrix (Fin d) (Fin d) ℝ => wedgeNorm (fun a => H.col (e a))) := by
  change Continuous (fun H : Matrix (Fin d) (Fin d) ℝ => principalArea e (Hᵀ * H))
  exact (continuous_principalArea e).comp (continuous_id.matrix_transpose.mul continuous_id)

private theorem lintegral_trace_energyDensity (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk : SatisfiesK1 k₀) (hk1 : k₀ 0 = 1)
    {A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA : IsJointVersion hX β A) (u : ℝ≥0) (y : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ ω, ENNReal.ofReal (energyDensity σS2 σΩ2 β A u ω y).trace ∂P = d := by
  let c := tensorC σS2 σΩ2 * β ^ 2 * u
  have he (ω : Ω) : (energyDensity σS2 σΩ2 β A u ω y).trace =
      Real.exp (-c) * ∑ i, ∑ j, A u ω y i j * A u ω y i j := by
    rw [energyDensity, trace_smul, smul_eq_mul]
    simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply]
    rw [Finset.sum_comm]
  have hi (i j : Fin d) : Integrable (fun ω => A u ω y i j * A u ω y i j) P :=
    (Separable.sepMart_memLp_entry hA u y i j).integrable_mul
      (Separable.sepMart_memLp_entry hA u y i j)
  simp_rw [he]
  have hint : Integrable (fun ω => Real.exp (-c) * ∑ i, ∑ j, A u ω y i j * A u ω y i j) P :=
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (.of_forall fun _ => mul_nonneg (Real.exp_nonneg _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _)),
    integral_const_mul, integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  simp_rw [integral_finsetSum _ fun j _ => hi _ j]
  have hne : (σS2, σΩ2) ≠ (0, 0) := fun h => hS.ne' (congrArg Prod.fst h)
  rw [Separable.sepMart_integral_pairing hd hS.le hΩ hne hk hk1 hA u y y,
    show kernelK k₀ u y y = u by simp [kernelK, hk1],
    show β ^ 2 * tensorC σS2 σΩ2 * u = c by unfold c; ring,
    mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  exact ENNReal.ofReal_natCast d

private theorem lintegral_coordinateWedge (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk : SatisfiesK1 k₀) (hk1 : k₀ 0 = 1) (hβ : β ≠ 0)
    {A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA : IsJointVersion hX β A) (s : ℝ≥0) (x : EuclideanSpace ℝ (Fin d))
    {e : Fin 2 → Fin d} (he : Function.Injective e) :
    ∫⁻ ω, ENNReal.ofReal (wedgeNorm (fun a => (A s ω x).col (e a))) ∂P =
      ENNReal.ofReal (Real.exp ((tensorC σS2 σΩ2 - 2 * lambdaS d σS2) * β ^ 2 * s)) := by
  let v (a : Fin 2) : Fin d → ℝ := Pi.single (e a) 1
  have hv (a b : Fin 2) : v a ⬝ᵥ v b = if a = b then 1 else 0 := by
    rw [show v a = Pi.single (e a) 1 from rfl, single_dotProduct, one_mul]
    by_cases hab : a = b
    · subst b
      simp only [v, Pi.single_eq_same, ite_true]
    · simp only [v, Pi.single_eq_of_ne (fun h => hab (he h)), hab, ite_false]
  have hne : (σS2, σΩ2) ≠ (0, 0) := fun h => hS.ne' (congrArg Prod.fst h)
  obtain ⟨hG, hEq⟩ := sepChaos_eq_leftBrownian hd hS.le hΩ hne hk hk1 hX β x
  obtain ⟨hi, hI⟩ := integral_wedgeNorm_leftBrownian hd hS hΩ hG hβ hv s
  rw [lintegral_congr_ae (g := fun ω => ENNReal.ofReal
    (wedgeNorm (fun a => leftBrownian hG β s ω *ᵥ v a))) ?_,
    ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => Real.sqrt_nonneg _), hI]
  filter_upwards [hA.2 s x] with ω hω
  simp only [hω, hEq, v, mulVec_single_one]

/-- At each spatial point the early area and the finite-time restarted trace are
independent. Their product has the mean given by the area moment times the dimension. -/
theorem lintegral_coordinateWedge_mul_restartTrace
    (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk : SatisfiesK1 k₀) (hk1 : k₀ 0 = 1) (hβ : β ≠ 0)
    (s u : ℝ≥0)
    {A R : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA : IsJointVersion hX β A)
    (hR : IsJointVersion (Separable.isSepNoise_restart hX s hk.1) β R)
    {e : Fin 2 → Fin d} (he : Function.Injective e) (y : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ ω, ENNReal.ofReal (wedgeNorm (fun a => (A s ω (Real.exp (-(s : ℝ)) • y)).col (e a))) *
      ENNReal.ofReal (energyDensity σS2 σΩ2 β R u ω y).trace ∂P =
      ENNReal.ofReal (Real.exp ((tensorC σS2 σΩ2 - 2 * lambdaS d σS2) * β ^ 2 * s)) * d := by
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let x := Real.exp (-(s : ℝ)) • y
  let Z := sepChaos (Separable.isSepNoise_restart hX s hk.1) β u y
  let W (M : Matrix (Fin d) (Fin d) ℝ) :=
    ENNReal.ofReal (Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * u)) * (Mᵀ * M).trace)
  let F (ω : Ω) := ENNReal.ofReal (wedgeNorm (fun a => (A s ω x).col (e a)))
  set 𝓕 := augmentedFiltration P X (fun t => Measurable.of_eval (hX.measurable t)) s
  let : MeasurableSpace Ω := mΩ
  have hy : Real.exp (s : ℝ) • x = y := by
    simp only [x, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  let Z' (_ : Unit) := x
  have hind := Separable.indep_sepChaos_band_past hX hk hk1 β
    (show s ≤ s + u from le_add_of_nonneg_right (zero_le : 0 ≤ u)) Z'
  simp only [add_tsub_cancel_left, Z', hy] at hind
  set M := MeasurableSpace.comap (fun ω (_ : Unit) => Z ω) inferInstance
  let : MeasurableSpace Ω := mΩ
  have hM : M ≤ mΩ := (Measurable.of_eval fun _ : Unit => Z.measurable).comap_le
  have h𝓕 : 𝓕 ≤ mΩ := (augmentedFiltration P X (fun t => Measurable.of_eval (hX.measurable t))).le s
  have hW : Measurable W := by
    refine ENNReal.measurable_ofReal.comp ((Continuous.measurable ?_).const_mul _)
    exact continuous_finsetSum _ fun i _ =>
      (continuous_id.matrix_transpose.mul continuous_id).matrix_elem i i
  have hZW : Measurable[M] (W ∘ Z) :=
    hW.comp ((measurable_pi_apply ()).comp (comap_measurable (fun ω (_ : Unit) => Z ω)))
  have hF : Measurable[𝓕] F := ENNReal.measurable_ofReal.comp
    ((continuous_coordinateWedge e).measurable.comp
      (Separable.stronglyMeasurable_sepChaos_filtration hX hk1 β hA s x).measurable)
  have heq : (fun ω => ENNReal.ofReal (energyDensity σS2 σΩ2 β R u ω y).trace) =ᵐ[P] W ∘ Z :=
    (hR.2 u y).mono fun ω hω => by simp only [W, Z, Function.comp_apply,
      energyDensity, hω, trace_smul, smul_eq_mul]
  change (∫⁻ ω, F ω * ENNReal.ofReal (energyDensity σS2 σΩ2 β R u ω y).trace ∂P) = _
  rw [lintegral_congr_ae (heq.mono fun ω hω => congrArg (F ω * ·) hω),
    lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace h𝓕 hM hind.symm hF hZW,
    ← lintegral_congr_ae heq, lintegral_trace_energyDensity hd hS hΩ hk hk1 hR u y]
  exact congrArg (· * (d : ℝ≥0∞)) (lintegral_coordinateWedge hd hS hΩ hk hk1 hβ hA s x he)

end MatrixChaos.Energy
