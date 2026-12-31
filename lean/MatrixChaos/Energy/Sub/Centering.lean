module

public import MatrixChaos.Energy.Sub.DensityBounds
public import MatrixChaos.Separable.Restart.Chaos
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import MatrixChaos.Common.FieldLaw.Freezing
import MatrixChaos.Frozen.leftBrownian_spec
import MatrixChaos.Frozen.sepChaos_eq_leftBrownian
import MatrixChaos.Lengths.Gram.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-! Conditional centering at a spatial point after enlarging the past by other bands. -/

public section

open MeasureTheory ProbabilityTheory Matrix TopologicalSpace
open scoped NNReal ENNReal

namespace MatrixChaos.Energy

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

omit [IsProbabilityMeasure P] in
private theorem integral_gram_mul_fixed {B : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hB : ∀ i j, MemLp (fun ω => B ω i j) 2 P)
    (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    Integrable (fun ω => ((B ω * A)ᵀ * (B ω * A)) i j) P ∧
      (∫ ω, ((B ω * A)ᵀ * (B ω * A)) i j ∂P) =
        (Aᵀ * matrixIntegral P (fun ω => (B ω)ᵀ * B ω) * A) i j := by
  let G (ω : Ω) := (B ω)ᵀ * B ω
  have hG a b : Integrable (fun ω => G ω a b) P := by
    simp only [G, Matrix.mul_apply, transpose_apply]
    exact integrable_finsetSum Finset.univ fun k _ => (hB k a).integrable_mul (hB k b)
  have he (ω : Ω) : (B ω * A)ᵀ * (B ω * A) = Aᵀ * G ω * A := by
    simp only [G, transpose_mul, Matrix.mul_assoc]
  have hi (k : Fin d) : Integrable (fun ω => (Aᵀ * G ω) i k) P := by
    simp only [Matrix.mul_apply]
    exact integrable_finsetSum Finset.univ fun a _ => (hG a k).const_mul _
  have hI : Integrable (fun ω => (Aᵀ * G ω * A) i j) P := by
    simp only [Matrix.mul_apply (N := A)]
    exact integrable_finsetSum Finset.univ fun k _ => (hi k).mul_const _
  simp only [he]
  refine ⟨hI, ?_⟩
  simp only [Matrix.mul_apply (N := A)]
  rw [integral_finsetSum _ fun k _ => (hi k).mul_const _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_mul_const]
  simp only [Matrix.mul_apply (M := Aᵀ)]
  rw [integral_finsetSum _ fun a _ => (hG a k).const_mul _]
  simp only [integral_const_mul, matrixIntegral, Matrix.of_apply, G]

/-- At each spatial point, the energy increment is centered for any sigma-algebra containing the
past and independent of the restarted band at that point. -/
theorem condExp_energyDensity_sub_eq_zero
    (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2) (hne : (σS2, σΩ2) ≠ (0, 0))
    (hk : SatisfiesK1 k₀) (hk1 : k₀ 0 = 1) (hE : IsJointVersion hX β E)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (s u : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d)
    (hpast : (@augmentedFiltration Ω mΩ P _ _ X (fun t => @Measurable.of_eval _ _ _ mΩ _ _
      (@IsSepNoise.measurable d Ω mΩ P X σS2 σΩ2 k₀ hX t))) s ≤ m)
    (hband : Indep (MeasurableSpace.comap
      (@sepChaos d Ω mΩ P _ _ σS2 σΩ2 k₀
        (@Separable.isSepNoise_restart d Ω mΩ P X σS2 σΩ2 k₀ hX s hk.1) β u (Real.exp (s : ℝ) • x))
        inferInstance) m P) :
    P[(fun ω => energyDensity σS2 σΩ2 β E (s + u) ω x i j -
      energyDensity σS2 σΩ2 β E s ω x i j) | m] =ᵐ[P] 0 := by
  let _ : MeasurableSpace Ω := mΩ
  let B := sepChaos (Separable.isSepNoise_restart hX s hk.1) β u (Real.exp (s : ℝ) • x)
  let c := tensorC σS2 σΩ2 * β ^ 2
  let g (p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) :=
    Real.exp (-(c * ((s + u : ℝ≥0) : ℝ))) * ((p.2 * p.1)ᵀ * (p.2 * p.1)) i j -
      Real.exp (-(c * s)) * (p.1ᵀ * p.1) i j
  have hg : Measurable g := by
    dsimp only [g, Matrix.mul_apply, transpose_apply]
    have h₁ (i j : Fin d) :
        Measurable fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ => p.1 i j :=
      measurable_fst.eval.eval
    have h₂ (i j : Fin d) :
        Measurable fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ => p.2 i j :=
      measurable_snd.eval.eval
    fun_prop
  let : PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hA : Measurable[m] (fun ω => E s ω x) := (Separable.stronglyMeasurable_sepChaos_filtration hX hk1 β hE s x).measurable.mono
    hpast le_rfl
  have hD (t : ℝ≥0) : Integrable (fun ω => energyDensity σS2 σΩ2 β E t ω x i j) P := by
    have h := (integral_abs_energyDensity_rpow_le hd hS hΩ hne hk hk1 hE t x i j (q := 1) le_rfl).1
    have hm' := (measurable_energyDensity_apply hE t i j).comp
      (measurable_id.prodMk (measurable_const (a := x)))
    refine (integrable_norm_iff hm'.aestronglyMeasurable).1 ?_
    simpa only [Real.rpow_one, Real.norm_eq_abs, Function.comp_apply, id_eq] using h
  have he : (fun ω => energyDensity σS2 σΩ2 β E (s + u) ω x i j -
      energyDensity σS2 σΩ2 β E s ω x i j) =ᵐ[P] fun ω => g (E s ω x, B ω) := by
    filter_upwards [hE.2 (s + u) x, hE.2 s x, Separable.sepChaos_restart_ae hX hk hk1 β s u x]
      with ω h₁ h₂ h₃
    simp only [g, B, c, energyDensity, Matrix.smul_apply, smul_eq_mul, h₁, h₃, ← h₂]
  refine ((condExp_congr_ae (m := m) he).trans
    (condExp_comp_indep_eq hm hA B.measurable hband hg ((hD _ |>.sub (hD _)).congr he))).trans ?_
  obtain ⟨hG', hB⟩ := sepChaos_eq_leftBrownian hd hS hΩ hne hk hk1
    (Separable.isSepNoise_restart hX s hk.1) β (Real.exp (s : ℝ) • x)
  have hmean := Lengths.matrixIntegral_transpose_mul_leftBrownian hd hS hΩ hne hG' β u
  have hLp := (leftBrownian_spec hG' β u).1.1
  refine .of_forall fun ω => ?_
  let A := E s ω x
  have hI := integral_gram_mul_fixed hLp A i j
  have hec : Real.exp (-(c * ((s + u : ℝ≥0) : ℝ))) * Real.exp (c * u) =
      Real.exp (-(c * s)) := by
    rw [← Real.exp_add, NNReal.coe_add]
    congr 1
    ring
  change (∫ ω', g (A, B ω') ∂P) = 0
  have hBeq : B = leftBrownian hG' β u := hB u
  rw [hBeq]
  simp only [g]
  rw [integral_sub (hI.1.const_mul _) (integrable_const _), integral_const_mul,
    hI.2, hmean, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul,
    integral_const, probReal_univ, one_smul, ← mul_assoc, hec, sub_self]

end MatrixChaos.Energy
