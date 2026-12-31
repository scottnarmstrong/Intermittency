module

public import MatrixChaos.Lengths.GramSde.Eq.Step
public import MatrixChaos.Frozen.Defs.matrixIntegral
import MatrixChaos.Common.Euler.Defs.Brownian
import MatrixChaos.Frozen.leftBrownian_spec
import MatrixChaos.Lengths.Gram.Basic
import MatrixChaos.Lengths.GramSde.Eq.Restart

/-! # The one-step remainder of the Gram matrix

`sections/06-pf-brownian.tex:47`. With `U = 𝐇^{(s)}_δ` and `B = β (G_{s+δ} - G_s)`, the matrix
`R_{a,b} = a (UᵗU - e^{κδ}) - b (B + Bᵗ)` is centred, and has energy `O(δ² a² + δ (a - b)²)`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open MatrixChaos.EulerL2
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- The remainder `a (UᵗU - e^{κδ}) - b (B + Bᵗ)` of one step of the Gram matrix. -/
@[expose] noncomputable def gramRemainder (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (s δ : ℝ≥0)
    (a b : ℝ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  a • ((leftBrownian (hG.shift s) β δ ω)ᵀ * leftBrownian (hG.shift s) β δ ω -
      Real.exp (tensorC σS2 σΩ2 * β ^ 2 * δ) • (1 : Matrix (Fin d) (Fin d) ℝ)) -
    b • (β • (G (s + δ) ω - G s ω) + (β • (G (s + δ) ω - G s ω))ᵀ)

private theorem gram_integral_comb {f g h : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (hh : Integrable h P) (a b c k : ℝ) :
    ∫ ω, (a * f ω + b * g ω + c * h ω + k) ∂P = a * ∫ ω, f ω ∂P + b * ∫ ω, g ω ∂P +
      c * ∫ ω, h ω ∂P + k := by
  rw [integral_add (f := fun ω => a * f ω + b * g ω + c * h ω) (g := fun _ => k)
    (by exact ((hf.const_mul a).add (hg.const_mul b)).add (hh.const_mul c)) (integrable_const k),
    integral_add (f := fun ω => a * f ω + b * g ω) (g := fun ω => c * h ω)
      (by exact (hf.const_mul a).add (hg.const_mul b)) (hh.const_mul c),
    integral_add (f := fun ω => a * f ω) (g := fun ω => b * g ω) (hf.const_mul a) (hg.const_mul b),
    integral_const_mul, integral_const_mul, integral_const_mul]
  simp

private theorem gramRemainder_eq_comp (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (s δ : ℝ≥0) (a b : ℝ) :
    gramRemainder hG β s δ a b = (fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ =>
      a • (p.1ᵀ * p.1 - Real.exp (tensorC σS2 σΩ2 * β ^ 2 * δ) • (1 : Matrix (Fin d) (Fin d) ℝ)) -
        b • (β • p.2 + (β • p.2)ᵀ)) ∘
      (fun ω => (leftBrownian (hG.shift s) β δ ω, G (s + δ) ω - G s ω)) := rfl

/-- The remainder is a measurable function of the step and the increment. -/
theorem measurable_gramRemainder (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (s δ : ℝ≥0) (a b : ℝ) :
    Measurable (gramRemainder hG β s δ a b) := by
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have : MeasurableAdd₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableAdd₂ (Fin d → Fin d → ℝ))
  have htr : Measurable (fun M : Matrix (Fin d) (Fin d) ℝ => Mᵀ) :=
    continuous_id.matrix_transpose.measurable
  have hPD : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hSC : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have hLm : Measurable (leftBrownian (hG.shift s) β δ) :=
    (leftBrownian (hG.shift s) β δ).stronglyMeasurable.measurable
  have hB : Measurable fun ω => β • (G (s + δ) ω - G s ω) :=
    ((hG.measurable _).sub (hG.measurable s)).const_smul β
  exact (((gram_measurable_mul (htr.comp hLm) hLm).sub measurable_const).const_smul a).sub
    ((hB.add (htr.comp hB)).const_smul b)

/-- The remainder is independent of the augmented past of `G` at `s`. -/
theorem indep_gramRemainder (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (s δ : ℝ≥0) (a b : ℝ) :
    Indep (MeasurableSpace.comap (gramRemainder hG β s δ a b) inferInstance)
      (augmentedFiltration P G hG.measurable s) P := by
  refine indep_of_indep_of_le_left (gram_indep_restart hG β s δ) ?_
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have : MeasurableAdd₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableAdd₂ (Fin d → Fin d → ℝ))
  have htr : Measurable (fun M : Matrix (Fin d) (Fin d) ℝ => Mᵀ) :=
    continuous_id.matrix_transpose.measurable
  have hF : Measurable (fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ =>
      a • (p.1ᵀ * p.1 - Real.exp (tensorC σS2 σΩ2 * β ^ 2 * δ) • (1 : Matrix (Fin d) (Fin d) ℝ)) -
        b • (β • p.2 + (β • p.2)ᵀ)) :=
    (((gram_measurable_mul (htr.comp measurable_fst) measurable_fst).sub measurable_const).const_smul
      a).sub ((((measurable_snd).const_smul β).add (htr.comp (measurable_snd.const_smul β))).const_smul b)
  rw [gramRemainder_eq_comp hG β s δ a b]
  exact (hF.comp (comap_measurable _)).comap_le

/-- The remainder is centred, square-integrable, and of energy `O(a² δ² + (a - b)² δ)`. -/
theorem gram_remainder_energy (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (T : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s δ : ℝ≥0, δ ≤ T → ∀ a b : ℝ,
      (∀ i j, MemLp (fun ω => gramRemainder hG β s δ a b ω i j) 2 P) ∧
      (∀ i j, ∫ ω, gramRemainder hG β s δ a b ω i j ∂P = 0) ∧
      energy P (gramRemainder hG β s δ a b) ≤ C * (a ^ 2 * (δ : ℝ) ^ 2 + (a - b) ^ 2 * δ) := by
  have hκ : 0 ≤ tensorC σS2 σΩ2 * β ^ 2 := mul_nonneg (add_nonneg hS hΩ) (sq_nonneg _)
  obtain ⟨C, hC, H⟩ := gram_step_energy β hκ hG T
  refine ⟨8 * C, by positivity, fun s δ hδ a b => ?_⟩
  obtain ⟨hX2, hXE, hB2, hBE⟩ := H s δ hδ
  set U := leftBrownian (hG.shift s) β δ with hU
  set B : Ω → Matrix (Fin d) (Fin d) ℝ := fun ω => β • (G (s + δ) ω - G s ω) with hB
  set e : ℝ := Real.exp (tensorC σS2 σΩ2 * β ^ 2 * δ) with he
  set X : Ω → Matrix (Fin d) (Fin d) ℝ := fun ω => (U ω)ᵀ * U ω - e • (1 : Matrix (Fin d) (Fin d) ℝ) -
    (B ω + (B ω)ᵀ) with hXdef
  have hR (ω : Ω) : gramRemainder hG β s δ a b ω = a • X ω + (a - b) • (B ω + (B ω)ᵀ) := by
    simp only [gramRemainder, hXdef, hB, smul_sub, smul_add, sub_smul]
    abel
  have hBT2 : ∀ i j, MemLp (fun ω => (B ω)ᵀ i j) 2 P := fun i j => hB2 j i
  have hS2 : ∀ i j, MemLp (fun ω => (B ω + (B ω)ᵀ) i j) 2 P := fun i j => (hB2 i j).add (hBT2 i j)
  have haX : ∀ i j, MemLp (fun ω => (a • X ω) i j) 2 P := fun i j => (hX2 i j).const_mul a
  have hcS : ∀ i j, MemLp (fun ω => ((a - b) • (B ω + (B ω)ᵀ)) i j) 2 P := fun i j =>
    (hS2 i j).const_mul (a - b)
  have hRfun : gramRemainder hG β s δ a b = fun ω => a • X ω + (a - b) • (B ω + (B ω)ᵀ) :=
    funext hR
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    rw [hRfun]
    exact (haX i j).add (hcS i j)
  · -- centred
    intro i j
    have hUU : ∫ ω, ((U ω)ᵀ * U ω) i j ∂P = e * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
      have h := Lengths.matrixIntegral_transpose_mul_leftBrownian hd hS hΩ hne (hG.shift s) β δ
      have := congrFun (congrFun h i) j
      simpa [matrixIntegral, he] using this
    have hUi : Integrable (fun ω => ((U ω)ᵀ * U ω) i j) P := by
      have hH : ∀ i j, MemLp (fun ω => U ω i j) 2 P := (leftBrownian_spec (hG.shift s) β δ).1.1
      simp only [mul_apply, transpose_apply]
      exact integrable_finsetSum _ fun k _ => (hH k i).integrable_mul (hH k j)
    have hBi (i j : Fin d) : ∫ ω, B ω i j ∂P = 0 := by
      have hD := (hG.shift s).isEulerDriver β δ
      have := hD.integral_increment (zero_le : (0 : ℝ≥0) ≤ δ) le_rfl i j
      change ∫ ω, (β • (G (s + δ) ω - G s ω)) i j ∂P = 0
      simpa using this
    have hBint (i j : Fin d) : Integrable (fun ω => B ω i j) P := (hB2 i j).integrable one_le_two
    have hint := gram_integral_comb hUi (hBint i j) (hBint j i) a (-b) (-b) (-(a * (e * (1 : Matrix (Fin d) (Fin d) ℝ) i j)))
    have hfun : (fun ω => gramRemainder hG β s δ a b ω i j) = fun ω => a * ((U ω)ᵀ * U ω) i j +
        (-b) * B ω i j + (-b) * B ω j i + (-(a * (e * (1 : Matrix (Fin d) (Fin d) ℝ) i j))) := by
      funext ω
      simp only [hR, Matrix.add_apply, Matrix.smul_apply, transpose_apply, smul_eq_mul, hXdef,
        Matrix.sub_apply]
      ring
    rw [hfun, hint, hUU, hBi, hBi]
    ring
  · rw [hRfun]
    have h1 := energy_add_le haX hcS
    rw [gram_energy_smul, gram_energy_smul] at h1
    have h2 := energy_add_le hB2 hBT2
    have h3 : energy P (fun ω => (B ω)ᵀ) = energy P B := by
      simp only [energy, gram_frobNorm_transpose]
    rw [h3] at h2
    have hC0 := mul_nonneg hC (sq_nonneg (a - b))
    nlinarith [mul_nonneg hC (mul_nonneg (sq_nonneg a) (sq_nonneg (δ : ℝ))), energy_nonneg (P := P) B,
      mul_nonneg (sq_nonneg (a - b)) (energy_nonneg (P := P) B)]

end MatrixChaos
