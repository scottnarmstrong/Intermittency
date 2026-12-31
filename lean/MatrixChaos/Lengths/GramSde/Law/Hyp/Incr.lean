module

public import MatrixChaos.Lengths.GramSde.Law.Comp.Defs
public import MatrixChaos.Lengths.GramSde.Law.Hyp.Orth
public import MatrixChaos.Lengths.GramSde.Eq.StepR
import MatrixChaos.Brownian.Indep.Restart
import MatrixChaos.Lengths.GramSde.Stilde.Close
import MatrixChaos.Lengths.Gram.Basic
import MatrixChaos.Frozen.leftBrownian_spec

/-! # The Gram increment `R = gramIncr` is a centred `L²` matrix of energy `O(δ)`

`sections/06-pf-brownian.tex:47`. With `O` the frame of `𝐇_s`, `Ξ = 𝐇^{(s)}_δ`, `a = e^{-κδ}` one has
`R = a Oᵗ ΞᵗΞ O`, so `R - 1 = Oᵗ (a ΞᵗΞ - 1) O` has the energy of `a ΞᵗΞ - 1`, which is the one-step remainder
`gramRemainder a a` plus `a (B + Bᵗ)`. This gives the `p`-bound `E|R - 1|² ≤ Cδ` and `E R = 1` in the form
used by `gramChain_energy_le`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open MatrixChaos.EulerL2
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- `R - 1 = Oᵗ (a ΞᵗΞ - 1) O` for the frame `O` of `𝐇_s`. -/
theorem gramIncr_sub_one_eq (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (s δ : ℝ≥0) (ω : Ω) :
    gramIncr hG β s δ ω - 1 = (gramFrameAt hG β s ω)ᵀ *
      (Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * δ)) •
        ((leftBrownian (hG.shift s) β δ ω)ᵀ * leftBrownian (hG.shift s) β δ ω) - 1) *
      gramFrameAt hG β s ω := by
  have ho := (mem_orthogonalGroup_iff (Fin d) ℝ).1 (gramFrameAt_mem hG β s ω)
  have ho' := (mem_orthogonalGroup_iff' (Fin d) ℝ).1 (gramFrameAt_mem hG β s ω)
  simp only [gramIncr, gramRatio, gramFrameAt, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, transpose_mul, transpose_transpose, Matrix.mul_assoc] at ho ho' ⊢
  rw [← Matrix.mul_assoc (gramFrame _ _) (gramFrame _ _)ᵀ, ho, Matrix.one_mul, ho']

/-- `a ΞᵗΞ - 1 = gramRemainder a a + a (B + Bᵗ)` for `a = e^{-κδ}`, `B = β (G_{s+δ} - G_s)`. -/
theorem gram_incr_V_eq (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (s δ : ℝ≥0) (ω : Ω) :
    Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * δ)) •
        ((leftBrownian (hG.shift s) β δ ω)ᵀ * leftBrownian (hG.shift s) β δ ω) - 1 =
      gramRemainder hG β s δ (Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * δ)))
          (Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * δ))) ω +
        Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * δ)) •
          (β • (G (s + δ) ω - G s ω) + (β • (G (s + δ) ω - G s ω))ᵀ) := by
  have hae : Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * δ)) * Real.exp (tensorC σS2 σΩ2 * β ^ 2 * δ) = 1 := by
    rw [← Real.exp_add]; simp
  simp only [gramRemainder, smul_sub, smul_smul, hae, one_smul]
  abel

theorem measurable_gramFrameAt (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (s : ℝ≥0) :
    Measurable (gramFrameAt hG β s) :=
  (measurable_gramFrame _).comp ((measurable_leftBrownian_augmentedFiltration hG β s).mono
    ((augmentedFiltration P G hG.measurable).le s) le_rfl)

omit [IsProbabilityMeasure P] in
/-- Orthogonal conjugation by the frame keeps the energy and square integrability of a matrix. -/
theorem gram_conj_frame {W : Ω → Matrix (Fin d) (Fin d) ℝ} {O : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hO : ∀ ω, O ω ∈ orthogonalGroup (Fin d) ℝ) (hOm : Measurable O) (hW : Measurable W)
    (hW2 : ∀ i j, MemLp (fun ω => W ω i j) 2 P) :
    (∀ i j, MemLp (fun ω => ((O ω)ᵀ * W ω * O ω) i j) 2 P) ∧
      energy P (fun ω => (O ω)ᵀ * W ω * O ω) = energy P W := by
  have hE : energy P (fun ω => (O ω)ᵀ * W ω * O ω) = energy P W := by
    simp only [energy, frobNorm_conj_orth (hO _)]
  have : MeasurableSpace.CountablyGenerated (Matrix (Fin d) (Fin d) ℝ) := by
    exact inferInstanceAs (MeasurableSpace.CountablyGenerated (Fin d → Fin d → ℝ))
  refine ⟨gram_memLp_entries (gram_measurable_mul (gram_measurable_mul
      (gram_measurable_transpose hOm) hW) hOm) ?_, hE⟩
  simp only [frobNorm_conj_orth (hO _)]
  exact integrable_sq_frobNorm hW2

theorem measurable_gramIncr (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (s δ : ℝ≥0) :
    Measurable (gramIncr hG β s δ) := by
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have : MeasurableAdd₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableAdd₂ (Fin d → Fin d → ℝ))
  have : Measurable fun ω => gramIncr hG β s δ ω - 1 := by
    simp_rw [gramIncr_sub_one_eq]
    have hΞ : Measurable (leftBrownian (hG.shift s) β δ) :=
      (leftBrownian (hG.shift s) β δ).stronglyMeasurable.measurable
    have hO := measurable_gramFrameAt hG β s
    have hg : Measurable fun ω => (leftBrownian (hG.shift s) β δ ω)ᵀ * leftBrownian (hG.shift s) β δ ω :=
      gram_measurable_mul (gram_measurable_transpose hΞ) hΞ
    exact gram_measurable_mul (gram_measurable_mul (gram_measurable_transpose hO)
      (((hg.const_smul (Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * δ)))).sub_const 1 :
        Measurable fun ω => _ - (1 : Matrix (Fin d) (Fin d) ℝ)))) hO
  simpa using this.add_const 1

/-- `R - 1` is independent of the augmented past of the driver at `s`. -/
theorem indep_gramIncr_sub_one (hd : 2 ≤ d) (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (s δ : ℝ≥0) :
    Indep (MeasurableSpace.comap (fun ω => gramIncr hG β s δ ω - 1) inferInstance)
      (augmentedFiltration P G hG.measurable s) P := by
  have : OpensMeasurableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (OpensMeasurableSpace (Fin d → Fin d → ℝ))
  refine indep_of_indep_of_le_left (gramIncr_indep_identDistrib hd hG β s δ).1 ?_
  have h := MeasurableSpace.comap_mono (g := gramIncr hG β s δ)
    (continuous_id.sub continuous_const : Continuous fun M : Matrix (Fin d) (Fin d) ℝ => M - 1).measurable.comap_le
  rw [MeasurableSpace.comap_comp] at h
  exact h

/-- `E R = 1`. -/
theorem integral_gramIncr_sub_one (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (s δ : ℝ≥0) (i j : Fin d) :
    ∫ ω, (gramIncr hG β s δ ω - 1) i j ∂P = 0 := by
  have : OpensMeasurableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (OpensMeasurableSpace (Fin d → Fin d → ℝ))
  have hc : Measurable fun M : Matrix (Fin d) (Fin d) ℝ => (M - 1) i j :=
    ((continuous_id.sub continuous_const).matrix_elem i j).measurable
  have hI := ((gramIncr_indep_identDistrib hd hG β s δ).2.comp hc).integral_eq
  simp only [Function.comp_def] at hI
  rw [hI]
  have h := congrFun (congrFun (Lengths.matrixIntegral_transpose_mul_leftBrownian hd hS hΩ hne hG β δ) i) j
  have hH : ∀ i j, MemLp (fun ω => leftBrownian hG β δ ω i j) 2 P := (leftBrownian_spec hG β δ).1.1
  have hi : Integrable (fun ω => ((leftBrownian hG β δ ω)ᵀ * leftBrownian hG β δ ω) i j) P := by
    simp only [mul_apply, transpose_apply]
    exact integrable_finsetSum _ fun k _ => (hH k i).integrable_mul (hH k j)
  simp only [matrixIntegral, of_apply, Matrix.smul_apply, smul_eq_mul] at h
  simp only [gramP, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul, h, integral_const,
    probReal_univ, one_smul, ← mul_assoc, ← Real.exp_add]
  simp

/-- **The `p`-bound.**  `R - 1` is in `L²` with energy at most `C δ`, uniformly in `s` and `δ ≤ T`. -/
theorem exists_energy_gramIncr_sub_one_le (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (T : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s δ : ℝ≥0, δ ≤ T →
      (∀ i j, MemLp (fun ω => (gramIncr hG β s δ ω - 1) i j) 2 P) ∧
        energy P (fun ω => gramIncr hG β s δ ω - 1) ≤ C * δ := by
  have hκ : 0 ≤ tensorC σS2 σΩ2 * β ^ 2 := mul_nonneg (add_nonneg hS hΩ) (sq_nonneg _)
  obtain ⟨C₁, hC₁, H₁⟩ := gram_remainder_energy hd hS hΩ hne hG β T
  obtain ⟨C₂, hC₂, H₂⟩ := gram_step_energy β hκ hG T
  refine ⟨2 * (C₁ * T + 4 * C₂), by positivity, fun s δ hδ => ?_⟩
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have : MeasurableAdd₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableAdd₂ (Fin d → Fin d → ℝ))
  simp_rw [gramIncr_sub_one_eq]
  set a : ℝ := Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * δ)) with ha
  have ha1 : a ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [δ.coe_nonneg])
  have ha0 : 0 ≤ a := (Real.exp_pos _).le
  set B : Ω → Matrix (Fin d) (Fin d) ℝ := fun ω => β • (G (s + δ) ω - G s ω) with hB
  obtain ⟨hR2, -, hRE⟩ := H₁ s δ hδ a a
  obtain ⟨-, -, hB2, hBE⟩ := H₂ s δ hδ
  have hBT2 : ∀ i j, MemLp (fun ω => (B ω)ᵀ i j) 2 P := fun i j => hB2 j i
  have haB : ∀ i j, MemLp (fun ω => (a • (B ω + (B ω)ᵀ)) i j) 2 P := fun i j =>
    ((hB2 i j).add (hBT2 i j)).const_mul a
  have hV (ω : Ω) : a • ((leftBrownian (hG.shift s) β δ ω)ᵀ * leftBrownian (hG.shift s) β δ ω) - 1 =
      gramRemainder hG β s δ a a ω + a • (B ω + (B ω)ᵀ) := gram_incr_V_eq hG β s δ ω
  have hVm : Measurable fun ω => a • ((leftBrownian (hG.shift s) β δ ω)ᵀ *
      leftBrownian (hG.shift s) β δ ω) - 1 := by
    simp_rw [hV]
    have hBm : Measurable B := ((hG.measurable _).sub (hG.measurable s)).const_smul β
    exact (measurable_gramRemainder hG β s δ a a).add
      ((hBm.add (continuous_id.matrix_transpose.measurable.comp hBm)).const_smul a)
  have hV2 : ∀ i j, MemLp (fun ω => (a • ((leftBrownian (hG.shift s) β δ ω)ᵀ *
      leftBrownian (hG.shift s) β δ ω) - 1) i j) 2 P := fun i j => by
    simp_rw [hV]; exact (hR2 i j).add (haB i j)
  obtain ⟨hc2, hcE⟩ := gram_conj_frame (P := P) (fun ω => gramFrameAt_mem hG β s ω)
    (measurable_gramFrameAt hG β s) hVm hV2
  refine ⟨hc2, hcE.le.trans ?_⟩
  have hE : energy P (fun ω => a • ((leftBrownian (hG.shift s) β δ ω)ᵀ *
      leftBrownian (hG.shift s) β δ ω) - 1) =
      energy P (fun ω => gramRemainder hG β s δ a a ω + a • (B ω + (B ω)ᵀ)) := by
    simp only [energy, hV]
  rw [hE]
  refine (energy_add_le hR2 haB).trans ?_
  have h3 : energy P (fun ω => (B ω)ᵀ) = energy P B := by simp only [energy, gram_frobNorm_transpose]
  have h4 := energy_add_le hB2 hBT2
  rw [h3, gram_energy_smul] at *
  have hδT : (δ : ℝ) ≤ T := hδ
  have hE1 : energy P (gramRemainder hG β s δ a a) ≤ C₁ * (a ^ 2 * (δ : ℝ) ^ 2) := by
    simpa using hRE
  have ha2 : a ^ 2 ≤ 1 := pow_le_one₀ ha0 ha1
  have hδ0 : (0 : ℝ) ≤ δ := δ.coe_nonneg
  have hB0 := energy_nonneg (P := P) B
  have hs : energy P (fun ω => a • (B ω + (B ω)ᵀ)) ≤ a ^ 2 * (4 * (C₂ * δ)) := by
    rw [gram_energy_smul]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg a)
  have hA : a ^ 2 * (δ : ℝ) ^ 2 ≤ T * δ := by
    have h1 : (δ : ℝ) ^ 2 ≤ T * δ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right ha2 (sq_nonneg (δ : ℝ))]
  nlinarith [mul_le_mul_of_nonneg_left hA hC₁, mul_nonneg hC₂ hδ0,
    mul_le_mul_of_nonneg_right ha2 (mul_nonneg hC₂ hδ0)]

end MatrixChaos
