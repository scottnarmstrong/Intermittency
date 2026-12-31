module

public import MatrixChaos.Lengths.GramSde.Law.Comp.Defs
public import MatrixChaos.Frozen.Defs.matrixIntegral
import MatrixChaos.Brownian.Indep.Restart
import MatrixChaos.Lengths.GramSde.Eq.Orth
import MatrixChaos.Lengths.GramSde.Stilde.Close
import MatrixChaos.Triadic.Mart.Mean
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # The comparator increments are centred, square integrable and independent of the past

`sections/06-pf-brownian.tex:47`. With `φ = (1/d) E tr exp(2βΔS)` the law of `ΔS` is orthogonally
invariant, so `E exp(2βΔS) = φ·1` (a scalar matrix), `φ > 0`, and `E T(ΔS) = 1`. Since
`R^E_k = T(Σ_k)` with `Σ_k` independent of the past and distributed as `ΔS_k`, the matrices
`R^E_k - 1` are centred, in `L²`, and independent of `𝒢_k` (the form used by `gramChain_energy_le`).
-/

public section

open MeasureTheory ProbabilityTheory Matrix NormedSpace
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- The normalization `φ = (1/d) E tr exp(2βZ)` of the comparator map `T`. -/
@[expose] noncomputable def gramPhi (β : ℝ) (P : Measure Ω) (Z : Ω → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (d : ℝ)⁻¹ * ∫ ω, (exp ((2 * β) • Z ω)).trace ∂P

private theorem trace_exp_pos [Nonempty (Fin d)] {A : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ = A) :
    0 < (exp A).trace := by
  set B := exp ((1 / 2 : ℝ) • A) with hB
  have hBt : Bᵀ = B := by rw [hB, ← Matrix.exp_transpose, transpose_smul, hA]
  have hBB : exp A = Bᴴ * B := by
    rw [conjTranspose_eq_transpose_of_trivial, hBt, hB,
      ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
    norm_num
  have hinj : Function.Injective B.mulVec := by
    rw [Matrix.mulVec_injective_iff_isUnit]; exact Matrix.isUnit_exp _
  rw [hBB]
  exact (Matrix.PosDef.conjTranspose_mul_self _ hinj).trace_pos

private theorem continuous_trace_exp (β : ℝ) :
    Continuous fun A : Matrix (Fin d) (Fin d) ℝ => (exp ((2 * β) • A)).trace :=
  continuous_finsetSum _ fun i _ => by
    have := Triadic.continuous_matrixExp (d := d)
    fun_prop

omit [IsProbabilityMeasure P] in
private theorem hasGaussianLaw_gramDS (hG : IsSlBrownian P G σS2 σΩ2) (s δ : ℝ≥0) :
    HasGaussianLaw (gramDS G s δ) P :=
  have h : IsGaussianProcess (E := Fin d → Fin d → ℝ) (gramSym fun u ω => G (s + u) ω - G s ω) P :=
    (isSlBrownian_gramSym (hG.shift s)).gaussian
  h.hasGaussianLaw_eval δ

private theorem transpose_gramDS (s δ : ℝ≥0) (ω : Ω) :
    (gramDS G s δ ω)ᵀ = gramDS G s δ ω := by
  simp [gramDS, gramSym, add_comm]

private theorem integrable_exp_gramDS (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (s δ : ℝ≥0)
    (i j : Fin d) : Integrable (fun ω => exp ((2 * β) • gramDS G s δ ω) i j) P :=
  (Triadic.memLp_gaussianExp_entry (hasGaussianLaw_gramDS hG s δ) (2 * β) i j
    ENNReal.one_ne_top).integrable le_rfl

theorem gramPhi_pos (hG : IsSlBrownian P G σS2 σΩ2) [Nonempty (Fin d)] (β : ℝ)
    (s δ : ℝ≥0) : 0 < gramPhi β P (gramDS G s δ) := by
  have hint : Integrable (fun ω => (exp ((2 * β) • gramDS G s δ ω)).trace) P :=
    integrable_finsetSum _ fun i _ => integrable_exp_gramDS hG β s δ i i
  have hpos : ∀ ω, 0 < (exp ((2 * β) • gramDS G s δ ω)).trace := fun ω =>
    trace_exp_pos (by rw [transpose_smul, transpose_gramDS])
  refine mul_pos (inv_pos.2 (Nat.cast_pos.2 (Fin.pos_iff_nonempty.2 inferInstance))) ?_
  have hs : Function.support (fun ω => (exp ((2 * β) • gramDS G s δ ω)).trace) = Set.univ :=
    Set.eq_univ_of_forall fun ω => Function.mem_support.2 (hpos ω).ne'
  rw [integral_pos_iff_support_of_nonneg (fun ω => (hpos ω).le) hint, hs, measure_univ]
  exact one_pos

omit [IsProbabilityMeasure P] in
/-- `φ` does not depend on the starting time `s`. -/
theorem gramPhi_gramDS (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (s δ : ℝ≥0) :
    gramPhi β P (gramDS G s δ) = gramPhi β P (gramDS G 0 δ) := by
  have : OpensMeasurableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (OpensMeasurableSpace (Fin d → Fin d → ℝ))
  unfold gramPhi
  congr 1
  exact ((identDistrib_gramDS hG hG s 0 δ).comp (continuous_trace_exp β).measurable).integral_eq

/-- `E T(ΔS) = 1` for `φ = (1/d) E tr exp(2βΔS)`: the expectation is a scalar matrix. -/
theorem matrixIntegral_gramT (hd : 2 ≤ d) (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (s δ : ℝ≥0) :
    matrixIntegral P (fun ω => gramT β (gramPhi β P (gramDS G s δ)) (gramDS G s δ ω)) = 1 := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : OpensMeasurableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (OpensMeasurableSpace (Fin d → Fin d → ℝ))
  have h1 := Triadic.matrixIntegral_eq_trace_smul_one_of_orthogonal
    (G := fun ω => exp ((2 * β) • gramDS G s δ ω)) (integrable_exp_gramDS hG β s δ) fun R hR => by
    have h := (identDistrib_conj_gramDS hd hG s δ hR).comp
      (Triadic.continuous_matrixExp.comp (continuous_id.const_smul (2 * β))).measurable
    change IdentDistrib (fun ω => exp ((2 * β) • (R * gramDS G s δ ω * Rᵀ)))
      (fun ω => exp ((2 * β) • gramDS G s δ ω)) P P at h
    have he (ω : Ω) : exp ((2 * β) • (R * gramDS G s δ ω * Rᵀ)) =
        R * exp ((2 * β) • gramDS G s δ ω) * Rᵀ := by
      simpa only [Matrix.mul_smul, Matrix.smul_mul] using
        Triadic.matrixExp_orthogonalConj (A := (2 * β) • gramDS G s δ ω) hR
    simpa only [he] using h
  have hφ := (gramPhi_pos hG β s δ).ne'
  ext i j
  have h2 := congrFun (congrFun h1 i) j
  simp only [matrixIntegral, of_apply, Matrix.smul_apply, smul_eq_mul] at h2 ⊢
  change _ = gramPhi β P (gramDS G s δ) * _ at h2
  simp only [gramT, Matrix.smul_apply, smul_eq_mul]
  rw [integral_const_mul, h2, ← mul_assoc, inv_mul_cancel₀ hφ, one_mul]

theorem measurable_gramCompIncr_sub_one (hG : IsSlBrownian P G σS2 σΩ2) (β φ : ℝ) (s δ : ℝ≥0) :
    Measurable fun ω => gramCompIncr hG β φ s δ ω - 1 := by
  have hO : Measurable (gramFrameAt hG β s) := (measurable_gramFrame _).comp
    ((measurable_leftBrownian_augmentedFiltration hG β s).mono
      ((augmentedFiltration P G hG.measurable).le s) le_rfl)
  have hD : Measurable (gramDS G s δ) := measurable_gramDS (hG.measurable _) (hG.measurable _)
  have : OpensMeasurableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (OpensMeasurableSpace (Fin d → Fin d → ℝ))
  have hc : Continuous fun A : Matrix (Fin d) (Fin d) ℝ => gramT β φ A - 1 :=
    (continuous_gramT β φ).sub continuous_const
  have h : Measurable fun ω => (gramFrameAt hG β s ω)ᵀ * gramDS G s δ ω * gramFrameAt hG β s ω :=
    gram_measurable_mul (gram_measurable_mul (gram_measurable_transpose hO) hD) hO
  have e : (fun ω => gramCompIncr hG β φ s δ ω - 1) =
      (fun A => gramT β φ A - 1) ∘ gramRot hG β s δ := by
    funext ω; simp [gramCompIncr_eq]
  rw [e]
  exact hc.measurable.comp h

/-- `R^E - 1` is independent of the augmented past at `s`. -/
theorem indep_gramCompIncr_sub_one (hd : 2 ≤ d) (hG : IsSlBrownian P G σS2 σΩ2) (β φ : ℝ)
    (s δ : ℝ≥0) :
    Indep (MeasurableSpace.comap (fun ω => gramCompIncr hG β φ s δ ω - 1) inferInstance)
      (augmentedFiltration P G hG.measurable s) P := by
  have : OpensMeasurableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (OpensMeasurableSpace (Fin d → Fin d → ℝ))
  have hc : Measurable fun A : Matrix (Fin d) (Fin d) ℝ => gramT β φ A - 1 :=
    ((continuous_gramT β φ).sub continuous_const).measurable
  refine indep_of_indep_of_le_left (gramRot_indep_identDistrib hd hG β s δ).1 ?_
  have e : (fun ω => gramCompIncr hG β φ s δ ω - 1) =
      (fun A => gramT β φ A - 1) ∘ gramRot hG β s δ := by
    funext ω; simp [gramCompIncr_eq]
  have h := MeasurableSpace.comap_mono (g := gramRot hG β s δ) hc.comap_le
  rw [MeasurableSpace.comap_comp, ← e] at h
  exact h

private theorem identDistrib_entry (hd : 2 ≤ d) (hG : IsSlBrownian P G σS2 σΩ2) (β φ : ℝ)
    (s δ : ℝ≥0) (i j : Fin d) :
    IdentDistrib (fun ω => (gramCompIncr hG β φ s δ ω - 1) i j)
      (fun ω => (gramT β φ (gramDS G s δ ω) - 1) i j) P P := by
  have : OpensMeasurableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (OpensMeasurableSpace (Fin d → Fin d → ℝ))
  have hc : Measurable fun A : Matrix (Fin d) (Fin d) ℝ => (gramT β φ A - 1) i j :=
    (((continuous_gramT β φ).sub continuous_const).matrix_elem i j).measurable
  have e : (fun ω => (gramCompIncr hG β φ s δ ω - 1) i j) =
      (fun A : Matrix (Fin d) (Fin d) ℝ => (gramT β φ A - 1) i j) ∘ gramRot hG β s δ := by
    funext ω; simp [gramCompIncr_eq]
  rw [e]
  exact (gramRot_indep_identDistrib hd hG β s δ).2.comp hc

/-- `R^E - 1` is square integrable. -/
theorem memLp_gramCompIncr_sub_one (hd : 2 ≤ d) (hG : IsSlBrownian P G σS2 σΩ2) (β φ : ℝ)
    (s δ : ℝ≥0) (i j : Fin d) :
    MemLp (fun ω => (gramCompIncr hG β φ s δ ω - 1) i j) 2 P := by
  refine (identDistrib_entry hd hG β φ s δ i j).symm.memLp_snd ?_
  have h := ((Triadic.memLp_gaussianExp_entry (hasGaussianLaw_gramDS hG s δ) (2 * β) i j
    (p := 2) ENNReal.ofNat_ne_top).const_mul φ⁻¹).sub (memLp_const ((1 : Matrix (Fin d) (Fin d) ℝ) i j))
  simpa [gramT, Pi.sub_def] using h

/-- `R^E - 1` is centred, for `φ = (1/d) E tr exp(2βΔS)`. -/
theorem integral_gramCompIncr_sub_one (hd : 2 ≤ d) (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ)
    (s δ : ℝ≥0) (i j : Fin d) :
    ∫ ω, (gramCompIncr hG β (gramPhi β P (gramDS G 0 δ)) s δ ω - 1) i j ∂P = 0 := by
  rw [(identDistrib_entry hd hG β _ s δ i j).integral_eq, ← gramPhi_gramDS hG β s δ]
  have h1 := congrFun (congrFun (matrixIntegral_gramT hd hG β s δ) i) j
  simp only [matrixIntegral, of_apply] at h1
  have hi : Integrable (fun ω => gramT β (gramPhi β P (gramDS G s δ)) (gramDS G s δ ω) i j) P := by
    simpa [gramT] using (integrable_exp_gramDS hG β s δ i j).const_mul (gramPhi β P (gramDS G s δ))⁻¹
  simp only [Matrix.sub_apply]
  rw [integral_sub hi (integrable_const _), h1]
  simp

end MatrixChaos
