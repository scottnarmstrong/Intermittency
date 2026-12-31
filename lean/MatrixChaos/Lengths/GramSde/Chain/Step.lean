module

public import MatrixChaos.Brownian.Api.Basic
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Frozen.Defs.tensorC
public import MatrixChaos.Lengths.GramSde.Chain.Ratio
import MatrixChaos.Brownian.Det.Basic
import MatrixChaos.Brownian.Indep.Restart
import MatrixChaos.Brownian.Law.Drivers
import MatrixChaos.Frozen.leftBrownian_spec
import MatrixChaos.Lengths.Law.LeftSymmetry

/-! # The Gram process of the left Brownian motion is a Markov chain on the grid

`sections/06-pf-brownian.tex:47`. For `P_t = e^{-cβ²t} 𝐇_tᵗ 𝐇_t` and `s ≤ t = s + δ`:
`P_t = P_s^{1/2} R P_s^{1/2}` almost surely, with `R = b Yᵗ Y`, `Y = Oᵗ 𝐇^{(s)}_δ O`, `O` the frame of `𝐇_s`;
`R` is independent of the augmented past of the driver at `s`, and `R ≐ P_δ`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal MatrixOrder

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- The Gram process `P_t = e^{-c β² t} 𝐇_tᵗ 𝐇_t` of the left Brownian motion. -/
@[expose] noncomputable def gramP (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (t : ℝ≥0) (ω : Ω) :
    Matrix (Fin d) (Fin d) ℝ :=
  Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * t)) • ((leftBrownian hG β t ω)ᵀ * leftBrownian hG β t ω)

/-- The increment `R_{s,s+δ}` of the Gram process: `P_{s+δ} = P_s^{1/2} R P_s^{1/2}`. -/
@[expose] noncomputable def gramIncr (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (s δ : ℝ≥0)
    (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  gramRatio (Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * s)))
    (Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * δ))) (leftBrownian hG β s ω)
    (leftBrownian (hG.shift s) β δ ω)

/-- `P_{s+δ} = P_s^{1/2} R_{s,s+δ} P_s^{1/2}` almost surely. -/
theorem gramP_add_ae (hd : 2 ≤ d) (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (s δ : ℝ≥0) :
    ∀ᵐ ω ∂P, gramP hG β (s + δ) ω =
      CFC.sqrt (gramP hG β s ω) * gramIncr hG β s δ ω * CFC.sqrt (gramP hG β s ω) := by
  filter_upwards [(leftBrownian_restart hG β δ s).1,
    Brownian.ae_det_dyadicLimit hd hG β s (leftBrownian_spec hG β s).1] with ω hω hdet
  have hne : (leftBrownian hG β s ω).det ≠ 0 := by rw [hdet]; exact Real.exp_ne_zero _
  rw [gramIncr, gramP, gramP, hω, ← gramRatio_factor _ (Real.exp_pos _) hne, ← Real.exp_add]
  push_cast
  ring_nf

/-- `R_{s,s+δ}` is independent of the augmented past of the driver at `s` and has the law of `P_δ`. -/
theorem gramIncr_indep_identDistrib (hd : 2 ≤ d) (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ)
    (s δ : ℝ≥0) :
    Indep (MeasurableSpace.comap (gramIncr hG β s δ) inferInstance)
      (augmentedFiltration P G hG.measurable s) P ∧
      IdentDistrib (gramIncr hG β s δ) (gramP hG β δ) P P := by
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hΞ : Measurable (leftBrownian (hG.shift s) β δ) :=
    (leftBrownian (hG.shift s) β δ).stronglyMeasurable.measurable
  have hind := indep_of_indep_of_le_left (leftBrownian_restart hG β δ s).2
    (le_iSup (fun u => MeasurableSpace.comap (leftBrownian (hG.shift s) β u) inferInstance) δ)
  obtain ⟨h1, h2⟩ := indep_identDistrib_gramRatio ((augmentedFiltration P G hG.measurable).le s) hΞ
    (measurable_leftBrownian_augmentedFiltration hG β s) (Real.exp_pos (-(tensorC σS2 σΩ2 * β ^ 2 * s)))
    (Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * δ))) hind
    (fun _ hR => Lengths.identDistrib_conj_leftBrownian hd (hG.shift s) β δ hR)
  have hlaw : IdentDistrib (leftBrownian (hG.shift s) β δ) (leftBrownian hG β δ) P P :=
    ((hG.shift s).identDistrib_leftBrownian_fdd hG β (fun _ : Fin 1 => δ)).comp
      (measurable_pi_apply 0)
  exact ⟨h1, h2.trans (hlaw.comp (measurable_smul_transpose_mul _))⟩

/-- `P_r` is measurable for the augmented past of the driver at `s`, `r ≤ s`. -/
theorem measurable_gramP_augmentedFiltration (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) {r s : ℝ≥0}
    (hrs : r ≤ s) : Measurable[augmentedFiltration P G hG.measurable s] (gramP hG β r) := by
  exact (measurable_smul_transpose_mul _).comp ((measurable_leftBrownian_augmentedFiltration hG β r).mono
    ((augmentedFiltration P G hG.measurable).mono hrs) le_rfl)

end MatrixChaos
