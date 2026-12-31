module

public import MatrixChaos.Lengths.GramSde.Law.Chain
public import MatrixChaos.Lengths.GramSde.Chain.Step
import MatrixChaos.Brownian.Det.Basic
import MatrixChaos.Frozen.exists_isContinuousVersion_leftBrownian
import MatrixChaos.Frozen.leftBrownian_spec

/-! # The grid Gram chain of the left Brownian motion stays in a box with high probability

`sections/06-pf-brownian.tex:47`. For a continuous version `Y` of `𝐇`
(`exists_isContinuousVersion_leftBrownian`), `Q_u = e^{-cβ²u} Y_uᵗ Y_u` is a continuous path in `Sym₊₊` for
almost every `ω`, because `det Y_u ≠ 0` for all `u` simultaneously
(`Brownian.ae_forall_det_of_continuousVersion`). Hence the events `{Q_u ∈ gramBox n, u ≤ t}` increase to a set
of full measure as `n → ∞`, and, since `P_{kδ} = Q_{kδ}` a.s., the grid chain `P_{kδ}`, `k ≤ t/δ`, leaves
`gramBox n` with probability at most `ε`, for all `δ` at once (`gramChain_tail`). This is the `P`-side tail of
the comparison with the chain `Q`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped NNReal MatrixOrder ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*}

theorem gramBox_mono {n n' : ℝ} (hn : 0 < n) (h : n ≤ n') : gramBox (d := d) n ⊆ gramBox n' := by
  refine fun A hA => ⟨le_trans ?_ hA.1, hA.2.trans h⟩
  rw [Matrix.le_iff, ← sub_smul]
  exact Matrix.PosSemidef.one.smul (sub_nonneg.2 (inv_anti₀ hn h))

/-- The complement of the joint box event is contained in the union of the one-chain complements. -/
theorem compl_gramChainEvent_subset (n : ℝ) (X Y : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    (gramChainEvent n X Y k)ᶜ ⊆ (gramChainEvent n X X k)ᶜ ∪ (gramChainEvent n Y Y k)ᶜ := by
  intro ω hω
  by_contra h
  simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at h
  exact hω fun j hj => ⟨(h.1 j hj).1, (h.2 j hj).1⟩

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- **Tail of the `P`-side grid chain.**  For every `ε > 0` there is `n₀` such that for all
`n ≥ n₀` and all grid mesh `δ > 0`, the chain `P_{kδ}`, `k ≤ t/δ`, leaves `gramBox n` with
probability at most `ε`. -/
theorem gramChain_tail (hd : 2 ≤ d) (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (t : ℝ≥0) {ε : ℝ≥0∞}
    (hε : 0 < ε) : ∃ n₀ : ℝ, 0 < n₀ ∧ ∀ n ≥ n₀, ∀ δ : ℝ≥0, 0 < δ →
      P (gramChainEvent n (fun (j : ℕ) => gramP hG β (j * δ)) (fun (j : ℕ) => gramP hG β (j * δ))
        ⌊t / δ⌋₊)ᶜ ≤ ε := by
  obtain ⟨Y, hY⟩ := exists_isContinuousVersion_leftBrownian hG β
  obtain ⟨hYm, hYc, hYae⟩ := hY
  let Q : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ := fun u ω =>
    Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * u)) • ((Y u ω)ᵀ * Y u ω)
  have hQm : ∀ u, Measurable (Q u) := fun u => (measurable_smul_transpose_mul _).comp (hYm u)
  have hQc : ∀ ω, Continuous fun u => Q u ω := fun ω => by
    refine Continuous.smul (Real.continuous_exp.comp ((continuous_const.mul NNReal.continuous_coe).neg)) ?_
    exact (hYc ω).matrix_transpose.matrix_mul (hYc ω)
  have hdet := Brownian.ae_forall_det_of_continuousVersion ⟨hYm, hYc, hYae⟩
    (f := fun u : ℝ≥0 => Real.exp (-(d * β ^ 2 * tensorH σS2 σΩ2 * u) / 2))
    (Real.continuous_exp.comp (((continuous_const.mul NNReal.continuous_coe).neg).div_const _))
    (fun u => Brownian.ae_det_dyadicLimit hd hG β u (leftBrownian_spec hG β u).1)
  have hpos : ∀ᵐ ω ∂P, ∀ u, (Q u ω).PosDef := by
    filter_upwards [hdet] with ω hω u
    have hinj : Function.Injective (Y u ω).mulVec := by
      rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hω u]; exact Real.exp_ne_zero _
    have := (Matrix.PosDef.conjTranspose_mul_self _ hinj).smul (Real.exp_pos (-(tensorC σS2 σΩ2 * β ^ 2 * u)))
    simpa [conjTranspose_eq_transpose_of_trivial] using this
  -- the continuous-time events
  let B : ℕ → Set Ω := fun m => gramEvent ((m : ℝ) + 1) Q Q t
  have hBm : ∀ m, MeasurableSet (B m) := fun m =>
    measurableSet_gramEvent (𝓕 := Filtration.const ℝ≥0 mΩ le_rfl) hQm hQm hQc hQc _ t
  have hBmono : Monotone B := fun m m' h ω hω u hu =>
    ⟨gramBox_mono (by positivity) (by simpa using h) (hω u hu).1,
      gramBox_mono (by positivity) (by simpa using h) (hω u hu).2⟩
  have hcov : ∀ᵐ ω ∂P, ω ∈ ⋃ m, B m := by
    filter_upwards [hpos] with ω hω
    obtain ⟨m, hm⟩ := exists_mem_gramEvent (Ω := Unit) (R := fun u _ => Q u ω)
      (R' := fun u _ => Q u ω) (fun _ => hQc ω) (fun _ => hQc ω) (fun u _ => hω u)
      (fun u _ => hω u) t ()
    exact Set.mem_iUnion.2 ⟨m, hm⟩
  have hlim : Tendsto (P ∘ fun m => (B m)ᶜ) atTop (nhds 0) := by
    have := tendsto_measure_iInter_atTop (μ := P) (s := fun m => (B m)ᶜ)
      (fun m => (hBm m).compl.nullMeasurableSet) (fun m m' h => Set.compl_subset_compl.2 (hBmono h))
      ⟨0, measure_ne_top _ _⟩
    rwa [← Set.compl_iUnion, measure_eq_zero_iff_ae_notMem.2 (by
        filter_upwards [hcov] with ω h
        exact not_not.2 h)] at this
  obtain ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  refine ⟨(m : ℝ) + 1, by positivity, fun n hn δ hδ => le_trans (measure_mono_ae ?_) hm.le⟩
  have hgrid : ∀ᵐ ω ∂P, ∀ j : ℕ, gramP hG β (j * δ) ω = Q (j * δ) ω := by
    refine ae_all_iff.2 fun j => ?_
    filter_upwards [hYae (j * δ)] with ω hω
    simp only [gramP, Q, hω]
  filter_upwards [hgrid] with ω hω hω'
  by_contra hB
  rw [Set.notMem_compl_iff] at hB
  refine hω' fun j hj => ?_
  have hju : (j : ℝ≥0) * δ ≤ t := by
    rw [← le_div_iff₀ hδ]; exact (Nat.le_floor_iff zero_le).1 hj
  have hmn : ((m : ℝ) + 1) ≤ n := hn
  show gramP hG β (j * δ) ω ∈ gramBox n ∧ gramP hG β (j * δ) ω ∈ gramBox n
  rw [hω j]
  exact ⟨gramBox_mono (by positivity) hmn (hB _ hju).1, gramBox_mono (by positivity) hmn (hB _ hju).2⟩

end MatrixChaos
