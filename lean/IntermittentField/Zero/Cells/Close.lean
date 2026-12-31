module

public import IntermittentField.Zero.Comparison.Defs
public import IntermittentField.Zero.Transfer.Poly
public import IntermittentField.Zero.Transfer.Limits
public import IntermittentField.Zero.Transfer.CondL2
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Transfer of the clauses of the cell theorems to the inviscid limit (09:4–6)

Pointwise, the distance between the viscous cell tuple `(𝔹_Q^{(m,ν)}, 𝕐_Q^{(m,ν)})_Q` and the
inviscid one `(𝔹_Q^{(m,0)}, |Q|⁻¹ 𝓜(Q))_Q` is at most `δ(ν)` (`zcells_norm_le_delta`).
If `‖δ(ν_N)‖_{L^q} → 0` for every `q`, the tuples are `L^q`-close (`zcells_tendsto_lintegral`)
and `zcells_clauses` carries the three limit clauses of the statements (bounded continuous test
functions, continuous functions of polynomial growth, conditional `L²`) from one tuple to the other.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

variable {d : ℕ}

/-- A pair of matrices has norm at most the sum of the operator norms. -/
theorem zcells_norm_pair_le [NeZero d] (A B : Mat d) :
    ‖(A, B)‖ ≤ matrixOperatorNorm A + matrixOperatorNorm B := by
  have hA := matrixOperatorNorm_nonneg A
  have hB := matrixOperatorNorm_nonneg B
  rw [Prod.norm_def]
  refine max_le ((Matrix.norm_le_iff (by positivity)).2 fun i j ↦ ?_)
    ((Matrix.norm_le_iff (by positivity)).2 fun i j ↦ ?_)
  · rw [Real.norm_eq_abs]; linarith [abs_entry_le_matrixOperatorNorm A i j]
  · rw [Real.norm_eq_abs]; linarith [abs_entry_le_matrixOperatorNorm B i j]

/-- **Pointwise closeness** (09:4): for cells `Q_i = cube (latticePt (n i) (y i)) (n i)` of the
finite set `C`, the viscous tuple is within `δ(ν)` of the inviscid one. -/
theorem zcells_norm_le_delta [NeZero d] {ι : Type*} [Fintype ι] (M : ABKModel d) (m : ℤ)
    (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)) (C : Finset (ℤ × (Fin d → ℤ)))
    (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (n : ι → ℤ) (y : ι → Fin d → ℤ)
    (hC : ∀ i, (n i, y i) ∈ C) :
    ‖(fun i ↦ (cubeMatrix ν.2 m 0 (cube (latticePt (n i) (y i)) (n i)) ω,
        energyTensor { M with nu := ν.1, nu_pos := ν.2 } m (cube (latticePt (n i) (y i)) (n i)) ω)) -
      fun i ↦ (inviscidCellMatrix m (latticePt (n i) (y i)) (n i) ω,
        (volume (cube (latticePt (n i) (y i)) (n i))).toReal⁻¹ •
          μ ω (cube (latticePt (n i) (y i)) (n i)))‖ ≤ zcomp_delta M m μ C ν ω := by
  refine (pi_norm_le_iff_of_nonneg (zcomp_delta_nonneg M m μ C ν ω)).2 fun i ↦ ?_
  exact (zcells_norm_pair_le (cubeMatrix ν.2 m 0 (cube (latticePt (n i) (y i)) (n i)) ω -
    inviscidCellMatrix m (latticePt (n i) (y i)) (n i)  ω) _).trans
    (zcomp_err_le_delta M m μ C (hC i) ν ω)

/-- A pointwise bound by a function of the second variable bounds the `L^q` distance by the
`L^q` norm of that function. -/
theorem zcells_lintegral_le {E A B : Type*} [NormedAddCommGroup E] [MeasurableSpace A]
    [MeasurableSpace B] (ν : Measure A) (P : Measure B) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure P] (Z Z₀ : A × B → E) (δ : B → ℝ) (hδm : AEMeasurable δ P)
    (hδ : ∀ᵐ p ∂ν.prod P, ‖Z p - Z₀ p‖ ≤ δ p.2) {q : ℝ} (hq : 0 < q) :
    ∫⁻ p, ‖Z p - Z₀ p‖ₑ ^ q ∂ν.prod P ≤ eLpNorm δ (ENNReal.ofReal q) P ^ q := by
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top
    hδm.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le, ← lintegral_rpow_enorm_eq_rpow_eLpNorm' hq]
  calc ∫⁻ p, ‖Z p - Z₀ p‖ₑ ^ q ∂ν.prod P ≤ ∫⁻ p, ‖δ p.2‖ₑ ^ q ∂ν.prod P := by
        refine lintegral_mono_ae (hδ.mono fun p hp ↦ ENNReal.rpow_le_rpow ?_ hq.le)
        rw [← ofReal_norm]
        exact (ENNReal.ofReal_le_ofReal hp).trans (Real.ofReal_le_enorm _)
    _ = _ := by
        have hm : AEMeasurable (fun p : A × B ↦ ‖δ p.2‖ₑ ^ q) (ν.prod P) :=
          (hδm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).enorm.pow_const q
        rw [lintegral_prod _ hm]
        simp only [lintegral_const, measure_univ, mul_one]

/-- **`L^q`-closeness of the tuples** (09:4–6): if `‖δ_N‖_{L^q} ≤ 1/N` for `N ≥ q`, the viscous and
inviscid tuples are `L^q`-close. -/
theorem zcells_tendsto_lintegral {E : Type*} [NormedAddCommGroup E] {A B : ℕ → Type*}
    [∀ N, MeasurableSpace (A N)] [∀ N, MeasurableSpace (B N)] (ν : ∀ N, Measure (A N))
    (P : ∀ N, Measure (B N)) [∀ N, IsProbabilityMeasure (ν N)] [∀ N, IsProbabilityMeasure (P N)]
    (Z Z₀ : ∀ N, A N × B N → E) (δ : ∀ N, B N → ℝ)
    (hδm : ∀ᶠ N in atTop, AEMeasurable (δ N) (P N))
    (hδ : ∀ᶠ N in atTop, ∀ᵐ p ∂(ν N).prod (P N), ‖Z N p - Z₀ N p‖ ≤ δ N p.2)
    (hnorm : ∀ q : ℝ, 1 ≤ q → ∀ᶠ N : ℕ in atTop,
      eLpNorm (δ N) (ENNReal.ofReal q) (P N) ≤ ENNReal.ofReal (1 / N)) {q : ℝ} (hq : 1 ≤ q) :
    Tendsto (fun N ↦ ∫⁻ p, ‖Z N p - Z₀ N p‖ₑ ^ q ∂(ν N).prod (P N)) atTop (𝓝 0) := by
  have hq0 : 0 < q := by linarith
  have h1 : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (1 / (N : ℝ)) ^ q) atTop (𝓝 0) := by
    have := (ENNReal.continuous_rpow_const (y := q)).tendsto 0
    rw [ENNReal.zero_rpow_of_pos hq0] at this
    exact this.comp (by simpa using ENNReal.tendsto_ofReal tendsto_one_div_atTop_nhds_zero_nat)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hδm, hδ, hnorm q hq] with N h1 h2 h3
  exact (zcells_lintegral_le (ν N) (P N) (Z N) (Z₀ N) (δ N) h1 h2 hq0).trans
    (ENNReal.rpow_le_rpow h3 hq0.le)

/-- **The three limit clauses transfer** (09:6): if the tuples `Z N` (viscous) satisfy the limit
clauses of the statements for bounded continuous `g`, for continuous `g` of polynomial growth and
conditionally on the first variable, and `Z₀ N` is `L^q`-close to `Z N` for every `q ≥ 1`, then
`Z₀ N` satisfies them with the same limits. -/
theorem zcells_clauses {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {A B : ℕ → Type*} [∀ N, MeasurableSpace (A N)]
    [∀ N, MeasurableSpace (B N)] (ν : ∀ N, Measure (A N)) (P : ∀ N, Measure (B N))
    [∀ N, IsProbabilityMeasure (ν N)] [∀ N, IsProbabilityMeasure (P N)]
    (Z Z₀ : ∀ N, A N × B N → E) (hZ : ∀ᶠ N in atTop, AEMeasurable (Z N) ((ν N).prod (P N)))
    (hZ₀ : ∀ᶠ N in atTop, AEMeasurable (Z₀ N) ((ν N).prod (P N)))
    (hclose : ∀ q : ℝ, 1 ≤ q →
      Tendsto (fun N ↦ ∫⁻ p, ‖Z N p - Z₀ N p‖ₑ ^ q ∂(ν N).prod (P N)) atTop (𝓝 0))
    {Ω₁ : Type*} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) (Y : Ω₁ → E)
    (h2 : ∀ g : E →ᵇ ℝ, Tendsto (fun N ↦ ∫ p, g (Z N p) ∂(ν N).prod (P N)) atTop
      (𝓝 (∫ ω, g (Y ω) ∂P₁)))
    (h3 : ∀ g : E → ℝ, Continuous g → (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
      (∀ᶠ N in atTop, Integrable (fun p ↦ g (Z N p)) ((ν N).prod (P N))) ∧
        Integrable (fun ω ↦ g (Y ω)) P₁ ∧
        Tendsto (fun N ↦ ∫ p, g (Z N p) ∂(ν N).prod (P N)) atTop (𝓝 (∫ ω, g (Y ω) ∂P₁)))
    (h4 : ∀ g : E →ᵇ ℝ, Tendsto (fun N ↦ ∫ u, (∫ ω, g (Z N (u, ω)) ∂P N -
      ∫ ω, g (Y ω) ∂P₁) ^ 2 ∂ν N) atTop (𝓝 0)) :
    (∀ g : E →ᵇ ℝ, Tendsto (fun N ↦ ∫ p, g (Z₀ N p) ∂(ν N).prod (P N)) atTop
      (𝓝 (∫ ω, g (Y ω) ∂P₁))) ∧
    (∀ g : E → ℝ, Continuous g → (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
      (∀ᶠ N in atTop, Integrable (fun p ↦ g (Z₀ N p)) ((ν N).prod (P N))) ∧
        Integrable (fun ω ↦ g (Y ω)) P₁ ∧
        Tendsto (fun N ↦ ∫ p, g (Z₀ N p) ∂(ν N).prod (P N)) atTop (𝓝 (∫ ω, g (Y ω) ∂P₁))) ∧
    (∀ g : E →ᵇ ℝ, Tendsto (fun N ↦ ∫ u, (∫ ω, g (Z₀ N (u, ω)) ∂P N -
      ∫ ω, g (Y ω) ∂P₁) ^ 2 ∂ν N) atTop (𝓝 0)) := by
  have hμ : ∀ N, IsProbabilityMeasure ((ν N).prod (P N)) := fun N ↦ inferInstance
  let L : (E → ℝ) → ℝ := fun g ↦ ∫ ω, g (Y ω) ∂P₁
  have hlim : ∀ g : E → ℝ, Continuous g → (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
      (∀ᶠ N in atTop, Integrable (fun ω ↦ g (Z N ω)) ((ν N).prod (P N))) ∧
        Tendsto (fun N ↦ ∫ ω, g (Z N ω) ∂(ν N).prod (P N)) atTop (𝓝 (L g)) :=
    fun g hg hgr ↦ ⟨(h3 g hg hgr).1, (h3 g hg hgr).2.2⟩
  have hprob := zlim_prob_of_hclose (fun N ↦ (ν N).prod (P N)) Z Z₀ hZ hZ₀ hclose
  have htight := zlim_tight_of_hlim (fun N ↦ (ν N).prod (P N)) Z hZ L hlim
  refine ⟨zlim_tendsto_bcf_of_moment_close (fun N ↦ (ν N).prod (P N)) Z Z₀ hZ hZ₀ hprob htight L h2,
    fun g hg hgr ↦ ?_, fun g ↦
    zlim_condL2_of_moment_close ν P Z Z₀ hZ hZ₀ hprob htight g (∫ ω, g (Y ω) ∂P₁) (h4 g)⟩
  have := zlim_tendsto_of_moment_close (fun N ↦ (ν N).prod (P N)) Z Z₀ hZ hZ₀ hclose L hlim g hg hgr
  exact ⟨this.1, (h3 g hg hgr).2.1, this.2⟩

end IntermittentField
