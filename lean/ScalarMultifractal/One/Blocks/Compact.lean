module

public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Integral
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import IntermittentField.Inviscid.MeasureExists.Static
import IntermittentField.Inviscid.Uniqueness.Approximation
import IntermittentField.Inviscid.Uniqueness.IntegralMeasurable
import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_traceMeasure
import ScalarMultifractal.Frozen.Defs.traceMeasure
import ScalarMultifractal.Frozen.traceMeasure_apply

/-! # A weakly compact set carrying a random matrix measure (Section 14.1, Step 2a)

Source: `sections/14b-one.tex:51-52`. The paper finds the compact set `𝒵_S` of matrix measures by the
inner regularity of the law of `M^S` on the Polish space of matrix measures. Here the probability space
is standard Borel, and `𝒵_S` is the image of a compact subset on which the integrals of a countable
dense family of functions are continuous; so every member of `𝒵_S` is a realization of `M^S`. The
compactness is stated for sequences, tested on the continuous functions. -/

public section

open MeasureTheory Homogenization Filter Topology IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise

namespace ScalarMultifractal.One.Blocks

variable {d : ℕ}

/-- Sequential weak compactness of a set of matrix measures: every sequence in `Z` has a subsequence
whose integrals of the continuous functions converge to those of a member of `Z`. -/
@[expose] def IsWeakSeqCompact (Z : Set (VectorMeasure (Vec d) (Mat d))) : Prop :=
  ∀ u : ℕ → VectorMeasure (Vec d) (Mat d), (∀ n, u n ∈ Z) → ∃ B ∈ Z, ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∀ f : Vec d → ℝ, Continuous f →
      Tendsto (fun n ↦ ∫ᵛ x, f x ∂•u (φ n)) atTop (𝓝 (∫ᵛ x, f x ∂•B))

/-- The bound of `ivuniq_norm_integral_sub_le` with a measure dominating the vector measure. -/
private theorem norm_integral_sub_le {X F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {K : Set X} (hK : IsCompact K)
    {ν : VectorMeasure X F} (hν : ∀ E, MeasurableSet E → ν E = ν (E ∩ K)) {m : Measure X}
    [IsFiniteMeasure m] (hm : ∀ E, MeasurableSet E → ‖ν E‖ₑ ≤ m E) {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ x ∈ K, |f x - g x| ≤ δ) :
    ‖∫ᵛ x, f x ∂•ν - ∫ᵛ x, g x ∂•ν‖ ≤ δ * m.real Set.univ :=
  (ivuniq_norm_integral_sub_le hK hν hf hg hδ0 hδ).trans (mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono (measure_ne_top _ _)
      (VectorMeasure.variation_le_of_forall_enorm_le hm Set.univ)) hδ0)

/-- Convergence of the integrals of a dense family and of the constant `1` gives weak convergence. -/
private theorem tendsto_integral_of_dense {K : Set (Vec d)} (hK : IsCompact K)
    {u : ℕ → VectorMeasure (Vec d) (Mat d)} {B : VectorMeasure (Vec d) (Mat d)}
    (hu : ∀ n E, MeasurableSet E → (u n E).PosSemidef) (hB : ∀ E, MeasurableSet E → (B E).PosSemidef)
    (hsu : ∀ n E, MeasurableSet E → u n E = u n (E ∩ K))
    (hsB : ∀ E, MeasurableSet E → B E = B (E ∩ K)) {f : ℕ → Vec d → ℝ} (hf : ∀ n, Continuous (f n))
    (hd : ∀ g : Vec d → ℝ, Continuous g → ∀ δ > 0, ∃ n, ∀ x ∈ K, |g x - f n x| ≤ δ)
    (h₁ : Tendsto (fun n ↦ u n Set.univ) atTop (𝓝 (B Set.univ)))
    (h : ∀ k, Tendsto (fun n ↦ ∫ᵛ x, f k x ∂•u n) atTop (𝓝 (∫ᵛ x, f k x ∂•B)))
    {g : Vec d → ℝ} (hg : Continuous g) :
    Tendsto (fun n ↦ ∫ᵛ x, g x ∂•u n) atTop (𝓝 (∫ᵛ x, g x ∂•B)) := by
  have htr : Tendsto (fun n ↦ Matrix.trace (u n Set.univ)) atTop (𝓝 (Matrix.trace (B Set.univ))) :=
    ((continuous_id.matrix_trace).tendsto _).comp h₁
  set T := Matrix.trace (B Set.univ)
  have hT : 0 ≤ T := (hB _ .univ).trace_nonneg
  refine Metric.tendsto_atTop'.2 fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := hd g hg (ε / (4 * (T + 1))) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((htr.eventually (gt_mem_nhds (lt_add_one T))).and
    (Metric.tendsto_nhds.1 (h k) (ε / 2) (by positivity)))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn₁, hn₂⟩ := hN n hn.le
  have key {A : VectorMeasure (Vec d) (Mat d)} (hA : ∀ E, MeasurableSet E → (A E).PosSemidef)
      (hs : ∀ E, MeasurableSet E → A E = A (E ∩ K)) (ht : Matrix.trace (A Set.univ) < T + 1) :
      dist (∫ᵛ x, g x ∂•A) (∫ᵛ x, f k x ∂•A) < ε / 4 := by
    rw [dist_eq_norm]
    refine (norm_integral_sub_le hK hs (m := traceMeasure A hA) (fun E hE ↦ ?_) hg (hf k)
      (by positivity) hk).trans_lt ?_
    · rw [traceMeasure_apply hA hE, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((Matrix.norm_le_iff (hA E hE).trace_nonneg).2
        fun i j ↦ ivmex_abs_le_trace (hA E hE) i j)
    rw [measureReal_def, traceMeasure_apply hA .univ, ENNReal.toReal_ofReal (hA _ .univ).trace_nonneg]
    calc _ < ε / (4 * (T + 1)) * (T + 1) := by gcongr
      _ = ε / 4 := by field_simp
  calc dist (∫ᵛ x, g x ∂•u n) (∫ᵛ x, g x ∂•B) ≤ _ := dist_triangle4 _ _ _ _
    _ < ε / 4 + ε / 2 + ε / 4 := add_lt_add (add_lt_add (key (hu n) (hsu n) hn₁) hn₂)
        ((dist_comm _ _).trans_lt (key hB hsB (lt_add_one T)))
    _ = ε := by ring

/-- **The compact set of Step 2a.** Let `A` be a random nonnegative matrix measure on a standard Borel
probability space, supported in a compact set `K`, with measurable values. For `δ > 0` there is a
sequentially weakly compact set `Z` of realizations of `A` with `P[A ∉ Z] < δ`. For a random
measure `A'` supported in `K` the event `A' ∈ Z` is measurable for every `σ`-algebra for which the values of `A'` are. -/
theorem exists_isWeakSeqCompact {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {K : Set (Vec d)} (hK : IsCompact K) {A : Ω → VectorMeasure (Vec d) (Mat d)}
    (hA : ∀ ω E, MeasurableSet E → (A ω E).PosSemidef)
    (hs : ∀ ω E, MeasurableSet E → A ω E = A ω (E ∩ K))
    (hm : ∀ E, MeasurableSet E → Measurable fun ω ↦ A ω E) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ Z : Set (VectorMeasure (Vec d) (Mat d)), Z ⊆ Set.range A ∧ IsWeakSeqCompact Z ∧
      P {ω | A ω ∉ Z} < δ ∧
      ∀ (m : MeasurableSpace Ω) (A' : Ω → VectorMeasure (Vec d) (Mat d)),
        (∀ ω E, MeasurableSet E → A' ω E = A' ω (E ∩ K)) →
        (∀ E, MeasurableSet E → Measurable[m] fun ω ↦ A' ω E) →
        MeasurableSet[m] {ω | A' ω ∈ Z} := by
  obtain ⟨f, hf, hd⟩ := ivuniq_exists_dense hK
  let F (B : VectorMeasure (Vec d) (Mat d)) : (Fin d → Fin d → ℝ) × (ℕ → Fin d → Fin d → ℝ) :=
    (B Set.univ, fun k ↦ ∫ᵛ x, f k x ∂•B)
  have hF (m : MeasurableSpace Ω) (A' : Ω → VectorMeasure (Vec d) (Mat d))
      (hs' : ∀ ω E, MeasurableSet E → A' ω E = A' ω (E ∩ K))
      (hm' : ∀ E, MeasurableSet E → Measurable[m] fun ω ↦ A' ω E) :
      Measurable[m] fun ω ↦ F (A' ω) :=
    (hm' _ .univ).prodMk (measurable_pi_iff.2 fun k ↦ 
      @ivuniq_measurable_integral (Vec d) _ _ _ (Mat d) _ _ _ _
        (inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ)))
        (inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))) _ _ _ hK _ hm' hs' _ (hf k))
  obtain ⟨τ, hτ, hτ'⟩ := StandardBorelSpace.polish (α := Ω)
  obtain ⟨t', ht', hc, hp⟩ := (hF _ A hs hm).exists_continuous
  have hb : @BorelSpace Ω t' _ :=
    @BorelSpace.mk Ω t' _ (hτ.measurable_eq.trans
      (borel_eq_borel_of_le hp hτ' ht').symm)
  obtain ⟨C, hC, -, hCδ⟩ : ∃ C : Set Ω, @IsCompact Ω t' C ∧ @IsClosed Ω t' C ∧ P Cᶜ < δ := by
    obtain ⟨C, hC, hCδ⟩ := @exists_isCompact_closure_measure_compl_lt Ω _ t' _ _ _ P _ δ hδ
    exact ⟨@closure Ω t' C, hC, @isClosed_closure Ω t' C, (measure_mono
      (Set.compl_subset_compl.2 (@subset_closure Ω t' C))).trans_lt hCδ⟩
  have hdet {B B' : VectorMeasure (Vec d) (Mat d)} (hB : ∀ E, MeasurableSet E → B E = B (E ∩ K))
      (hB' : ∀ E, MeasurableSet E → B' E = B' (E ∩ K)) (h : F B = F B') : B = B' :=
    ivuniq_eq_of_dense hK hB hB' hf hd fun n ↦ congrFun (congrArg Prod.snd h) n
  refine ⟨A '' C, Set.image_subset_range _ _, fun u hu ↦ ?_, ?_, fun m A' hs' hm' ↦ ?_⟩
  · choose ω hω hωu using hu
    obtain ⟨a, ha, φ, hφ, hlim⟩ := (@IsCompact.isSeqCompact Ω t' _ C hC) hω
    have h := (@Continuous.tendsto Ω _ t' _ _ hc a).comp hlim
    refine ⟨A a, ⟨a, ha, rfl⟩, φ, hφ, fun g hg ↦ ?_⟩
    simp only [← hωu]
    exact tendsto_integral_of_dense hK (fun n ↦ hA _) (hA a) (fun n ↦ hs _) (hs a) hf hd
      ((continuous_fst.tendsto _).comp h)
      (fun k ↦ (((continuous_apply k).comp continuous_snd).tendsto _).comp h) hg
  · refine (measure_mono (t := Cᶜ) fun ω hω ↦ ?_).trans_lt hCδ
    rw [Set.mem_ofPred_eq] at hω
    exact fun hC ↦ hω ⟨ω, hC, rfl⟩
  · have hcl : IsClosed ((fun ω ↦ F (A ω)) '' C) :=
      (@IsCompact.image Ω _ t' _ C _ hC hc).isClosed
    have he : {ω | A' ω ∈ A '' C} = (fun ω ↦ F (A' ω)) ⁻¹' ((fun ω ↦ F (A ω)) '' C) := by
      ext ω
      exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, congrArg F h⟩,
        fun ⟨a, ha, h⟩ ↦ ⟨a, ha, hdet (hs a) (hs' ω) h⟩⟩
    rw [he]
    exact hF m A' hs' hm' hcl.measurableSet

end ScalarMultifractal.One.Blocks
