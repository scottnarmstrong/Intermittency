module

public import MatrixChaos.Frozen.Defs.IsSepNoise
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Brownian.Api.Separable
import MatrixChaos.Common.ContMart.L2.Doob
import MatrixChaos.Separable.Version.PathLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.ConditionalExpectation

/-! # A jointly measurable version of the separable noise

For a continuous kernel `k₀` the noise `X` of Definition 4.2 has a version which is measurable
in `(ω, t, x)`, continuous in `t`, and has, at each `x`, almost surely the paths of `X_·(x)`.
It is built as the version of `E` in `sections/08-pf-separable.tex:12`: Doob's inequality gives
continuity of `x ↦ X_·(x)` in probability, uniformly on bounded time intervals. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology Set TopologicalSpace
open scoped NNReal ENNReal

namespace MatrixChaos.Separable

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

private theorem contVersion_memLp_noise (hX : IsSepNoise P X σS2 σΩ2 k₀) (t : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) : MemLp (fun ω => X t ω x i j) 2 P := by
  have g : IsGaussianProcess (E := Fin d → Fin d → ℝ)
      (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) => fun ω => X p.1 ω p.2) P := hX.gaussian
  exact (((g.hasGaussianLaw_eval (t, x)).eval i).eval j).memLp_two

private theorem contVersion_noise_martingale [IsProbabilityMeasure P]
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    Martingale (fun t ω => X t ω x i j)
      (augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u))) P := by
  let ℱ := augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u))
  have hadp (u : ℝ≥0) : StronglyMeasurable[ℱ u] fun ω => X u ω x i j := by
    have hu : Measurable[ℱ u] (X u) :=
      Measurable.of_comap_le (le_sup_of_le_left (le_iSup₂ (f := fun s (_ : s ≤ u) =>
        MeasurableSpace.comap (X s) inferInstance) u le_rfl))
    let : MeasurableSpace Ω := ℱ u
    exact (((measurable_pi_apply x).comp hu).eval (a := i)).eval.stronglyMeasurable
  refine ⟨hadp, fun s t hst => ?_⟩
  have hi (u : ℝ≥0) : Integrable (fun ω => X u ω x i j) P :=
    (contVersion_memLp_noise hX u x i j).integrable one_le_two
  let Z : Ω → ℝ := fun ω => X t ω x i j - X s ω x i j
  have hZm : Measurable Z :=
    (((hX.measurable t x).eval (a := i)).eval).sub (((hX.measurable s x).eval (a := i)).eval)
  have hind : Indep (MeasurableSpace.comap Z inferInstance) (ℱ s) P := by
    refine indep_of_indep_of_le_left (hX.indep_increments_past s) (le_iSup_of_le (t - s) ?_)
    rw [add_tsub_cancel_of_le hst]
    have hφ : Measurable fun W : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ =>
        W x i j := ((measurable_pi_apply x).eval (a := i)).eval
    exact (MeasurableSpace.comap_comp (g := fun ω z => X t ω z - X s ω z)
      (f := fun W => W x i j)).symm.trans_le (MeasurableSpace.comap_mono hφ.comap_le)
  have h0 : P[Z | ℱ s] =ᵐ[P] 0 := by
    have h := condExp_indep_eq (μ := P) (f := Z) hZm.comap_le (ℱ.le s)
      (comap_measurable Z).stronglyMeasurable hind
    have hm : ∫ ω, Z ω ∂P = 0 := by
      simp only [Z]
      rw [integral_sub (hi t) (hi s), hX.centred, hX.centred, sub_zero]
    exact h.trans (by rw [hm]; rfl)
  have hsplit : (fun ω => X t ω x i j) = (fun ω => X s ω x i j) + Z := by
    funext ω
    simp [Z]
  have h1 := condExp_sub (hi t) (hi s) (ℱ s)
  rw [condExp_of_stronglyMeasurable (ℱ.le s) (hadp s) (hi s)] at h1
  filter_upwards [h1, h0] with ω h1 h2
  exact sub_eq_zero.1 (h1.symm.trans h2)

/-- The `L²` distance of the noise at two points tends to zero with the distance. -/
private theorem contVersion_noise_small [IsProbabilityMeasure P]
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (hk₀ : Continuous k₀) (T : ℝ≥0) (i j : Fin d) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : EuclideanSpace ℝ (Fin d), dist x y < δ →
      ∫ ω, (X T ω x i j - X T ω y i j) ^ 2 ∂P < ε := by
  let K (z : EuclideanSpace ℝ (Fin d)) : ℝ := ∫ s in (0 : ℝ)..T, k₀ (Real.exp s • z)
  have hK : Continuous K :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun z s => k₀ (Real.exp s • z))
      (hk₀.comp ((Real.continuous_exp.comp continuous_snd).smul continuous_fst)) _ _
  let g (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
    isoTensor d σS2 σΩ2 i j i j * (2 * K 0 - K z - K (-z))
  have hg : Continuous g := continuous_const.mul
    ((continuous_const.sub hK).sub (hK.comp continuous_neg))
  have hg0 : g 0 = 0 := by simp only [g, neg_zero]; ring
  have heq (x y : EuclideanSpace ℝ (Fin d)) :
      ∫ ω, (X T ω x i j - X T ω y i j) ^ 2 ∂P = g (x - y) := by
    have hm (z) := contVersion_memLp_noise hX T z i j
    have hmul (a b : EuclideanSpace ℝ (Fin d)) :
        Integrable (fun ω => X T ω a i j * X T ω b i j) P := (hm a).integrable_mul (hm b)
    have hc (a b : EuclideanSpace ℝ (Fin d)) :
        ∫ ω, X T ω a i j * X T ω b i j ∂P = isoTensor d σS2 σΩ2 i j i j * K (a - b) := by
      rw [hX.cov, min_self, kernelK]
    have he : (fun ω => (X T ω x i j - X T ω y i j) ^ 2) = fun ω =>
        (X T ω x i j * X T ω x i j - X T ω x i j * X T ω y i j) -
          (X T ω y i j * X T ω x i j - X T ω y i j * X T ω y i j) := by
      funext ω
      ring
    rw [he, integral_sub, integral_sub (hmul x x) (hmul x y), integral_sub (hmul y x) (hmul y y),
      hc, hc, hc, hc]
    · simp only [g, sub_self, neg_sub]
      ring
    · exact (hmul x x).sub (hmul x y)
    · exact (hmul y x).sub (hmul y y)
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := 0)) ε hε
  refine ⟨δ, hδ, fun x y hxy => ?_⟩
  have hd := h (x := x - y) (by rwa [dist_zero_right, ← dist_eq_norm])
  rw [hg0, Real.dist_0_eq_abs] at hd
  rw [heq]
  exact (le_abs_self _).trans_lt hd

/-- Doob's inequality and Markov's inequality for the crossing of a level by time `T`. -/
private theorem contVersion_crossing [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓕 P) (hc : ∀ ω, Continuous fun t => M t ω)
    (T : ℝ≥0) (hT : MemLp (M T) 2 P) {ε : ℝ} (hε : 0 < ε) :
    P {ω | ∃ t ≤ T, ε < |M t ω|} ≤
      ENNReal.ofReal (4 * (∫ ω, M T ω ^ 2 ∂P) / ε ^ 2) := by
  have : Nonempty (Iic T) := ⟨⟨0, bot_le (a := T)⟩⟩
  let S (ω : Ω) : ℝ≥0∞ := ⨆ n, ‖M (denseSeq (Iic T) n) ω‖ₑ ^ 2
  have hS : Measurable S := Measurable.iSup fun n =>
    (((hM.stronglyMeasurable _).mono (𝓕.le _)).measurable.enorm).pow_const 2
  have hle (ω : Ω) (t : ℝ≥0) (ht : t ≤ T) : ‖M t ω‖ₑ ^ 2 ≤ S ω :=
    (denseRange_denseSeq (Iic T)).induction_on (p := fun s : Iic T => ‖M s ω‖ₑ ^ 2 ≤ S ω)
      ⟨t, ht⟩ (isClosed_le ((ENNReal.continuous_pow 2).comp
        (continuous_enorm.comp ((hc ω).comp continuous_subtype_val))) continuous_const)
      fun n => le_iSup (fun n => ‖M (denseSeq (Iic T) n) ω‖ₑ ^ 2) n
  have hsq (a : ℝ) : ‖a‖ₑ ^ 2 = ENNReal.ofReal (a ^ 2) := by
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hint : ∫⁻ ω, S ω ∂P ≤ ENNReal.ofReal (4 * ∫ ω, M T ω ^ 2 ∂P) := by
    refine (lintegral_mono fun ω => iSup_le fun n =>
      le_iSup₂ (f := fun t (_ : t ≤ T) => ‖M t ω‖ₑ ^ 2) _ (denseSeq (Iic T) n).2).trans <|
      (ContMart.lintegral_iSup_sq_le_of_martingale hM (.of_forall hc) T hT).trans_eq ?_
    simp only [hsq]
    rw [← ofReal_integral_eq_lintegral_ofReal hT.integrable_sq (.of_forall fun _ => sq_nonneg _),
      ENNReal.ofReal_mul zero_le_four, ENNReal.ofReal_ofNat]
  have hsub : {ω | ∃ t ≤ T, ε < |M t ω|} ⊆ {ω | ENNReal.ofReal (ε ^ 2) ≤ S ω} := by
    rintro ω ⟨t, ht, h⟩
    refine le_trans ?_ (hle ω t ht)
    rw [hsq, ← sq_abs (M t ω)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε.le h.le 2)
  have hε2 : 0 < ε ^ 2 := pow_pos hε 2
  rw [ENNReal.ofReal_div_of_pos hε2]
  exact (measure_mono hsub).trans <| (meas_ge_le_lintegral_div hS.aemeasurable
    (ENNReal.ofReal_pos.2 hε2).ne' ENNReal.ofReal_ne_top).trans (ENNReal.div_le_div_right hint _)

/-- For a continuous kernel the separable noise has a version which is measurable in
`(ω, t, x)`, continuous in `t`, traceless, and for each `x` has almost surely the paths of
`X_·(x)`. -/
theorem exists_jointMeasurable_noise_version (hX : IsSepNoise P X σS2 σΩ2 k₀)
    (hk₀ : Continuous k₀) :
    ∃ X' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ,
      Measurable (fun p : Ω × ℝ≥0 × EuclideanSpace ℝ (Fin d) => X' p.2.1 p.1 p.2.2) ∧
      (∀ ω x, Continuous fun t => X' t ω x) ∧ (∀ t ω x, (X' t ω x).trace = 0) ∧
      ∀ x, ∀ᵐ ω ∂P, ∀ t, X' t ω x = X t ω x := by
  have := hX.gaussian.isProbabilityMeasure
  let F (x : EuclideanSpace ℝ (Fin d)) (ω : Ω) : C(ℝ≥0, Fin d → Fin d → ℝ) :=
    ⟨fun t => Matrix.of.symm (X t ω x), hX.continuous ω x⟩
  have hF (x : EuclideanSpace ℝ (Fin d)) : Measurable (F x) :=
    (ContinuousMap.measurable_iff_eval (g := F x)).2 fun t =>
      Measurable.of_eval fun i => Measurable.of_eval fun j =>
        ((hX.measurable t x).eval (a := i)).eval
  have hsmall (T : ℝ≥0) (ε : ℝ) (hε : 0 < ε) (r : ℝ≥0) (hr : 0 < r) :
      ∃ δ > 0, ∀ x y, dist x y < δ →
        P {ω | ∃ t ≤ T, ε < dist (F x ω t) (F y ω t)} ≤ (r : ℝ≥0∞) := by
    let η : ℝ := (r : ℝ) * ε ^ 2 / (4 * ((d : ℝ) ^ 2 + 1))
    have hr' : (0 : ℝ) < r := hr
    have hη : 0 < η := by positivity
    choose δ hδ h using fun p : Fin d × Fin d => contVersion_noise_small hX hk₀ T p.1 p.2 hη
    have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ p, a < δ p :=
      eventually_all.2 fun p => nhdsWithin_le_nhds (eventually_lt_nhds (hδ p))
    obtain ⟨a, ha, ha0⟩ := (hev.and self_mem_nhdsWithin).exists
    refine ⟨a, ha0, fun x y hxy => ?_⟩
    let A (p : Fin d × Fin d) : Set Ω :=
      {ω | ∃ t ≤ T, ε < |X t ω x p.1 p.2 - X t ω y p.1 p.2|}
    have hsub : {ω | ∃ t ≤ T, ε < dist (F x ω t) (F y ω t)} ⊆ ⋃ p, A p := by
      rintro ω ⟨t, ht, hd⟩
      by_contra hc
      refine hd.not_ge ((dist_pi_le_iff hε.le).2 fun i => (dist_pi_le_iff hε.le).2 fun j => ?_)
      exact le_of_not_gt fun hlt => hc (mem_iUnion.2 ⟨(i, j), t, ht, hlt⟩)
    have hA (p : Fin d × Fin d) : P (A p) ≤ ENNReal.ofReal (4 * η / ε ^ 2) := by
      have hcont (z : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
          Continuous fun t => X t ω z p.1 p.2 := (hX.continuous ω z).matrix_elem p.1 p.2
      refine (contVersion_crossing
        ((contVersion_noise_martingale hX x p.1 p.2).sub
          (contVersion_noise_martingale hX y p.1 p.2))
        (fun ω => (hcont x ω).sub (hcont y ω)) T
        ((contVersion_memLp_noise hX T x p.1 p.2).sub (contVersion_memLp_noise hX T y p.1 p.2))
        hε).trans (ENNReal.ofReal_le_ofReal ?_)
      gcongr
      exact (h p x y (hxy.trans (ha p))).le
    refine (measure_mono hsub).trans <| (measure_iUnion_fintype_le P A).trans <|
      (Finset.sum_le_sum fun p _ => hA p).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    have he : 4 * η / ε ^ 2 = r / ((d : ℝ) ^ 2 + 1) := by
      simp only [η]
      field_simp
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
      he, ← mul_div_assoc, div_le_iff₀ (by positivity), Nat.cast_mul]
    nlinarith
  obtain ⟨V, hVm, hV⟩ := exists_measurable_path_version (P := P)
    (E := Fin d → Fin d → ℝ) F hF 0 hsmall
  -- remove the trace, which vanishes almost surely, on the exceptional set
  let π (A : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ := A - (A.trace / d) • 1
  have hπ (A : Matrix (Fin d) (Fin d) ℝ) : (π A).trace = 0 := by
    rcases eq_or_ne d 0 with rfl | hd
    · simp [Matrix.trace]
    · simp only [π, trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul,
        div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hd : (d : ℝ) ≠ 0), sub_self]
  have hπc : Continuous π := continuous_id.sub
    (((continuous_id.matrix_trace).div_const _).smul continuous_const)
  have hof : Continuous fun A : Fin d → Fin d → ℝ => Matrix.of A := continuous_id
  have hcomp : Continuous fun p : C(ℝ≥0, Fin d → Fin d → ℝ) × ℝ≥0 => π (Matrix.of (p.1 p.2)) :=
    hπc.comp (hof.comp continuous_eval)
  refine ⟨fun t ω x => π (Matrix.of (V (ω, x) t)), ?_, fun ω x => ?_, fun _ _ _ => hπ _,
    fun x => ?_⟩
  · have hm : Measurable fun p : Ω × ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
        (V (p.1, p.2.2), p.2.1) :=
      (hVm.comp (measurable_fst.prodMk measurable_snd.snd)).prodMk measurable_snd.fst
    refine (Matrix.measurable_of _ _ _).comp (?_ : Measurable
      fun p : Ω × ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
        Matrix.of.symm (π (Matrix.of (V (p.1, p.2.2) p.2.1))))
    have h : Continuous fun p : C(ℝ≥0, Fin d → Fin d → ℝ) × ℝ≥0 =>
        Matrix.of.symm (π (Matrix.of (p.1 p.2))) := hcomp
    exact h.measurable.comp hm
  · exact hcomp.comp (continuous_const.prodMk continuous_id)
  · filter_upwards [hV x] with ω hω t
    have h : Matrix.of (V (ω, x) t) = X t ω x := by rw [hω]; rfl
    simp only [h, π, hX.traceless, zero_div, zero_smul, sub_zero]

end MatrixChaos.Separable
