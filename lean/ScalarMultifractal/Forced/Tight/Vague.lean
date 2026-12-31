module

public import AnomalousScaling.Model.Core.Rotation
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Algebra.Support
import MatrixChaos.Energy.Vague.Tests
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Limits of bounded measures from smooth compactly supported tests

`sections/14-forced.tex:47-55` (Lemma 13.1(b),(c)): the measure `μ_θ` is found from the limits of
`∫ χ ν|∇θ^ν|²`, `χ ∈ C_c^∞(ℝ^d)`, and countably many tests `χ` are enough.

* `exists_vagueTests`: a countable family of tests in `C_c^∞` such that every family of measures of
  bounded mass, for which the integrals of these tests converge, converges on all of `C_c` to a
  finite measure (Riesz–Markov–Kakutani).
* `exists_vagueLimit`: the same with convergence on all of `C_c^∞`.
* `measure_ext_of_smooth`: a finite measure is determined by its integrals of `C_c^∞`.
-/

public section

open MeasureTheory Filter Topology Set Homogenization
open scoped ENNReal CompactlySupported ContDiff

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- `C_c^∞` is dense in `C_c` for uniform convergence. -/
theorem exists_smooth_compactlySupported_near {f : Vec d → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : Vec d → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ ∀ x, |φ x - f x| ≤ ε := by
  obtain ⟨δ, hδ, hfδ⟩ := Metric.uniformContinuous_iff.1 (hc.uniformContinuous_of_continuous hf) ε hε
  obtain ⟨φ, hφ, hφf⟩ := hf.exists_contDiff_dist_le_of_forall_mem_ball_dist_le hδ
  refine ⟨φ, hφ, ?_, fun x ↦ hφf x ε fun y hy ↦ (hfδ hy).le⟩
  refine HasCompactSupport.intro (hc.isCompact.cthickening (r := δ)) fun x hx ↦ ?_
  have h0 (y) (hy : y ∈ Metric.ball x δ) : f y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
    hx (Metric.mem_cthickening_of_dist_le x y δ _ h (by
      rw [dist_comm]; exact (Metric.mem_ball.1 hy).le))
  have := hφf x 0 fun y hy ↦ by rw [h0 y hy, h0 x (Metric.mem_ball_self hδ), dist_self]
  rw [dist_le_zero.1 this, h0 x (Metric.mem_ball_self hδ)]

/-- Uniformly close functions have close integrals against a measure of bounded mass. -/
theorem abs_integral_sub_le_of_near {μ : Measure (Vec d)} [IsFiniteMeasure μ] {f g : Vec d → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (hg : Continuous g) (hgc : HasCompactSupport g)
    {ε : ℝ}
    (h : ∀ x, |f x - g x| ≤ ε) : |(∫ x, f x ∂μ) - ∫ x, g x ∂μ| ≤ ε * μ.real univ := by
  rw [← integral_sub (hf.integrable_of_hasCompactSupport hfc)
    (hg.integrable_of_hasCompactSupport hgc)]
  exact norm_integral_le_of_norm_le_const (.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (h x))

/-- **Countably many tests are enough.** There is a sequence in `C_c^∞` such that, for every family
of measures of mass at most `C < ∞` along a filter, convergence of the integrals of these tests
gives a finite measure of mass at most `C` to which the family converges on every continuous
function with compact support. -/
theorem exists_vagueTests (d : ℕ) :
    ∃ X : ℕ → Vec d → ℝ, (∀ i, ContDiff ℝ ∞ (X i) ∧ HasCompactSupport (X i)) ∧
      ∀ {T : Type} (l : Filter T) [l.NeBot] {C : ℝ≥0∞}, C < ⊤ → ∀ τ : T → Measure (Vec d),
        (∀ t, τ t univ ≤ C) → (∀ i, ∃ I : ℝ, Tendsto (fun t ↦ ∫ x, X i x ∂τ t) l (𝓝 I)) →
        ∃ μ : Measure (Vec d), μ univ ≤ C ∧ ∀ χ : Vec d → ℝ, Continuous χ → HasCompactSupport χ →
          Tendsto (fun t ↦ ∫ x, χ x ∂τ t) l (𝓝 (∫ x, χ x ∂μ)) := by
  obtain ⟨g, -, hg⟩ := MatrixChaos.Energy.exists_vague_convergence_tests (0 : Vec d)
  choose φ hφ hφc hφg using fun (i : ℕ ⊕ (ℕ × ℕ)) (k : ℕ) ↦ exists_smooth_compactlySupported_near
    (g i).continuous (g i).hasCompactSupport (Nat.one_div_pos_of_nat (α := ℝ) (n := k))
  obtain ⟨e, he⟩ := exists_surjective_nat ((ℕ ⊕ (ℕ × ℕ)) × ℕ)
  refine ⟨fun n ↦ φ (e n).1 (e n).2, fun n ↦ ⟨hφ _ _, hφc _ _⟩, fun {T} l _ {C} hC τ hτ hX ↦ ?_⟩
  have hfin (t) : IsFiniteMeasure (τ t) := ⟨(hτ t).trans_lt hC⟩
  have hreal (t) : (τ t).real univ ≤ C.toReal := ENNReal.toReal_mono hC.ne (hτ t)
  let L (t : T) : C_c(Vec d, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ ∫ x, f x ∂τ t
      map_add' := fun f h ↦ integral_add f.integrable h.integrable
      map_smul' := fun c f ↦ integral_const_mul c _ }
  have hpos (t) (f : C_c(Vec d, ℝ)) (hf : 0 ≤ f) : 0 ≤ L t f := integral_nonneg fun x ↦ hf x
  have hgl (i) : ∃ a : ℝ, Tendsto (fun t ↦ L t (g i)) l (𝓝 a) := by
    refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε ↦ ?_⟩)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < ε / (4 * (C.toReal + 1)) by positivity)
    obtain ⟨n, hn⟩ := he (i, k)
    obtain ⟨a, ha⟩ := hX n
    simp only [hn] at ha
    refine ⟨_, image_mem_map (Metric.tendsto_nhds.1 ha (ε / 4) (by positivity)), ?_⟩
    have near (t) : dist (L t (g i)) (∫ x, φ i k x ∂τ t) ≤ ε / 4 := by
      rw [dist_comm]
      refine (abs_integral_sub_le_of_near (hφ i k).continuous (hφc i k) (g i).continuous
        (g i).hasCompactSupport (hφg i k)).trans ?_
      calc 1 / ((k : ℝ) + 1) * (τ t).real univ ≤ ε / (4 * (C.toReal + 1)) * (C.toReal + 1) :=
            mul_le_mul hk.le ((hreal t).trans (by linarith)) measureReal_nonneg (by positivity)
        _ = ε / 4 := by field_simp
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    have hs : dist (∫ x, φ i k x ∂τ s) a < ε / 4 := hs
    have ht : dist (∫ x, φ i k x ∂τ t) a < ε / 4 := ht
    linarith [dist_triangle_right (L s (g i)) (L t (g i)) a, near s, near t,
      dist_triangle (L s (g i)) (∫ x, φ i k x ∂τ s) a, dist_triangle (L t (g i))
        (∫ x, φ i k x ∂τ t) a]
  choose Λ hΛ using hg l L hpos hgl
  let Λ' : C_c(Vec d, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := Λ
      map_add' := fun f h ↦ tendsto_nhds_unique (hΛ _)
        (by simpa only [map_add] using (hΛ f).add (hΛ h))
      map_smul' := fun c f ↦ tendsto_nhds_unique (hΛ _) (by
        simpa only [map_smul, RingHom.id_apply] using (hΛ f).const_smul c) }
  let P := PositiveLinearMap.mk₀ Λ' fun f hf ↦ ge_of_tendsto' (hΛ f) fun t ↦ hpos t f hf
  refine ⟨RealRMK.rieszMeasure P, ?_, fun χ hχ hχc ↦ ?_⟩
  · rw [← iUnion_compactCovering (Vec d), Monotone.measure_iUnion fun _ _ h ↦
      compactCovering_subset (Vec d) h]
    refine iSup_le fun n ↦ ?_
    obtain ⟨f, hf1, -, hfc, hf01⟩ := exists_continuous_one_zero_of_isCompact
      (isCompact_compactCovering (Vec d) n) isClosed_empty (disjoint_empty _)
    refine (RealRMK.rieszMeasure_le_of_eq_one P (f := ⟨f, hfc⟩) (fun x ↦ (hf01 x).1)
      (isCompact_compactCovering (Vec d) n) fun x hx ↦ hf1 hx).trans ?_
    refine ENNReal.ofReal_le_of_le_toReal (le_of_tendsto' (hΛ ⟨f, hfc⟩) fun t ↦
      le_trans ?_ (hreal t))
    refine (integral_mono (f.continuous.integrable_of_hasCompactSupport hfc)
      (integrable_const (1 : ℝ))
      fun x ↦ (hf01 x).2).trans_eq ?_
    simp
  · have h := hΛ ⟨⟨χ, hχ⟩, hχc⟩
    rwa [show Λ ⟨⟨χ, hχ⟩, hχc⟩ = ∫ x, χ x ∂RealRMK.rieszMeasure P from
      (RealRMK.integral_rieszMeasure P ⟨⟨χ, hχ⟩, hχc⟩).symm] at h

/-- **The limit measure.** Measures of mass at most `C < ∞` whose integrals of every
`χ ∈ C_c^∞(ℝ^d)` converge have a finite limit measure of mass at most `C`. -/
theorem exists_vagueLimit {C : ℝ≥0∞} (hC : C < ⊤) (τ : ℕ → Measure (Vec d))
    (hτ : ∀ n, τ n Set.univ ≤ C)
    (hlim : ∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      ∃ I : ℝ, Tendsto (fun n ↦ ∫ x, χ x ∂τ n) atTop (𝓝 I)) :
    ∃ μ : Measure (Vec d), IsFiniteMeasure μ ∧ μ Set.univ ≤ C ∧
      ∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
        Tendsto (fun n ↦ ∫ x, χ x ∂τ n) atTop (𝓝 (∫ x, χ x ∂μ)) := by
  obtain ⟨X, hX, h⟩ := exists_vagueTests d
  obtain ⟨μ, hμ, hχ⟩ := h atTop hC τ hτ fun i ↦ hlim _ (hX i).1 (hX i).2
  exact ⟨μ, ⟨hμ.trans_lt hC⟩, hμ, fun χ h1 h2 ↦ hχ χ h1.continuous h2⟩

/-- A finite measure on `ℝ^d` is determined by its integrals of `C_c^∞` functions. -/
theorem measure_ext_of_smooth {μ μ' : Measure (Vec d)} [IsFiniteMeasure μ] [IsFiniteMeasure μ']
    (h : ∀ χ : Vec d → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → ∫ x, χ x ∂μ = ∫ x, χ x ∂μ')
      : μ = μ' := by
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ eq_of_forall_dist_le fun ε hε ↦ ?_
  set M := μ.real univ + μ'.real univ + 1
  have hM : 0 < M := by positivity
  obtain ⟨φ, hφ, hφc, hφf⟩ := exists_smooth_compactlySupported_near f.continuous f.hasCompactSupport
    (div_pos hε hM)
  have h1 := abs_integral_sub_le_of_near (μ := μ) hφ.continuous hφc f.continuous
    f.hasCompactSupport hφf
  have h2 := abs_integral_sub_le_of_near (μ := μ') hφ.continuous hφc f.continuous
    f.hasCompactSupport hφf
  rw [← h φ hφ hφc] at h2
  calc dist (∫ x, f x ∂μ) (∫ x, f x ∂μ') ≤ ε / M * μ.real univ + ε / M * μ'.real univ :=
        (dist_triangle_left _ _ _).trans (add_le_add h1 h2)
    _ ≤ ε / M * M := by rw [← mul_add]; gcongr; simp [M]
    _ = ε := div_mul_cancel₀ _ hM.ne'

end ScalarMultifractal.Forced
