module

public import Homogenization.Besov.Positive.ExactOverlap
public import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# The product estimate for the positive Besov seminorms

Display (C.9) of ABK26, for all exponents `p, q, ζ, ξ ∈ [1, ∞]` and all real orders. The seminorm
is the one of (C.2): the means over the overlapping cubes `z + □_n ⊆ □_m`, `z ∈ 3^{n-1} ℤ^d`, of
the normalized `L^p` oscillations, with the weights `3^{-ns}` and an `ℓ^q` sum over the scales
`n ≤ m`. The library kernel `exactOverlapFiniteSeminorm` has only finite `p, q` and orders in
`(0, 1)`, while the orders `s + d/(ζ'p)` and `s + d/ξ` in (C.9) are not bounded by one; on the
common range the two seminorms agree (`overlapBesovSeminorm_eq_exactOverlapFiniteSeminorm`).
-/

public section

open MeasureTheory Homogenization
open scoped ENNReal

namespace AnomalousScaling

/-- The normalized `ℓ^p` mean over a finite set; the maximum for `p = ∞`. -/
@[expose] noncomputable def finsetMeanNorm {ι : Type*} (D : Finset ι) (p : ℝ≥0∞)
    (a : ι → ℝ≥0∞) : ℝ≥0∞ :=
  if p = ∞ then D.sup a else ((D.card : ℝ≥0∞)⁻¹ * ∑ i ∈ D, a i ^ p.toReal) ^ p.toReal⁻¹

/-- The `ℓ^q` norm of a sequence; the supremum for `q = ∞`. -/
@[expose] noncomputable def seqNorm (q : ℝ≥0∞) (a : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  if q = ∞ then ⨆ j, a j else (∑' j, a j ^ q.toReal) ^ q.toReal⁻¹

variable {d : ℕ}

/-- The oscillation `‖u - (u)_{z+□_n}‖_{L^p(z+□_n)}` in the normalized norm on the overlapping
cube `z + □_n` of `S`. -/
@[expose] noncomputable def overlapOscillation (S : TriadicCube d) (p : ℝ≥0∞) (u : Vec d → ℝ) :
    ℝ≥0∞ :=
  eLpNorm (fun x ↦ u x - ∫ y, u y ∂ScalarOverlap.normalizedCubeMeasure S) p
    (ScalarOverlap.normalizedCubeMeasure S)

/-- The seminorm `[u]_{B^s_{p,q}(Q)}` of ABK26, (C.2), for all `p, q ∈ [1, ∞]` and every real order
`s`. The index `j` stands for the scale `n = m - j`. -/
@[expose] noncomputable def overlapBesovSeminorm (Q : TriadicCube d) (s : ℝ) (p q : ℝ≥0∞)
    (u : Vec d → ℝ) : ℝ≥0∞ :=
  seqNorm q fun j ↦ exactOverlapDepthWeight Q s j *
    finsetMeanNorm (ScalarOverlap.centersAtDepth Q j) p fun S ↦ overlapOscillation S p u

/-- For finite `p, q` and `s ∈ (0, 1)` this is the library's seminorm. -/
theorem overlapBesovSeminorm_eq_exactOverlapFiniteSeminorm (P : ExactOverlapFiniteParameters)
    (Q : TriadicCube d) {u : Vec d → ℝ} (hu : ExactOverlapIntegrable Q u) :
    overlapBesovSeminorm Q P.s P.pExponent P.qExponent u = exactOverlapFiniteSeminorm P Q u hu := by
  have hp : P.pExponent.toReal = P.p :=
    ENNReal.toReal_ofReal (zero_le_one.trans P.p_one_le)
  have hq : P.qExponent.toReal = P.q :=
    ENNReal.toReal_ofReal (zero_le_one.trans P.q_one_le)
  rw [overlapBesovSeminorm, seqNorm, ite_eq_right P.qExponent_ne_top, exactOverlapFiniteSeminorm, hq]
  congr 1
  refine tsum_congr fun j ↦ ?_
  rw [exactOverlapDepthTerm, exactOverlapDepthAverage, finsetMeanNorm,
    ite_eq_right P.pExponent_ne_top, hp]
  rw [← Finset.sum_attach]
  rfl

/-! ### The two discrete norms as `L^p` norms -/

private noncomputable def uniformOn {ι : Type*} [MeasurableSpace ι] (D : Finset ι) : Measure ι :=
  (D.card : ℝ≥0∞)⁻¹ • ∑ i ∈ D, Measure.dirac i

private theorem uniformOn_isProbability {ι : Type*} [MeasurableSpace ι] {D : Finset ι}
    (hD : D.Nonempty) : IsProbabilityMeasure (uniformOn D) := by
  refine ⟨?_⟩
  rw [uniformOn, Measure.smul_apply, Measure.finsetSum_apply]
  simp only [measure_univ, Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simpa using hD.ne_empty) (ENNReal.natCast_ne_top _)

private theorem finsetMeanNorm_eq_eLpNorm {ι : Type*} [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] (D : Finset ι) {p : ℝ≥0∞} (hp : p ≠ 0) (a : ι → ℝ≥0∞) :
    finsetMeanNorm D p a = eLpNorm a p (uniformOn D) := by
  have hmeas : AEStronglyMeasurable a (uniformOn D) :=
    (Measurable.of_discrete (f := a)).aestronglyMeasurable
  rcases eq_or_ne p ∞ with rfl | hp'
  · rw [finsetMeanNorm, ite_eq_left rfl, eLpNorm_exponent_top hmeas, eLpNormEssSup]
    simp only [enorm_eq_self]
    refine le_antisymm (Finset.sup_le fun i hi ↦ ?_) ?_
    · have h := ae_le_essSup (μ := uniformOn D) (f := a)
      have hne : uniformOn D {i} ≠ 0 := by
        rw [uniformOn, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
        refine mul_ne_zero (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)) ?_
        have h1 : (1 : ℝ≥0∞) ≤ ∑ k ∈ D, Measure.dirac k {i} := by
          refine le_of_eq_of_le ?_
            (Finset.single_le_sum (f := fun k ↦ Measure.dirac k {i}) (fun _ _ ↦ bot_le) hi)
          simp
        exact (zero_lt_one.trans_le h1).ne'
      by_contra hlt
      exact hne (measure_mono_null (fun x hx ↦ by
        rw [Set.mem_singleton_iff.1 hx]; exact hlt) h)
    · refine essSup_le_of_ae_le _ ?_
      refine Measure.ae_smul_measure ?_ _
      rw [ae_iff, Measure.finsetSum_apply]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Measure.dirac_apply' _ (MeasurableSet.of_discrete)]
      simp [Finset.le_sup hi]
  · rw [finsetMeanNorm, ite_eq_right hp', eLpNorm_eq_lintegral_rpow_enorm_toReal hp hp' hmeas]
    simp only [enorm_eq_self, one_div]
    congr 1
    rw [uniformOn, lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
    simp only [lintegral_dirac]

private theorem seqNorm_eq_eLpNorm {q : ℝ≥0∞} (hq : q ≠ 0) (a : ℕ → ℝ≥0∞) :
    seqNorm q a = eLpNorm a q Measure.count := by
  have hmeas : AEStronglyMeasurable a Measure.count :=
    (measurable_from_top (f := a)).aestronglyMeasurable
  rcases eq_or_ne q ∞ with rfl | hq'
  · rw [seqNorm, ite_eq_left rfl, eLpNorm_exponent_top hmeas, eLpNormEssSup]
    simp only [enorm_eq_self, essSup_count]
  · rw [seqNorm, ite_eq_right hq', eLpNorm_eq_lintegral_rpow_enorm_toReal hq hq' hmeas,
      lintegral_count, one_div]
    rfl

theorem finsetMeanNorm_mono {ι : Type*} {D : Finset ι} (p : ℝ≥0∞) {a b : ι → ℝ≥0∞}
    (h : ∀ i ∈ D, a i ≤ b i) : finsetMeanNorm D p a ≤ finsetMeanNorm D p b := by
  rw [finsetMeanNorm, finsetMeanNorm]
  split_ifs
  · exact Finset.sup_mono_fun h
  · gcongr with i hi
    exact h i hi

theorem seqNorm_mono (q : ℝ≥0∞) {a b : ℕ → ℝ≥0∞} (h : ∀ j, a j ≤ b j) :
    seqNorm q a ≤ seqNorm q b := by
  rw [seqNorm, seqNorm]
  split_ifs
  · exact iSup_mono h
  · gcongr with j
    exact h j

theorem finsetMeanNorm_le_of_exponent_le {ι : Type*} {D : Finset ι} (hD : D.Nonempty) {p r : ℝ≥0∞}
    (hp : p ≠ 0) (hpr : p ≤ r) (a : ι → ℝ≥0∞) : finsetMeanNorm D p a ≤ finsetMeanNorm D r a := by
  let : MeasurableSpace ι := ⊤
  have : DiscreteMeasurableSpace ι := ⟨fun _ ↦ trivial⟩
  rw [finsetMeanNorm_eq_eLpNorm D hp, finsetMeanNorm_eq_eLpNorm D (hp.bot_lt.trans_le hpr).ne']
  have := uniformOn_isProbability hD
  exact eLpNorm_le_eLpNorm_of_exponent_le hpr

theorem finsetMeanNorm_add_le {ι : Type*} (D : Finset ι) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (a b : ι → ℝ≥0∞) :
    finsetMeanNorm D p (fun i ↦ a i + b i) ≤ finsetMeanNorm D p a + finsetMeanNorm D p b := by
  have h0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  let : MeasurableSpace ι := ⊤
  have : DiscreteMeasurableSpace ι := ⟨fun _ ↦ trivial⟩
  rw [finsetMeanNorm_eq_eLpNorm D h0, finsetMeanNorm_eq_eLpNorm D h0,
    finsetMeanNorm_eq_eLpNorm D h0]
  exact eLpNorm_add_le (f := a) (g := b) (μ := uniformOn D) hp

theorem finsetMeanNorm_const_mul {ι : Type*} (D : Finset ι) {p : ℝ≥0∞} (hp : p ≠ 0) (c : ℝ≥0∞)
    (a : ι → ℝ≥0∞) : finsetMeanNorm D p (fun i ↦ c * a i) = c * finsetMeanNorm D p a := by
  rw [finsetMeanNorm, finsetMeanNorm]
  split_ifs with h
  · simp only [Finset.sup_eq_iSup, ENNReal.mul_iSup]
  · have hp' : 0 < p.toReal := ENNReal.toReal_pos hp h
    simp only [ENNReal.mul_rpow_of_nonneg _ _ hp'.le, ← Finset.mul_sum]
    rw [mul_left_comm, ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hp'.le),
      ENNReal.rpow_rpow_inv hp'.ne']

theorem seqNorm_add_le {q : ℝ≥0∞} (hq : 1 ≤ q) (a b : ℕ → ℝ≥0∞) :
    seqNorm q (fun j ↦ a j + b j) ≤ seqNorm q a + seqNorm q b := by
  have h0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  rw [seqNorm_eq_eLpNorm h0, seqNorm_eq_eLpNorm h0, seqNorm_eq_eLpNorm h0]
  exact eLpNorm_add_le (f := a) (g := b) (μ := Measure.count) hq

theorem seqNorm_const_mul {q : ℝ≥0∞} (hq : q ≠ 0) (c : ℝ≥0∞) (a : ℕ → ℝ≥0∞) :
    seqNorm q (fun j ↦ c * a j) = c * seqNorm q a := by
  rw [seqNorm, seqNorm]
  split_ifs with h
  · rw [ENNReal.mul_iSup]
  · have hq' : 0 < q.toReal := ENNReal.toReal_pos hq h
    simp only [ENNReal.mul_rpow_of_nonneg _ _ hq'.le, ENNReal.tsum_mul_left]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hq'.le), ENNReal.rpow_rpow_inv hq'.ne']

/-! ### One cube -/

theorem normalizedCubeMeasure_isProbability (S : TriadicCube d) :
    IsProbabilityMeasure (ScalarOverlap.normalizedCubeMeasure S) :=
  ⟨ScalarOverlap.normalizedCubeMeasure_apply_univ S⟩

/-- The oscillation of `u` is at most twice the distance of `u` to any constant; here to zero. -/
theorem overlapOscillation_le_two_mul (S : TriadicCube d) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (u : Vec d → ℝ) :
    overlapOscillation S p u ≤ 2 * eLpNorm u p (ScalarOverlap.normalizedCubeMeasure S) := by
  have := normalizedCubeMeasure_isProbability S
  set μ := ScalarOverlap.normalizedCubeMeasure S with hμ
  by_cases hu : AEStronglyMeasurable u μ
  · have h0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    refine (eLpNorm_sub_le hp).trans ?_
    rw [two_mul]
    refine add_le_add le_rfl ?_
    rw [eLpNorm_const _ h0 (IsProbabilityMeasure.ne_zero μ)]
    simp only [measure_univ, ENNReal.one_rpow, mul_one]
    calc ‖∫ y, u y ∂μ‖ₑ ≤ ∫⁻ y, ‖u y‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
      _ = eLpNorm u 1 μ := (eLpNorm_one_eq_lintegral_enorm hu).symm
      _ ≤ eLpNorm u p μ := eLpNorm_le_eLpNorm_of_exponent_le hp
  · rw [eLpNorm_of_not_aestronglyMeasurable hu]
    simp

/-- The normalized norm on a subcube of scale `n` is at most `3^{-nd/r}` times the norm on `Q`. -/
theorem eLpNorm_overlap_le {Q S : TriadicCube d} {j : ℕ} (hS : S ∈ ScalarOverlap.centersAtDepth Q j)
    (r : ℝ≥0∞) (u : Vec d → ℝ) :
    eLpNorm u r (ScalarOverlap.normalizedCubeMeasure S) ≤
      (3 : ℝ≥0∞) ^ (-((exactOverlapSourceDepth Q j : ℤ) : ℝ) * (d / r.toReal)) *
        eLpNorm u r (volume.restrict (cubeSet Q)) := by
  have hvol : ENNReal.ofReal ((ScalarOverlap.cubeVolume S)⁻¹) =
      (3 : ℝ≥0∞) ^ (-((exactOverlapSourceDepth Q j : ℤ) : ℝ) * d) := by
    have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by simp
    rw [h3, ENNReal.ofReal_rpow_of_pos (by norm_num), ScalarOverlap.cubeVolume,
      ScalarOverlap.scaleFactor_eq_cubeScaleFactor_div_pow_of_mem_centersAtDepth hS]
    congr 1
    rw [neg_mul, Real.rpow_neg (by norm_num), Real.rpow_mul_natCast (by norm_num),
      Real.rpow_intCast, exactOverlapSourceDepth, zpow_sub₀ (by norm_num), zpow_natCast]
    simp [cubeScaleFactor]
  rw [ScalarOverlap.normalizedCubeMeasure]
  refine (eLpNorm_smul_measure_le (ε := ℝ) _ u r _).trans ?_
  rw [hvol, smul_eq_mul, ← ENNReal.rpow_mul, one_div, ENNReal.toReal_inv, mul_assoc,
    ← div_eq_mul_inv]
  gcongr
  rw [ScalarOverlap.cubeMeasure]
  exact Measure.restrict_mono (ScalarOverlap.cubeSet_subset_cubeSet_of_mem_centersAtDepth hS) le_rfl

private theorem integrable_overlap {Q S : TriadicCube d} {j : ℕ}
    (hS : S ∈ ScalarOverlap.centersAtDepth Q j) {u : Vec d → ℝ}
    (hu : IntegrableOn u (cubeSet Q)) :
    Integrable u (ScalarOverlap.normalizedCubeMeasure S) := by
  rw [ScalarOverlap.normalizedCubeMeasure]
  refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
  rw [ScalarOverlap.cubeMeasure]
  exact hu.mono_set (ScalarOverlap.cubeSet_subset_cubeSet_of_mem_centersAtDepth hS)

/-- The product estimate on one cube: the second display of the proof of (C.9). -/
theorem overlapOscillation_mul_le (S : TriadicCube d) {p r t ξ : ℝ≥0∞} (hp : 1 ≤ p) (hξ : 1 ≤ ξ)
    [ENNReal.HolderTriple r t p] {f g : Vec d → ℝ}
    (hf : Integrable f (ScalarOverlap.normalizedCubeMeasure S))
    (hg : Integrable g (ScalarOverlap.normalizedCubeMeasure S)) :
    overlapOscillation S p (fun x ↦ f x * g x) ≤
      2 * (eLpNorm f r (ScalarOverlap.normalizedCubeMeasure S) * overlapOscillation S t g) +
        eLpNorm g ξ (ScalarOverlap.normalizedCubeMeasure S) * overlapOscillation S p f := by
  have := normalizedCubeMeasure_isProbability S
  set μ := ScalarOverlap.normalizedCubeMeasure S with hμ
  set c : ℝ := ∫ y, g y ∂μ with hc
  set h : Vec d → ℝ := fun x ↦ f x * (g x - c) with hh
  have hgc : AEStronglyMeasurable (fun x ↦ g x - c) μ := hg.1.sub aestronglyMeasurable_const
  have hhm : AEStronglyMeasurable h μ := hf.1.mul hgc
  have hHolder : eLpNorm h p μ ≤ eLpNorm f r μ * overlapOscillation S t g :=
    eLpNorm_smul_le_mul_eLpNorm (φ := f) (f := fun x ↦ g x - c) hf.1 hgc
  have hmean : ‖c‖ₑ ≤ eLpNorm g ξ μ := by
    calc ‖∫ y, g y ∂μ‖ₑ ≤ ∫⁻ y, ‖g y‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
      _ = eLpNorm g 1 μ := (eLpNorm_one_eq_lintegral_enorm hg.1).symm
      _ ≤ eLpNorm g ξ μ := eLpNorm_le_eLpNorm_of_exponent_le hξ
  by_cases htop : eLpNorm h p μ = ∞
  · rw [htop, top_le_iff] at hHolder
    rw [hHolder]
    simp
  have hhi : Integrable h μ :=
    memLp_one_iff_integrable.1 (MemLp.mono_exponent (p := 1) (q := p) (lt_top_iff_ne_top.2 htop) hp)
  have hdecomp : (fun x ↦ f x * g x - ∫ y, f y * g y ∂μ) =
      (fun x ↦ h x - ∫ y, h y ∂μ) + fun x ↦ c * (f x - ∫ y, f y ∂μ) := by
    have hsplit : ∫ y, f y * g y ∂μ = (∫ y, h y ∂μ) + c * ∫ y, f y ∂μ := by
      rw [← integral_const_mul, ← integral_add hhi (hf.const_mul c)]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      simp only [hh]
      ring
    funext x
    rw [hsplit, Pi.add_apply]
    simp only [hh]
    ring
  calc overlapOscillation S p (fun x ↦ f x * g x)
      = eLpNorm ((fun x ↦ h x - ∫ y, h y ∂μ) + fun x ↦ c * (f x - ∫ y, f y ∂μ)) p μ := by
        rw [← hdecomp]
        rfl
    _ ≤ overlapOscillation S p h + eLpNorm (fun x ↦ c * (f x - ∫ y, f y ∂μ)) p μ :=
        eLpNorm_add_le hp
    _ ≤ 2 * eLpNorm h p μ + ‖c‖ₑ * overlapOscillation S p f := by
        refine add_le_add (overlapOscillation_le_two_mul S hp h) (le_of_eq ?_)
        exact eLpNorm_const_smul c (fun x ↦ f x - ∫ y, f y ∂μ) p μ
    _ ≤ _ := by gcongr

private theorem exactOverlapDepthWeight_mul (Q : TriadicCube d) (s t : ℝ) (j : ℕ) :
    exactOverlapDepthWeight Q s j *
        (3 : ℝ≥0∞) ^ (-((exactOverlapSourceDepth Q j : ℤ) : ℝ) * t) =
      exactOverlapDepthWeight Q (s + t) j := by
  rw [exactOverlapDepthWeight, exactOverlapDepthWeight,
    ← ENNReal.rpow_add _ _ (by norm_num) (by norm_num), mul_add]

/-- ABK26, (C.9), for every real order `s` and `p, q, ζ, ξ ∈ [1, ∞]`, where `ζ'` is the exponent
conjugate to `ζ`; the norms of `f` and `g` on the right are not normalized. The constants `2, 1`
are better than the printed `4, 2`. Here `1/∞` is `0`. -/
theorem overlapBesovSeminorm_mul_le (Q : TriadicCube d) (s : ℝ) {p q ζ ζ' ξ : ℝ≥0∞} (hp : 1 ≤ p)
    (hq : 1 ≤ q) [ENNReal.HolderConjugate ζ ζ'] (hξ : 1 ≤ ξ) {f g : Vec d → ℝ}
    (hf : IntegrableOn f (cubeSet Q)) (hg : IntegrableOn g (cubeSet Q)) :
    overlapBesovSeminorm Q s p q (fun x ↦ f x * g x) ≤
      2 * eLpNorm f (ζ' * p) (volume.restrict (cubeSet Q)) *
          overlapBesovSeminorm Q (s + d / (ζ' * p).toReal) (ζ * p) q g +
        eLpNorm g ξ (volume.restrict (cubeSet Q)) *
          overlapBesovSeminorm Q (s + d / ξ.toReal) p q f := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hζ : 1 ≤ ζ := ENNReal.HolderConjugate.one_le ζ ζ'
  have hζ' : 1 ≤ ζ' := ENNReal.HolderConjugate.one_le ζ' ζ
  have hpζ : p ≤ ζ * p := le_mul_of_one_le_left' hζ
  have : ENNReal.HolderTriple (ζ' * p) (ζ * p) p := by
    refine ⟨?_⟩
    rw [ENNReal.mul_inv (.inl (zero_lt_one.trans_le hζ').ne') (.inr hp0),
      ENNReal.mul_inv (.inl (zero_lt_one.trans_le hζ).ne') (.inr hp0), ← add_mul,
      ENNReal.HolderConjugate.inv_add_inv_eq_one ζ' ζ, one_mul]
  set F := eLpNorm f (ζ' * p) (volume.restrict (cubeSet Q))
  set G := eLpNorm g ξ (volume.restrict (cubeSet Q))
  rw [overlapBesovSeminorm, overlapBesovSeminorm, overlapBesovSeminorm,
    ← seqNorm_const_mul hq0, ← seqNorm_const_mul hq0]
  refine (seqNorm_mono q fun j ↦ ?_).trans (seqNorm_add_le hq _ _)
  set D := ScalarOverlap.centersAtDepth Q j
  set n : ℝ := ((exactOverlapSourceDepth Q j : ℤ) : ℝ) with hn
  set A : ℝ≥0∞ := 2 * ((3 : ℝ≥0∞) ^ (-n * (d / (ζ' * p).toReal)) * F) with hA
  set B : ℝ≥0∞ := (3 : ℝ≥0∞) ^ (-n * (d / ξ.toReal)) * G with hB
  have hcube : ∀ S ∈ D, overlapOscillation S p (fun x ↦ f x * g x) ≤
      A * overlapOscillation S (ζ * p) g + B * overlapOscillation S p f := by
    intro S hS
    refine (overlapOscillation_mul_le S (r := ζ' * p) (t := ζ * p) hp hξ
      (integrable_overlap hS hf) (integrable_overlap hS hg)).trans ?_
    rw [hA, mul_assoc 2]
    gcongr
    · exact eLpNorm_overlap_le hS _ f
    · exact eLpNorm_overlap_le hS _ g
  have hdepth : finsetMeanNorm D p (fun S ↦ overlapOscillation S p fun x ↦ f x * g x) ≤
      A * finsetMeanNorm D (ζ * p) (fun S ↦ overlapOscillation S (ζ * p) g) +
        B * finsetMeanNorm D p fun S ↦ overlapOscillation S p f := by
    refine (finsetMeanNorm_mono p hcube).trans ((finsetMeanNorm_add_le D hp _ _).trans ?_)
    rw [finsetMeanNorm_const_mul D hp0, finsetMeanNorm_const_mul D hp0]
    gcongr
    exact finsetMeanNorm_le_of_exponent_le (ScalarOverlap.centersAtDepth_nonempty Q j) hp0 hpζ _
  refine (mul_le_mul_right hdepth _).trans (le_of_eq ?_)
  rw [← exactOverlapDepthWeight_mul Q s (d / (ζ' * p).toReal),
    ← exactOverlapDepthWeight_mul Q s (d / ξ.toReal), hA, hB, ← hn]
  ring

end AnomalousScaling
