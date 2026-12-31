module

public import MatrixChaos.Spectra.RootedBands.RootPath
import MatrixChaos.Frozen.SatisfiesK2_apply_zero
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Spectra.RootedBands.Modulus
import MatrixChaos.Spectra.RootedBands.ModulusLaw
import MatrixChaos.Spectra.RootedBands.ModulusMoments
import MatrixChaos.Spectra.RootedBands.PathTail
import MatrixChaos.Spectra.Variational.Geometry

/-! # The bad event at the root (`12-spectra.tex:137`, `12-spectra.tex:175`)

Under the rooted measure of a fixed or varying tilt, the lengths stay within `u` of their mean up
to the band `n` and the moduli of the bands before `n` are at most `e^{u'}`, except on an event of
small mass. The constants depend only on the model and on a bound for the tilts. -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal

namespace MatrixChaos.Spectra

universe uLaw

variable {d : ℕ}

/-- The points at which, before the band `n`, the lengths are farther than `u` from the mean of
the tilt `θ`, or a band modulus is larger than `e^{u'}`; this is the complement of `𝖦` in
`12-spectra.tex:137`. -/
@[expose] def rootBadSet {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {hX : IsSepNoise P X σS2 σΩ2 k₀}
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hd : 2 ≤ d) (hE' : IsSmoothContVersion hX β E')
    (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ) (θ : ℕ → Fin d → ℝ) (n : ℕ) (u u' : ℝ) :
    Set (Ω × EuclideanSpace ℝ (Fin d)) :=
  {p | (∃ m ≤ n, u < euclidNorm (bandLengths hE' hΞ m p.1 p.2 -
      variableTiltMean d hd (energyExponent d σS2 β) θ m)) ∨
    ∃ i < n, ENNReal.ofReal (Real.exp u') < bandModulus hE' i p.1 p.2}

private theorem measurableSet_bad {S : Type*} [MeasurableSpace S] {n : ℕ} {L : ℕ → S → Fin d → ℝ}
    {U : ℕ → S → ℝ≥0∞} (hL : ∀ m ≤ n, Measurable (L m)) (hU : ∀ i < n, Measurable (U i))
    (c : ℕ → Fin d → ℝ) (u : ℝ) (a : ℝ≥0∞) :
    MeasurableSet {p | (∃ m ≤ n, u < euclidNorm (L m p - c m)) ∨ ∃ i < n, a < U i p} := by
  have he : {p | (∃ m ≤ n, u < euclidNorm (L m p - c m)) ∨ ∃ i < n, a < U i p} =
      (⋃ m ∈ Set.Iic n, {p | u < euclidNorm (L m p - c m)}) ∪ ⋃ i ∈ Set.Iio n, {p | a < U i p} := by
    ext p
    simp
  rw [he]
  refine (MeasurableSet.biUnion (Set.to_countable _) fun m hm => ?_).union
    (MeasurableSet.biUnion (Set.to_countable _) fun i hi => measurableSet_lt measurable_const
      (hU i hi))
  refine measurableSet_lt measurable_const (Real.continuous_sqrt.measurable.comp
    (Finset.measurable_fun_sum _ fun j _ => ?_))
  have h := (measurable_pi_apply j).comp ((hL m hm).sub_const (c m))
  exact h.mul h

/-- The bad set is measurable for the past at the band `n` and the position. -/
theorem measurableSet_rootBadSet {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {hX : IsSepNoise P X σS2 σΩ2 k₀}
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hk₀1 : k₀ 0 = 1)
    (hd : 2 ≤ d) (hE' : IsSmoothContVersion hX β E') (hΞm : Measurable Ξ)
    (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ) (θ : ℕ → Fin d → ℝ) (n : ℕ) (u u' : ℝ) :
    MeasurableSet[(bandPast hX n).prod inferInstance] (rootBadSet hd hE' hΞ θ n u u') := by
  have hL (m : ℕ) (hm : m ≤ n) := measurable_bandLengths_prod_past hk₀1 hE' hΞm hΞ hm
  have hU (i : ℕ) (hi : i < n) : Measurable[(bandPast hX n).prod inferInstance]
      fun p : Ω × EuclideanSpace ℝ (Fin d) => bandModulus hE' i p.1 p.2 :=
    measurable_bandModulus_prod_past hd hk₀1 hE' i (by exact_mod_cast hi)
  unfold rootBadSet
  generalize bandModulus hE' = U at hU ⊢
  let _ : MeasurableSpace (Ω × EuclideanSpace ℝ (Fin d)) := (bandPast hX n).prod inferInstance
  exact measurableSet_bad hL hU _ _ _

private theorem lintegral_bandModulus_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {σS2 σΩ2 β : ℝ} {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} {hX : IsSepNoise P X σS2 σΩ2 k₀}
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hd : 2 ≤ d) (hS : 0 < σS2)
    (hΩ : 0 ≤ σΩ2) (hk₀ : SatisfiesK2 k₀ 1 φ) (hβ : β ≠ 0)
    (hv0 : 0 < energyExponent d σS2 β) (hv : energyExponent d σS2 β < 2 * d)
    (hE' : IsSmoothContVersion hX β E') (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {θ : ℕ → Fin d → ℝ} (hθ : ∀ i, θ i ∈ sumZero d) (x : EuclideanSpace ℝ (Fin d)) {i n : ℕ}
    (hi : i < n) (a : ℝ≥0∞) :
    ∫⁻ ω in {ω | a < bandModulus hE' i ω x}, ENNReal.ofReal (variableTilt d hd
        (energyExponent d σS2 β) θ (fun j => bandLengths hE' hΞ j ω x) n) ∂P ≤
      ENNReal.ofReal (Real.exp (spectraK d hd (energyExponent d σS2 β) / 2 * (θ i ⬝ᵥ θ i))) *
        P {ω | a < bandModulus hE' i ω x} ^ (1 / 2 : ℝ) := by
  have hk₀1 := hk₀.apply_zero hd
  have hind := indep_bandModulus_past hd (hk₀.satisfiesK1 hd) hk₀1 hE' i x
  have hU : Measurable[(bandPast hX (i + 1)).prod inferInstance]
      fun p : Ω × EuclideanSpace ℝ (Fin d) => bandModulus hE' i p.1 p.2 :=
    measurable_bandModulus_prod_past hd hk₀1 hE' i (by exact_mod_cast le_rfl)
  generalize bandModulus hE' i = U at hind hU ⊢
  have hA : MeasurableSet[bandPast hX (i + 1)] {ω | a < U ω x} := by
    let _ : MeasurableSpace Ω := bandPast hX (i + 1)
    exact measurableSet_lt measurable_const (hU.comp (measurable_id.prodMk measurable_const))
  refine lintegral_variableTilt_indicator_le (ℱ := bandPast hX)
    (L := fun j ω => bandLengths hE' hΞ j ω x)
    (measurable_bandLengths hk₀1 hE' hΞ x)
    (indep_bandLengths_increment hd hS hΩ hk₀ hβ hv hE' hΞ x)
    (lintegral_exp_bandLengths_increment hd hS hΩ hk₀ hβ hv0 hv hE' hΞ x) hθ hi hA
    (indep_of_indep_of_le_left hind (MeasurableSpace.generateFrom_le fun s hs => ?_))
  rw [Set.mem_singleton_iff.1 hs]
  exact ⟨Set.Ioi a, measurableSet_Ioi, rfl⟩

/-- **The rooted tail** (`12-spectra.tex:137`, `12-spectra.tex:175`) at a point, for fixed and
varying tilts of bounded size: the weight of the bad event before the band `n ≤ t` is at most
`C (t + 1) (e^{-c ε² t} + e^{-ε t})`. -/
theorem exists_lintegral_rootBadSet_le (hd : 2 ≤ d) {σS2 σΩ2 β : ℝ} (hS : 0 < σS2)
    (hΩ : 0 ≤ σΩ2) (hβ : β ≠ 0) (k₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hv : energyExponent d σS2 β < 2 * d) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK2 k₀ 1 φ →
      ∀ {Ω : Type uLaw} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (hX : IsSepNoise P X σS2 σΩ2 k₀)
        (E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (hE' : IsSmoothContVersion hX β E')
        (Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ)
        (θ : ℕ → Fin d → ℝ), (∀ i, θ i ∈ sumZero d) → (∀ i, θ i ⬝ᵥ θ i ≤ R) →
        ∀ (x : EuclideanSpace ℝ (Fin d)) (n : ℕ) (t ε : ℝ), 0 < t → (n : ℝ) ≤ t → 0 ≤ ε →
          ∫⁻ ω in {ω | (ω, x) ∈ rootBadSet hd hE' hΞ θ n (ε * t) (ε * t)},
              ENNReal.ofReal (variableTilt d hd (energyExponent d σS2 β) θ
                (fun i => bandLengths hE' hΞ i ω x) n) ∂P ≤
            ENNReal.ofReal (C * (t + 1) *
              (Real.exp (-(c * ε ^ 2 * t)) + Real.exp (-(ε * t)))) := by
  have hv0 : 0 < energyExponent d σS2 β := by unfold energyExponent tensorB; positivity
  have hk := spectraK_pos hd hv0
  set v := energyExponent d σS2 β
  set k := spectraK d hd v
  have hne : (σS2, σΩ2) ≠ (0, 0) := fun h => hS.ne' (congrArg Prod.fst h)
  obtain ⟨D, hD, hDb⟩ := exists_measure_bandModulus_gt_le.{uLaw} hd hS.le hΩ hne β k₀ two_pos
  let M := Real.exp (k / 2 * R) * Real.sqrt D
  have hM : 0 < M := by positivity
  refine ⟨2 * d + M, by positivity, 1 / (2 * d * k), by positivity, ?_⟩
  intro φ hk₀ Ω _ P _ X hX E' hE' Ξ hΞ θ hθ hθR x n t ε ht hnt hε
  let w (ω : Ω) := ENNReal.ofReal (variableTilt d hd v θ (fun i => bandLengths hE' hΞ i ω x) n)
  let A₀ := {ω | ∃ m ≤ n, ε * t < euclidNorm (bandLengths hE' hΞ m ω x -
    variableTiltMean d hd v θ m)}
  let A₁ (i : Fin n) := {ω | ENNReal.ofReal (Real.exp (ε * t)) < bandModulus hE' i ω x}
  have hset : {ω | (ω, x) ∈ rootBadSet hd hE' hΞ θ n (ε * t) (ε * t)} = A₀ ∪ ⋃ i, A₁ i := by
    ext ω
    simp only [rootBadSet, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, A₀, A₁]
    exact or_congr Iff.rfl ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩, fun ⟨i, h⟩ => ⟨i, i.2, h⟩⟩
  have h₀ : ∫⁻ ω in A₀, w ω ∂P ≤
      ENNReal.ofReal (2 * d * (t + 1) * Real.exp (-(1 / (2 * d * k) * ε ^ 2 * t))) := by
    have he : A₀ =ᵐ[P] {ω | ∃ m ≤ n, ε * t < euclidNorm (bandLengths hE' hΞ m ω x -
        bandLengths hE' hΞ 0 ω x - variableTiltMean d hd v θ m)} := by
      filter_upwards [bandLengths_zero_ae hd hk₀ hE' hΞ] with ω hω
      apply propext
      change (∃ m ≤ n, _) ↔ ∃ m ≤ n, _
      simp only [hω x, sub_zero]
    rw [setLIntegral_congr he]
    refine (lintegral_variableTilt_deviation_le (ℱ := bandPast hX)
      (L := fun j ω => bandLengths hE' hΞ j ω x) hv0
      (measurable_bandLengths (hk₀.apply_zero hd) hE' hΞ x)
      (indep_bandLengths_increment hd hS hΩ hk₀ hβ hv hE' hΞ x)
      (lintegral_exp_bandLengths_increment hd hS hΩ hk₀ hβ hv0 hv hE' hΞ x) hθ ht hnt
      (mul_nonneg hε ht.le)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hexp : (ε * t) ^ 2 / (2 * d * k * t) = 1 / (2 * d * k) * ε ^ 2 * t := by
      field_simp
    rw [hexp]
    gcongr
  have h₁ (i : Fin n) : ∫⁻ ω in A₁ i, w ω ∂P ≤ ENNReal.ofReal (M * Real.exp (-(ε * t))) := by
    refine (lintegral_bandModulus_gt_le hd hS hΩ hk₀ hβ hv0 hv hE' hΞ hθ x i.2 _).trans ?_
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (hθR i) (by positivity : 0 ≤ k / 2))))
      (ENNReal.rpow_le_rpow (hDb φ hk₀ P X hX E' hE' i x (ε * t)) (by norm_num))).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), Real.mul_rpow hD.le (Real.exp_nonneg _),
      ← Real.exp_mul, ← Real.sqrt_eq_rpow, ← mul_assoc,
      show -(2 * (ε * t)) * (1 / 2) = -(ε * t) by ring]
  calc ∫⁻ ω in {ω | (ω, x) ∈ rootBadSet hd hE' hΞ θ n (ε * t) (ε * t)}, w ω ∂P
      ≤ ∫⁻ ω in A₀, w ω ∂P + ∑ i, ∫⁻ ω in A₁ i, w ω ∂P := by
        rw [hset]
        refine (lintegral_union_le _ _ _).trans (add_le_add_right ?_ _)
        exact (lintegral_iUnion_le _ _).trans_eq (tsum_fintype _)
    _ ≤ ENNReal.ofReal (2 * d * (t + 1) * Real.exp (-(1 / (2 * d * k) * ε ^ 2 * t))) +
          ∑ _i : Fin n, ENNReal.ofReal (M * Real.exp (-(ε * t))) :=
        add_le_add h₀ (Finset.sum_le_sum fun i _ => h₁ i)
    _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have e₁ := Real.exp_nonneg (-(1 / (2 * d * k) * ε ^ 2 * t))
        have e₂ := Real.exp_nonneg (-(ε * t))
        have h : (n : ℝ) * (M * Real.exp (-(ε * t))) ≤ (t + 1) * (M * Real.exp (-(ε * t))) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hM.le e₂)
        have h₂ : 0 ≤ 2 * d * (t + 1) * Real.exp (-(ε * t)) := by positivity
        have h₃ : 0 ≤ M * (t + 1) * Real.exp (-(1 / (2 * d * k) * ε ^ 2 * t)) := by positivity
        linarith

end MatrixChaos.Spectra
