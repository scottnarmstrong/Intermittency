module

public import MatrixChaos.Lengths.GramSde.Law.Sandwich
public import MatrixChaos.Lengths.GramSde.Unique.Event
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Lengths.GramSde.Unique.Local
import MatrixChaos.Lengths.GramSde.Unique.Local
import MatrixChaos.Lengths.GramSde.Unique.Sqrt

/-! # One step of the comparison of two Gram chains

`sections/06-pf-brownian.tex:47`. Two chains `X' = √X R √X` and `Y' = √Y R' √Y` with `R, R'`
independent of the past `𝒢`, `E R = 1`, `E(R - R') = 0`. On a `𝒢`-event `A` where `X, Y ∈ gramBox n`
the difference of the next values equals
`(X - Y) + (√X - √Y)(R - 1)√X + √Y(R - 1)(√X - √Y) + √Y(R - R')√Y`, three centred sandwiches, so
`E|1_A(X' - Y')|² ≤ (1 + 2dn² E|R - 1|²) E|1_A(X - Y)|² + 2d²n² E|R - R'|²`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped MatrixOrder NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*}

private theorem gramStep_identity {a b R R' : Matrix (Fin d) (Fin d) ℝ} :
    a * R * a - b * R' * b = (a * a - b * b) + ((a - b) * (R - 1) * a + b * (R - 1) * (a - b) +
      b * (R - R') * b) := by
  noncomm_ring

private theorem memLp_of_frobNorm_le {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → Matrix (Fin d) (Fin d) ℝ} (hf : Measurable f) {B : ℝ}
    (hb : ∀ ω, frobNorm (f ω) ≤ B) (i j : Fin d) : MemLp (fun ω => f ω i j) 2 P :=
  MemLp.of_bound hf.eval_matrix.aestronglyMeasurable B (.of_forall fun ω => by
    rw [Real.norm_eq_abs]; exact (abs_apply_le_frobNorm _ i j).trans (hb ω))

private theorem frobNorm_indicator_le {A : Set Ω} {f : Ω → Matrix (Fin d) (Fin d) ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ ω ∈ A, frobNorm (f ω) ≤ B) (ω : Ω) :
    frobNorm (A.indicator f ω) ≤ B := by
  by_cases h : ω ∈ A
  · rw [Set.indicator_of_mem h]; exact hf ω h
  · rw [Set.indicator_of_notMem h]
    have : frobNorm (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
      simp [frobNorm, frob_eq_sum_entries]
    rw [this]; exact hB

private theorem frobNorm_sqrt_le {A : Matrix (Fin d) (Fin d) ℝ} {n : ℝ} (hA : A ∈ gramBox n)
    (hn : 0 < n) : frobNorm (CFC.sqrt A) ^ 2 ≤ d * n := by
  have h0 : (0 : Matrix (Fin d) (Fin d) ℝ) ≤ A :=
    (smul_nonneg (inv_nonneg.2 hn.le) zero_le_one).trans hA.1
  exact (gramSqrt_frobNorm_sq_le h0).trans (mul_le_mul_of_nonneg_left hA.2 (Nat.cast_nonneg _))

private theorem frobNorm_le_of_sq_le {t c : ℝ} (h : t ^ 2 ≤ c) : t ≤ c + 1 := by
  nlinarith [sq_nonneg (t - 1)]

theorem gramLaw_frobNorm_zero : frobNorm (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  simp [frobNorm, frob_eq_sum_entries]

open EulerL2 in
/-- **One step of the comparison.**  See the module docstring. -/
theorem gramChain_step {𝒢 mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (h𝒢 : 𝒢 ≤ mΩ) {n : ℝ} (hn : 0 < n) {A : Set Ω} (hA : MeasurableSet[𝒢] A)
    {X Y R R' : Ω → Matrix (Fin d) (Fin d) ℝ} (hX : Measurable[𝒢] X) (hY : Measurable[𝒢] Y)
    (hbox : ∀ ω ∈ A, X ω ∈ gramBox n ∧ Y ω ∈ gramBox n)
    (hU₁m : Measurable fun ω => R ω - 1)
    (hU₁i : Indep (MeasurableSpace.comap (fun ω => R ω - 1) inferInstance) 𝒢 P)
    (hU₁ : ∀ i j, MemLp (fun ω => (R ω - 1) i j) 2 P) (hm₁ : ∀ i j, ∫ ω, (R ω - 1) i j ∂P = 0)
    (hU₂m : Measurable fun ω => R ω - R' ω)
    (hU₂i : Indep (MeasurableSpace.comap (fun ω => R ω - R' ω) inferInstance) 𝒢 P)
    (hU₂ : ∀ i j, MemLp (fun ω => (R ω - R' ω) i j) 2 P)
    (hm₂ : ∀ i j, ∫ ω, (R ω - R' ω) i j ∂P = 0)
    {p q : ℝ} (hp : energy P (fun ω => R ω - 1) ≤ p) (hq : energy P (fun ω => R ω - R' ω) ≤ q) :
    (∀ i j, MemLp (fun ω => (A.indicator (fun ω =>
        CFC.sqrt (X ω) * R ω * CFC.sqrt (X ω) - CFC.sqrt (Y ω) * R' ω * CFC.sqrt (Y ω)) ω) i j)
        2 P) ∧
    energy P (A.indicator fun ω =>
        CFC.sqrt (X ω) * R ω * CFC.sqrt (X ω) - CFC.sqrt (Y ω) * R' ω * CFC.sqrt (Y ω)) ≤
      (1 + 2 * d * n ^ 2 * p) * energy P (A.indicator fun ω => X ω - Y ω) +
        2 * d ^ 2 * n ^ 2 * q := by
  let 𝓕 : Filtration ℝ≥0 mΩ := ⟨fun _ => 𝒢, monotone_const, fun _ => h𝒢⟩
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hdn : 0 ≤ (d : ℝ) * n := by positivity
  have hBn : 0 ≤ (d : ℝ) * n + n + 1 := by positivity
  set B : ℝ := 2 * ((d : ℝ) * n + n + 1) with hB
  have hB0 : 0 ≤ B := by positivity
  -- the 𝒢-measurable data
  set Ŝ : Ω → Matrix (Fin d) (Fin d) ℝ := A.indicator fun ω => X ω - Y ω with hŜ
  set E1 : Ω → Matrix (Fin d) (Fin d) ℝ := A.indicator fun ω => CFC.sqrt (X ω) - CFC.sqrt (Y ω)
    with hE1
  set Xa : Ω → Matrix (Fin d) (Fin d) ℝ := A.indicator fun ω => CFC.sqrt (X ω) with hXa
  set Ya : Ω → Matrix (Fin d) (Fin d) ℝ := A.indicator fun ω => CFC.sqrt (Y ω) with hYa
  set Z₃ : Ω → Matrix (Fin d) (Fin d) ℝ := A.indicator fun _ => (1 : Matrix (Fin d) (Fin d) ℝ)
    with hZ₃
  have hsX : Measurable[𝒢] fun ω => CFC.sqrt (X ω) := gramSqrt_measurable hX
  have hsY : Measurable[𝒢] fun ω => CFC.sqrt (Y ω) := gramSqrt_measurable hY
  have mŜ : Measurable[𝒢] Ŝ := (hX.sub hY).indicator hA
  have mE1 : Measurable[𝒢] E1 := (hsX.sub hsY).indicator hA
  have mXa : Measurable[𝒢] Xa := hsX.indicator hA
  have mYa : Measurable[𝒢] Ya := hsY.indicator hA
  have mZ₃ : Measurable[𝒢] Z₃ := measurable_const.indicator hA
  have hboxX (ω) (hω : ω ∈ A) : (0 : Matrix (Fin d) (Fin d) ℝ) ≤ X ω :=
    (smul_nonneg (inv_nonneg.2 hn.le) zero_le_one).trans (hbox ω hω).1.1
  have hboxY (ω) (hω : ω ∈ A) : (0 : Matrix (Fin d) (Fin d) ℝ) ≤ Y ω :=
    (smul_nonneg (inv_nonneg.2 hn.le) zero_le_one).trans (hbox ω hω).2.1
  have hsq (ω) (hω : ω ∈ A) : frobNorm (CFC.sqrt (X ω)) ≤ (d : ℝ) * n + 1 :=
    frobNorm_le_of_sq_le (frobNorm_sqrt_le (hbox ω hω).1 hn)
  have hsq' (ω) (hω : ω ∈ A) : frobNorm (CFC.sqrt (Y ω)) ≤ (d : ℝ) * n + 1 :=
    frobNorm_le_of_sq_le (frobNorm_sqrt_le (hbox ω hω).2 hn)
  have bŜ : ∀ ω, frobNorm (Ŝ ω) ≤ B := frobNorm_indicator_le hB0 (fun ω hω =>
    (gramLocal_frobNorm_sub_le _ _).trans (by linarith [(hbox ω hω).1.2, (hbox ω hω).2.2, hB, hdn]))
  have bE1 : ∀ ω, frobNorm (E1 ω) ≤ B := frobNorm_indicator_le hB0 (fun ω hω =>
    (gramLocal_frobNorm_sub_le _ _).trans (by linarith [hsq ω hω, hsq' ω hω, hB, hdn]))
  have bXa : ∀ ω, frobNorm (Xa ω) ≤ B := frobNorm_indicator_le hB0 (fun ω hω => by
    linarith [hsq ω hω, hB, hdn])
  have bYa : ∀ ω, frobNorm (Ya ω) ≤ B := frobNorm_indicator_le hB0 (fun ω hω => by
    linarith [hsq' ω hω, hB, hdn])
  have hS2 := memLp_of_frobNorm_le (P := P) (mŜ.mono h𝒢 le_rfl) bŜ
  have hZ₃2 := memLp_of_frobNorm_le (P := P) (mZ₃.mono h𝒢 le_rfl)
    (B := Real.sqrt d) fun ω => by
      by_cases h : ω ∈ A
      · simp only [hZ₃, Set.indicator_of_mem h, frobNorm_one_eq, le_refl]
      · simp only [hZ₃, Set.indicator_of_notMem h, gramLaw_frobNorm_zero]; positivity
  -- the energy bounds of the three sandwiches
  have hKb₁ : ∀ ω, frobNorm (E1 ω) ^ 2 * frobNorm (Xa ω) ^ 2 ≤ (d * n ^ 2 / 4) * frobNorm (Ŝ ω) ^ 2 := by
    intro ω
    by_cases h : ω ∈ A
    · simp only [hE1, hXa, hŜ, Set.indicator_of_mem h]
      have h1 := gramSqrt_sq_sub_le hn (hbox ω h).1.1 (hbox ω h).2.1
      have h2 := frobNorm_sqrt_le (hbox ω h).1 hn
      calc _ ≤ (n / 4 * frobNorm (X ω - Y ω) ^ 2) * (d * n) :=
            mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
        _ = _ := by ring
    · simp [hE1, hXa, hŜ, Set.indicator_of_notMem h, gramLaw_frobNorm_zero]
  have hKb₂ : ∀ ω, frobNorm (Ya ω) ^ 2 * frobNorm (E1 ω) ^ 2 ≤ (d * n ^ 2 / 4) * frobNorm (Ŝ ω) ^ 2 := by
    intro ω
    by_cases h : ω ∈ A
    · simp only [hE1, hYa, hŜ, Set.indicator_of_mem h]
      have h1 := gramSqrt_sq_sub_le hn (hbox ω h).1.1 (hbox ω h).2.1
      have h2 := frobNorm_sqrt_le (hbox ω h).2 hn
      calc _ ≤ (d * n) * (n / 4 * frobNorm (X ω - Y ω) ^ 2) :=
            mul_le_mul h2 h1 (sq_nonneg _) (by positivity)
        _ = _ := by ring
    · simp [hE1, hYa, hŜ, Set.indicator_of_notMem h, gramLaw_frobNorm_zero]
  have hKb₃ : ∀ ω, frobNorm (Ya ω) ^ 2 * frobNorm (Ya ω) ^ 2 ≤ (d * n ^ 2) * frobNorm (Z₃ ω) ^ 2 := by
    intro ω
    by_cases h : ω ∈ A
    · simp only [hYa, hZ₃, Set.indicator_of_mem h, frobNorm_one_eq]
      have h2 := frobNorm_sqrt_le (hbox ω h).2 hn
      rw [Real.sq_sqrt hd0]
      calc _ ≤ (d * n) * (d * n) := mul_le_mul h2 h2 (sq_nonneg _) (by positivity)
        _ = _ := by ring
    · simp [hYa, hZ₃, Set.indicator_of_notMem h, gramLaw_frobNorm_zero]
  have hkeep (U W : Ω → Matrix (Fin d) (Fin d) ℝ) : (fun ω => (0 : Matrix (Fin d) (Fin d) ℝ) + W ω) = W := by
    ext ω; simp
  have hE0 : energy P (fun _ : Ω => (0 : Matrix (Fin d) (Fin d) ℝ)) = 0 := by
    simp [energy, gramLaw_frobNorm_zero]
  obtain ⟨hW₁, hEW₁⟩ := gramStep_energy_le (P := P) 𝓕 0 (S := fun _ => 0) (U := fun ω => R ω - 1)
    (X := E1) (Y := Xa) (Z := Ŝ) (K := d * n ^ 2 / 4) hU₁m hU₁i measurable_const mE1 mXa mŜ hU₁ hm₁
    (fun _ _ => MemLp.zero) hS2 hKb₁
  obtain ⟨hW₂, hEW₂⟩ := gramStep_energy_le (P := P) 𝓕 0 (S := fun _ => 0) (U := fun ω => R ω - 1)
    (X := Ya) (Y := E1) (Z := Ŝ) (K := d * n ^ 2 / 4) hU₁m hU₁i measurable_const mYa mE1 mŜ hU₁ hm₁
    (fun _ _ => MemLp.zero) hS2 hKb₂
  obtain ⟨hW₃, hEW₃⟩ := gramStep_energy_le (P := P) 𝓕 0 (S := fun _ => 0)
    (U := fun ω => R ω - R' ω) (X := Ya) (Y := Ya) (Z := Z₃) (K := d * n ^ 2) hU₂m hU₂i
    measurable_const mYa mYa mZ₃ hU₂ hm₂ (fun _ _ => MemLp.zero) hZ₃2 hKb₃
  have hW₁' : ∀ i j, MemLp (fun ω => (E1 ω * (R ω - 1) * Xa ω) i j) 2 P := by simpa using hW₁
  have hW₂' : ∀ i j, MemLp (fun ω => (Ya ω * (R ω - 1) * E1 ω) i j) 2 P := by simpa using hW₂
  have hW₃' : ∀ i j, MemLp (fun ω => (Ya ω * (R ω - R' ω) * Ya ω) i j) 2 P := by simpa using hW₃
  have hE₁ : energy P (fun ω => E1 ω * (R ω - 1) * Xa ω) ≤ d * n ^ 2 / 4 * p * energy P Ŝ := by
    have := hEW₁; simp only [zero_add, hE0] at this
    refine this.trans ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (energy_nonneg _))
      (by positivity)
  have hE₂ : energy P (fun ω => Ya ω * (R ω - 1) * E1 ω) ≤ d * n ^ 2 / 4 * p * energy P Ŝ := by
    have := hEW₂; simp only [zero_add, hE0] at this
    refine this.trans ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (energy_nonneg _))
      (by positivity)
  have hZE : energy P Z₃ ≤ d := by
    have : energy P Z₃ ≤ ∫ _ : Ω, (d : ℝ) ∂P := by
      refine integral_mono (integrable_sq_frobNorm hZ₃2) (integrable_const _) fun ω => ?_
      by_cases h : ω ∈ A
      · simp only [hZ₃, Set.indicator_of_mem h, frobNorm_one_eq]
        rw [Real.sq_sqrt hd0]
      · simp [hZ₃, Set.indicator_of_notMem h, gramLaw_frobNorm_zero]
    simpa using this
  have hE₃ : energy P (fun ω => Ya ω * (R ω - R' ω) * Ya ω) ≤ d * n ^ 2 * q * d := by
    have := hEW₃; simp only [zero_add, hE0] at this
    refine this.trans ?_
    have h1 : d * n ^ 2 * energy P (fun ω => R ω - R' ω) * energy P Z₃ ≤ d * n ^ 2 * q * d :=
      mul_le_mul (mul_le_mul_of_nonneg_left hq (by positivity)) hZE (energy_nonneg _)
        (mul_nonneg (by positivity) ((energy_nonneg (P := P) fun ω => R ω - R' ω).trans hq))
    exact h1
  have hor₁ : ∀ i j, ∫ ω, Ŝ ω i j * (E1 ω * (R ω - 1) * Xa ω) i j ∂P = 0 := fun i j =>
    integral_mul_sandwich_eq_zero h𝒢 hU₁i mŜ mE1 mXa hU₁ hm₁ hB0 bŜ bE1 bXa i j
  have hor₂ : ∀ i j, ∫ ω, Ŝ ω i j * (Ya ω * (R ω - 1) * E1 ω) i j ∂P = 0 := fun i j =>
    integral_mul_sandwich_eq_zero h𝒢 hU₁i mŜ mYa mE1 hU₁ hm₁ hB0 bŜ bYa bE1 i j
  have hor₃ : ∀ i j, ∫ ω, Ŝ ω i j * (Ya ω * (R ω - R' ω) * Ya ω) i j ∂P = 0 := fun i j =>
    integral_mul_sandwich_eq_zero h𝒢 hU₂i mŜ mYa mYa hU₂ hm₂ hB0 bŜ bYa bYa i j
  have hW12 : ∀ i j, MemLp (fun ω => (E1 ω * (R ω - 1) * Xa ω + Ya ω * (R ω - 1) * E1 ω) i j) 2 P :=
    fun i j => by simp only [Matrix.add_apply]; exact (hW₁' i j).add (hW₂' i j)
  have hW : ∀ i j, MemLp (fun ω => (E1 ω * (R ω - 1) * Xa ω + Ya ω * (R ω - 1) * E1 ω +
      Ya ω * (R ω - R' ω) * Ya ω) i j) 2 P :=
    fun i j => by simp only [Matrix.add_apply]; exact (hW12 i j).add (hW₃' i j)
  have horth : ∀ i j, ∫ ω, Ŝ ω i j * (E1 ω * (R ω - 1) * Xa ω + Ya ω * (R ω - 1) * E1 ω +
      Ya ω * (R ω - R' ω) * Ya ω) i j ∂P = 0 := by
    intro i j
    simp only [Matrix.add_apply, mul_add]
    have i1 : Integrable (fun ω => Ŝ ω i j * (E1 ω * (R ω - 1) * Xa ω) i j) P :=
      (hS2 i j).integrable_mul (hW₁' i j)
    have i2 : Integrable (fun ω => Ŝ ω i j * (Ya ω * (R ω - 1) * E1 ω) i j) P :=
      (hS2 i j).integrable_mul (hW₂' i j)
    have i3 : Integrable (fun ω => Ŝ ω i j * (Ya ω * (R ω - R' ω) * Ya ω) i j) P :=
      (hS2 i j).integrable_mul (hW₃' i j)
    rw [integral_add (i1.fun_add i2) i3, integral_add i1 i2, hor₁, hor₂, hor₃]
    simp
  have hkey : (A.indicator fun ω =>
        CFC.sqrt (X ω) * R ω * CFC.sqrt (X ω) - CFC.sqrt (Y ω) * R' ω * CFC.sqrt (Y ω)) =
      fun ω => Ŝ ω + (E1 ω * (R ω - 1) * Xa ω + Ya ω * (R ω - 1) * E1 ω +
        Ya ω * (R ω - R' ω) * Ya ω) := by
    funext ω
    by_cases h : ω ∈ A
    · simp only [hŜ, hE1, hXa, hYa, Set.indicator_of_mem h]
      have hid := gramStep_identity (a := CFC.sqrt (X ω)) (b := CFC.sqrt (Y ω)) (R := R ω)
        (R' := R' ω)
      rwa [CFC.sqrt_mul_sqrt_self (X ω) (hboxX ω h), CFC.sqrt_mul_sqrt_self (Y ω) (hboxY ω h)]
        at hid
    · simp [hŜ, hE1, hXa, hYa, Set.indicator_of_notMem h]
  rw [hkey]
  refine ⟨fun i j => (hS2 i j).add (hW i j), ?_⟩
  rw [energy_add_of_orthogonal hS2 hW horth]
  have h12 := energy_add_le hW₁' hW₂'
  have h123 := energy_add_le hW12 hW₃'
  have hf := energy_nonneg (P := P) Ŝ
  nlinarith [hE₁, hE₂, hE₃, h12, h123]

end MatrixChaos
