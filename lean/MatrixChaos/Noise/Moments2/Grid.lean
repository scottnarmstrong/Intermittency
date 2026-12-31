module

public import MatrixChaos.Noise.Moments2.Centering
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import MatrixChaos.Noise.Moments2.Approximation
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Separable.Restart.Chaos
import MatrixChaos.Separable.Var.SpatialL2
import MatrixChaos.Common.Euler.L2.Energy
import Mathlib.MeasureTheory.Integral.Prod

/-! Aligned dyadic sums of spatial pairings converge to the chaos increment. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Matrix
open scoped NNReal ENNReal

namespace MatrixChaos.Noise

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]
  {X Y E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}

/-- The uniform partition of `[s,s+u]`, constant after its last point. -/
@[expose] noncomputable def noiseGridTime (s u : ℝ≥0) (n j : ℕ) : ℝ≥0 :=
  s + ((min j (2 ^ n) : ℕ) : ℝ≥0) * (u / (2 ^ n : ℕ))

theorem monotone_noiseGridTime (s u : ℝ≥0) (n : ℕ) : Monotone (noiseGridTime s u n) :=
  fun _ _ h => add_le_add_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (min_le_min_right _ h))
      (show 0 ≤ u / ((2 ^ n : ℕ) : ℝ≥0) from zero_le)) s

theorem noiseGridTime_end (s u : ℝ≥0) (n : ℕ) : noiseGridTime s u n (2 ^ n) = s + u := by
  simp only [noiseGridTime, min_self]
  rw [mul_div_cancel₀ _ (by positivity : ((2 ^ n : ℕ) : ℝ≥0) ≠ 0)]

theorem noiseGridTime_step (s u : ℝ≥0) {n j : ℕ} (hj : j < 2 ^ n) :
    noiseGridTime s u n (j + 1) = noiseGridTime s u n j + u / (2 ^ n : ℕ) := by
  simp only [noiseGridTime, min_eq_left hj.le, min_eq_left (Nat.succ_le_of_lt hj),
    Nat.cast_succ, add_mul, one_mul, add_assoc]

private theorem noise_frob_sq_le (A B : Matrix (Fin d) (Fin d) ℝ) :
    frob A B ^ 2 ≤ frobNorm A ^ 2 * frobNorm B ^ 2 := by
  simp only [frobNorm_sq_eq_sum_entries, frob_eq_sum_entries]
  simpa only [pow_two, Fintype.sum_prod_type] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : Fin d × Fin d => A p.1 p.2)
      (fun p : Fin d × Fin d => B p.1 p.2)

private theorem measurable_noise_grid_matrix
    {S : Type*} [MeasurableSpace S] {A B C D : S → Matrix (Fin d) (Fin d) ℝ}
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C) (hD : Measurable D) :
    Measurable (fun z => A z - B z - (β • (C z - D z)) * B z) := by
  let : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have hm := (hC.sub hD).const_smul β
  exact (hA.sub hB).sub (Matrix.measurable_iff.2 fun i j => by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_fun_sum _ fun l _ =>
      (hm.eval_matrix (i := i) (j := l)).mul (hB.eval_matrix (i := l) (j := j)))

private theorem noise_frob_measurable
    {S : Type*} [MeasurableSpace S] {A B : S → Matrix (Fin d) (Fin d) ℝ}
    (hA : Measurable A) (hB : Measurable B) : Measurable (fun z => frob (A z) (B z)) := by
  simp only [frob_eq_sum_entries]
  exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
    (hA.eval_matrix (i := i) (j := j)).mul (hB.eval_matrix (i := i) (j := j))

private theorem noise_frob_sub (A B C : Matrix (Fin d) (Fin d) ℝ) :
    frob A (B - C) = frob A B - frob A C := by
  simp only [frob_eq_sum_entries, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

omit [IsProbabilityMeasure P] in
private theorem noise_grid_integral_error {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {Φ : S → Matrix (Fin d) (Fin d) ℝ} {N : ℕ}
    (Z L : ℕ → Ω → S → Matrix (Fin d) (Fin d) ℝ)
    (hE : ∀ j, ∀ᵐ ω ∂P, Integrable (fun x => -frob (Φ x) (Z (j + 1) ω x - Z j ω x - L j ω x)) μ)
    (hL : ∀ j, ∀ᵐ ω ∂P, Integrable (fun x => frob (Φ x) (L j ω x)) μ)
    {A B : Ω → S → Matrix (Fin d) (Fin d) ℝ} (h0 : Z 0 = A) (hN : Z N = B) :
    (fun ω => (∑ j ∈ Finset.range N, ∫ x, frob (Φ x) (L j ω x) ∂μ) -
      ∫ x, frob (Φ x) (B ω x - A ω x) ∂μ) =ᵐ[P]
    fun ω => ∫ x, ∑ j ∈ Finset.range N, -frob (Φ x) (Z (j + 1) ω x - Z j ω x - L j ω x) ∂μ := by
  subst A B
  filter_upwards [ae_all_iff.2 fun j => (hE j).and (hL j)] with ω hω
  let e (j : ℕ) (x : S) := -frob (Φ x) (Z (j + 1) ω x - Z j ω x - L j ω x)
  let l (j : ℕ) (x : S) := frob (Φ x) (L j ω x)
  have he (v : ℕ) (x : S) : (∑ j ∈ Finset.range v, (l j x - e j x)) =
      frob (Φ x) (Z v ω x - Z 0 ω x) := by
    induction v with
    | zero => simp [frob]
    | succ v ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [e, l, noise_frob_sub]
      abel
  change (∑ j ∈ Finset.range N, ∫ x, l j x ∂μ) -
    (∫ x, frob (Φ x) (Z N ω x - Z 0 ω x) ∂μ) = (∫ x, ∑ j ∈ Finset.range N, e j x ∂μ)
  simp_rw [← he N]
  have hh (j : ℕ) : Integrable (fun x => l j x - e j x) μ := (hω j).2.sub (hω j).1
  have he' (j : ℕ) : Integrable (e j) μ := (hω j).1
  rw [integral_finsetSum _ (fun j _ => hh j), integral_finsetSum _ (fun j _ => he' j)]
  have hl (j : ℕ) : Integrable (l j) μ := (hω j).2
  have hdiff (j : ℕ) := integral_sub (hl j) (he' j)
  simp_rw [hdiff, Finset.sum_sub_distrib]
  abel

private theorem condExp_noiseGridPairing_error (hk0 : k₀ 0 = 1)
    (hE : IsJointVersion hX β E)
    (hm : ∀ t x, Measurable fun ω => Y t ω x)
    (he : ∀ t x, (fun ω => Y t ω x) =ᵐ[P] fun ω => X t ω x)
    {s t : ℝ≥0} (hst : s ≤ t) (x : EuclideanSpace ℝ (Fin d)) (M : Matrix (Fin d) (Fin d) ℝ)
    (hR : ∀ i j, MemLp (fun ω => (E t ω x - E s ω x -
      (β • (Y t ω x - Y s ω x)) * E s ω x) i j) 2 P) :
    let ℱ := augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u))
    P[(fun ω => -frob M (E t ω x - E s ω x -
      (β • (Y t ω x - Y s ω x)) * E s ω x)) | ℱ s] =ᵐ[P] 0 := by
  let ℱ := augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u))
  let R (ω : Ω) := E t ω x - E s ω x - (β • (Y t ω x - Y s ω x)) * E s ω x
  change P[(fun ω => -frob M (R ω)) | ℱ s] =ᵐ[P] 0
  let a (p : Fin d × Fin d) (ω : Ω) := -(M p.1 p.2) * R ω p.1 p.2
  have ha : (fun ω => -frob M (R ω)) = ∑ p, a p := by
    funext ω
    simp only [frob_eq_sum_entries, Finset.sum_apply, Fintype.sum_prod_type, a,
      neg_mul, Finset.sum_neg_distrib]
  rw [ha]
  refine (condExp_finsetSum (fun p _ => ((hR p.1 p.2).const_mul _).integrable
    one_le_two) (ℱ s)).trans ?_
  have h (p : Fin d × Fin d) : P[a p | ℱ s] =ᵐ[P] 0 := by
    have hh := condExp_noise_remainder_entry_eq_zero hk0 hE
      hm he hst x p.1 p.2
    have hh' := condExp_smul (μ := P) (-(M p.1 p.2)) (fun ω => R ω p.1 p.2) (ℱ s)
    exact hh'.trans (hh.mono fun ω hω => by
      change -(M p.1 p.2) * P[(fun ω => R ω p.1 p.2) | ℱ s] ω = 0
      rw [show P[(fun ω => R ω p.1 p.2) | ℱ s] ω = 0 from hω, mul_zero])
  filter_upwards [ae_all_iff.2 h] with ω hω
  simp only [Finset.sum_apply, hω, Pi.zero_apply, Finset.sum_const_zero]

private theorem stronglyMeasurable_noiseGridPairing_error (hk0 : k₀ 0 = 1)
    (hE : IsJointVersion hX β E)
    (hm : ∀ t x, Measurable fun ω => Y t ω x)
    (he : ∀ t x, (fun ω => Y t ω x) =ᵐ[P] fun ω => X t ω x)
    {s t : ℝ≥0} (hst : s ≤ t) (x : EuclideanSpace ℝ (Fin d)) (M : Matrix (Fin d) (Fin d) ℝ) :
    let ℱ := augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u))
    StronglyMeasurable[ℱ t] (fun ω => -frob M
      (E t ω x - E s ω x - (β • (Y t ω x - Y s ω x)) * E s ω x)) := by
  let ℱ := augmentedFiltration P X (fun r => Measurable.of_eval (hX.measurable r))
  have : PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have h₁ := (Separable.stronglyMeasurable_sepChaos_filtration hX hk0 β hE t x).measurable
  have h₂ := (Separable.stronglyMeasurable_sepChaos_filtration hX hk0 β hE s x).measurable
  have hY₁ := measurable_noise_version_past (hX := hX) (s := t) hm he le_rfl x
  have hY₂ := measurable_noise_version_past (hX := hX) hm he hst x
  have h := @measurable_noise_grid_matrix d β Ω (ℱ t) _ _ _ _
    h₁ (h₂.mono (ℱ.mono hst) le_rfl) hY₁ hY₂
  exact (@noise_frob_measurable d Ω (ℱ t) _ _ measurable_const h).neg.stronglyMeasurable

omit [IsProbabilityMeasure P] in
private theorem integral_sq_noise_grid_error_le {M : Matrix (Fin d) (Fin d) ℝ} {F : ℝ}
    (hF : frobNorm M ≤ F) {R : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hR : ∀ i j, MemLp (fun ω => R ω i j) 2 P)
    (he : MemLp (fun ω => -frob M (R ω)) 2 P) :
    (∫ ω, (-frob M (R ω)) ^ 2 ∂P) ≤ F ^ 2 * ∫ ω, frobNorm (R ω) ^ 2 ∂P := by
  rw [← integral_const_mul]
  refine integral_mono he.integrable_sq ((EulerL2.integrable_sq_frobNorm hR).const_mul _) fun ω => ?_
  rw [neg_sq]
  exact (noise_frob_sq_le _ _).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (frobNorm_nonneg _) hF _) (sq_nonneg _))

/-- The spatially integrated linearized increments on the aligned grid converge
in measure to the pairing of the exact chaos increment. -/
theorem tendstoInMeasure_noiseGridPairing
    (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2) (hk0 : k₀ 0 = 1)
    (hE : IsJointVersion hX β E)
    (hm : ∀ t, Measurable (Function.uncurry (Y t)))
    (he : ∀ t x, (fun ω => Y t ω x) =ᵐ[P] fun ω => X t ω x)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {Φ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hΦm : Measurable Φ) {F : ℝ} (hΦ : ∀ x, frobNorm (Φ x) ≤ F)
    (s u : ℝ≥0)
    (hlin : ∀ n j, ∀ᵐ ω ∂P, Integrable (fun x =>
      frob (Φ x) ((β • (Y (noiseGridTime s u n (j + 1)) ω x -
        Y (noiseGridTime s u n j) ω x)) * E (noiseGridTime s u n j) ω x)) μ) :
    TendstoInMeasure P (fun n ω => ∑ j ∈ Finset.range (2 ^ n), ∫ x,
      frob (Φ x) ((β • (Y (noiseGridTime s u n (j + 1)) ω x -
        Y (noiseGridTime s u n j) ω x)) * E (noiseGridTime s u n j) ω x) ∂μ) atTop
      (fun ω => ∫ x, frob (Φ x) (E (s + u) ω x - E s ω x) ∂μ) := by
  let S := EuclideanSpace ℝ (Fin d)
  let t := noiseGridTime s u
  let ℱ := augmentedFiltration P X (fun r => Measurable.of_eval (hX.measurable r))
  let G (n : ℕ) : Filtration ℕ mΩ :=
    ⟨fun j => ℱ (t n j), fun _ _ h => ℱ.mono (monotone_noiseGridTime s u n h), fun j => ℱ.le _⟩
  let L (n j : ℕ) (ω : Ω) (x : S) :=
    (β • (Y (t n (j + 1)) ω x - Y (t n j) ω x)) * E (t n j) ω x
  let R (n j : ℕ) (ω : Ω) (x : S) := E (t n (j + 1)) ω x - E (t n j) ω x - L n j ω x
  let e (n j : ℕ) (ω : Ω) (x : S) := -frob (Φ x) (R n j ω x)
  let δ (n : ℕ) : ℝ≥0 := u / (2 ^ n : ℕ)
  obtain ⟨C, hC, hR⟩ := exists_integral_sq_noiseEuler_remainder_le hd hS hΩ hk0 hE he (s + u)
  have th (n j : ℕ) : t n j ≤ t n (j + 1) := monotone_noiseGridTime s u n (Nat.le_succ j)
  have tb (n j : ℕ) : t n j ≤ s + u := by
    rw [← noiseGridTime_end s u n]
    have H := monotone_noiseGridTime s u n (min_le_right j (2 ^ n))
    simpa only [t, noiseGridTime, min_assoc, min_self] using H
  have hRM (n j : ℕ) (x : S) :
      (∀ i k, MemLp (fun ω => R n j ω x i k) 2 P) ∧
        (∫ ω, frobNorm (R n j ω x) ^ 2 ∂P) ≤ C * (δ n : ℝ) ^ 2 := by
    by_cases hj : j < 2 ^ n
    · have hstep : t n (j + 1) = t n j + δ n := noiseGridTime_step s u hj
      simpa only [R, L, hstep] using hR (hstep ▸ tb n (j + 1)) x
    · have heq : t n (j + 1) = t n j := by
        simp only [t, noiseGridTime, min_eq_right (not_lt.mp hj),
          min_eq_right ((not_lt.mp hj).trans (Nat.le_succ j))]
      simp [R, L, heq, frobNorm, frob, mul_nonneg hC (sq_nonneg (δ n : ℝ))]
  have hme (n j : ℕ) : Measurable (Function.uncurry (e n j)) :=
    (noise_frob_measurable (hΦm.comp measurable_snd)
      (measurable_noise_grid_matrix (hE.1 _) (hE.1 _) (hm _) (hm _))).neg
  have had (n j : ℕ) (x : S) : StronglyMeasurable[G n (j + 1)] (fun ω => e n j ω x) :=
    stronglyMeasurable_noiseGridPairing_error hk0 hE
      (fun r z => (hm r).comp measurable_prodMk_right) he (th n j) x (Φ x)
  have hl (n j : ℕ) (x : S) : MemLp (fun ω => e n j ω x) 2 P := by
    simp only [e, frob_eq_sum_entries]
    exact (memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun k _ =>
      ((hRM n j x).1 i k).const_mul (Φ x i k)).neg
  have hc (n j : ℕ) (x : S) : P[(fun ω => e n j ω x) | G n j] =ᵐ[P] 0 :=
    condExp_noiseGridPairing_error hk0 hE (fun r z => (hm r).comp measurable_prodMk_right)
      he (th n j) x (Φ x) (hRM n j x).1
  have hsq (n j : ℕ) (x : S) : (∫ ω, e n j ω x ^ 2 ∂P) ≤ F ^ 2 * C * (δ n : ℝ) ^ 2 :=
    (integral_sq_noise_grid_error_le (hΦ x) (hRM n j x).1 (hl n j x)).trans
      ((mul_le_mul_of_nonneg_left (hRM n j x).2 (sq_nonneg _)).trans_eq (mul_assoc _ _ _).symm)
  have hsI (n j : ℕ) : ∀ᵐ ω ∂P, Integrable (fun x => e n j ω x) μ := by
    have H : MemLp (Function.uncurry (e n j)) 2 (P.prod μ) :=
      Separable.memLp_two_prod_of_integral_sq_le (μ := μ) (hme n j) (hl n j) (hsq n j)
    exact (H.integrable one_le_two).prod_right_ae
  have hlim : Tendsto (fun n : ℕ => F ^ 2 * C * (u : ℝ) ^ 2 / (2 ^ n : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      Tendsto.const_mul (F ^ 2 * C * (u : ℝ) ^ 2)
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)))
  have hB (n : ℕ) (x : S) :
      (∑ j ∈ Finset.range (2 ^ n), ∫ ω, e n j ω x ^ 2 ∂P) ≤
        F ^ 2 * C * (u : ℝ) ^ 2 / (2 ^ n : ℝ) := by
    refine (Finset.sum_le_sum fun j _ => hsq n j x).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, δ, NNReal.coe_div,
      Nat.cast_pow, Nat.cast_ofNat]
    field_simp
    norm_cast
    ring
  let U (n : ℕ) (ω : Ω) := ∑ j ∈ Finset.range (2 ^ n), ∫ x, frob (Φ x) (L n j ω x) ∂μ
  let J (ω : Ω) := ∫ x, frob (Φ x) (E (s + u) ω x - E s ω x) ∂μ
  have herror (n : ℕ) : (fun ω => U n ω - J ω) =ᵐ[P]
      fun ω => ∫ x, ∑ j ∈ Finset.range (2 ^ n), e n j ω x ∂μ :=
    noise_grid_integral_error (Φ := Φ) (μ := μ) (N := 2 ^ n)
      (fun j ω x => E (t n j) ω x) (L n) (hsI n) (hlin n)
      (by simp [t, noiseGridTime]) (by simp only [t, noiseGridTime_end])
  exact tendstoInMeasure_integral_of_grid_errors (μ := μ) (fun n => 2 ^ n) G e U J
    hme had hl hc herror hB hlim

end MatrixChaos.Noise
