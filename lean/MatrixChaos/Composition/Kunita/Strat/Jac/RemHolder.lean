module

public import MatrixChaos.Composition.Kunita.Strat.Jac.Field
import MatrixChaos.Composition.BackInv.Step.Jets
import Mathlib.Analysis.Normed.Operator.NormedSpace
import MatrixChaos.Composition.Inverse.Sup
import MatrixChaos.Composition.Moments.Steps

/-! # The supremum of the Hessian increment of a flow driver around an adapted point

For an increment `f = V_{u'} - V_u` of a flow driver and an `𝓕 u`-measurable point `Y`, the random
field `y ↦ f''(Y + y) - f''(Y)` has, on a ball of radius `r`, a supremum with moment of order
`d + 4` bounded by `C (u' - u)^{(d+4)/2} r^{d+4}`: freeze at `Y` with `IsFlowDriver.enorm_field_bound`
and apply the Kolmogorov supremum bound (`compFlow_lintegral_sup_pow_le`, `L = 0`, `b = p = d + 4`)
(`sections/01-statements.tex:243-245`; `sections/07-pf-composition.tex:3`).
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace MatrixChaos

universe u

variable {d : ℕ} {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : ℝ≥0 → MeasurableSpace Ω} {s₀ Λ : ℝ≥0}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

private theorem rem_measurable_sub {m : MeasurableSpace Ω} {G : Type*} [NormedAddCommGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] {f g : Ω → G}
    (hf : Measurable f) (hg : Measurable g) : Measurable (f - g) :=
  hf.sub hg

/-- `‖a - a‖ₑ = 0` in the space of continuous bilinear maps (the generic lemmas do not unify). -/
private theorem rem_enorm_sub_self (d : ℕ)
    (a : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    ‖a - a‖ₑ = 0 := by
  have h : ‖a - a‖ = 0 := by
    rw [show a - a = 0 by abel]
    exact norm_zero (E := EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d))
  rw [← ofReal_norm, h]; simp

private theorem rem_continuous_shift_sub {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    {H : F → G} (hH : Continuous H) (c : F) : Continuous fun x => H (x + c) - H x :=
  (hH.comp (continuous_id.add_const c)).sub hH

/-- The Kolmogorov supremum bound for the shifted field `y ↦ H(Y + y) - H(Y)`, in a general target. -/
private theorem rem_sup_generic {G : Type*} [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] {p : ℕ} (hdp : d < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H : Ω → EuclideanSpace ℝ (Fin d) → G} {Y : Ω → EuclideanSpace ℝ (Fin d)}
      {M r : ℝ}, 0 < r → 0 ≤ M → (∀ x, StronglyMeasurable fun ω => H ω x) →
      (∀ ω, Continuous (H ω)) → Measurable Y →
      (∀ y z, ∫⁻ ω, ‖H ω (Y ω + y) - H ω (Y ω + z)‖ₑ ^ p ∂P ≤ ENNReal.ofReal (M * ‖y - z‖ ^ p)) →
      Measurable (fun ω => ⨆ y : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
        ‖H ω (Y ω + y) - H ω (Y ω)‖ₑ) ∧
      ∫⁻ ω, (⨆ y : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
        ‖H ω (Y ω + y) - H ω (Y ω)‖ₑ) ^ p ∂P ≤ ENNReal.ofReal (C * M * r ^ p) := by
  obtain ⟨C₀, hC₀, hK⟩ := compFlow_lintegral_sup_pow_le (d := d) (G := G) (p := p) (b := p)
    (by omega) hdp
  refine ⟨C₀, hC₀, fun {H Y M r} hr hM hHm hHc hY hinc => ?_⟩
  have hAm : ∀ y : EuclideanSpace ℝ (Fin d), Measurable fun ω => H ω (Y ω + y) - H ω (Y ω) :=
    fun y => (flowDriver_measurable_eval H hHc hHm (hY.add_const y)).sub
      (flowDriver_measurable_eval H hHc hHm hY)
  have hAc : ∀ ω, Continuous fun y : EuclideanSpace ℝ (Fin d) => H ω (Y ω + y) - H ω (Y ω) :=
    fun ω => ((hHc ω).comp (continuous_const.add continuous_id)).sub continuous_const
  have hK' := hK P (fun y ω => H ω (Y ω + y) - H ω (Y ω)) 0 (r := r) (M := M) (L := 0) hr hM le_rfl
    hAm hAc (by simp [show p ≠ 0 by omega]) (fun y z _ _ => by simpa using hinc y z)
  refine ⟨?_, ?_⟩
  · exact compFlow_measurable_iSup (A := fun (y : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) ω =>
      ‖H ω (Y ω + y) - H ω (Y ω)‖ₑ) (fun y => (hAm y).enorm)
      (fun ω => ((hAc ω).comp continuous_subtype_val).enorm)
  · refine le_of_eq_of_le (lintegral_congr fun ω => ENNReal.iSup_pow_of_ne_zero (by omega) _) ?_
    simpa [mul_assoc] using hK'


/-- **The supremum of the Hessian increment around an adapted point.** -/
theorem IsFlowDriver.exists_lintegral_sup_hessian_le (h : IsFlowDriver P 𝓕 s₀ Λ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u u' : ℝ≥0}, s₀ ≤ u → u ≤ u' → u' ≤ Λ →
      ∀ {Y : Ω → EuclideanSpace ℝ (Fin d)}, Measurable[𝓕 u] Y → ∀ {r : ℝ}, 0 < r →
      Measurable (fun ω => ⨆ y : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
        ‖fderiv ℝ (fderiv ℝ fun z => V u' ω z - V u ω z) (Y ω + y) -
          fderiv ℝ (fderiv ℝ fun z => V u' ω z - V u ω z) (Y ω)‖ₑ) ∧
      ∫⁻ ω, (⨆ y : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
        ‖fderiv ℝ (fderiv ℝ fun z => V u' ω z - V u ω z) (Y ω + y) -
          fderiv ℝ (fderiv ℝ fun z => V u' ω z - V u ω z) (Y ω)‖ₑ) ^ (d + 4) ∂P ≤
        ENNReal.ofReal (C * ((u' - u : ℝ≥0) : ℝ) ^ (((d + 4 : ℕ) : ℝ) / 2) * r ^ (d + 4)) := by
  obtain ⟨C₀, hC₀, hK⟩ := rem_sup_generic (P := P) (d := d) (G := EuclideanSpace ℝ (Fin d) →L[ℝ]
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (p := d + 4) (by omega)
  obtain ⟨c, hc, hder⟩ := h.exists_lintegral_derivs_le (d + 4)
  refine ⟨C₀ * c, mul_nonneg hC₀ hc, fun {u u'} hu huu' hu' {Y} hY {r} hr => ?_⟩
  have hf3 : ∀ ω, ContDiff ℝ 3 fun z => V u' ω z - V u ω z := h.contDiff_increment u u'
  have hHn := fun ω => ((hf3 ω).fderiv_right (m := 2) (by norm_num)).continuous_fderiv (by norm_num)
  have hM0 : 0 ≤ c * ((u' - u : ℝ≥0) : ℝ) ^ (((d + 4 : ℕ) : ℝ) / 2) := by positivity
  have hjm : ∀ x, Measurable fun ω => fderiv ℝ (fderiv ℝ fun z => V u' ω z - V u ω z) x := fun x =>
    (h.jets_measurable u u' x).2.2.mono (iSup_le fun x =>
      ((h.measurable u' x).sub (h.measurable u x)).comap_le) le_rfl
  have hinc : ∀ y z : EuclideanSpace ℝ (Fin d), ∫⁻ ω, ‖fderiv ℝ (fderiv ℝ fun w => V u' ω w - V u ω w)
        (Y ω + y) - fderiv ℝ (fderiv ℝ fun w => V u' ω w - V u ω w) (Y ω + z)‖ₑ ^ (d + 4) ∂P ≤
      ENNReal.ofReal (c * ((u' - u : ℝ≥0) : ℝ) ^ (((d + 4 : ℕ) : ℝ) / 2) * ‖y - z‖ ^ (d + 4)) :=
    fun y z => by
    have hb := h.enorm_field_bound hu huu' hu' (m := d + 4) (F := EuclideanSpace ℝ (Fin d))
      (G := EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (A := fun ω x => fderiv ℝ (fderiv ℝ fun w => V u' ω w - V u ω w) (x + (y - z)) -
        fderiv ℝ (fderiv ℝ fun w => V u' ω w - V u ω w) x)
      (w := fun _ => ENNReal.ofReal (c * ((u' - u : ℝ≥0) : ℝ) ^ (((d + 4 : ℕ) : ℝ) / 2) *
        ‖y - z‖ ^ (d + 4)))
      (fun x => rem_measurable_sub (h.jets_measurable u u' (x + (y - z))).2.2 (h.jets_measurable u u' x).2.2)
      (fun ω => rem_continuous_shift_sub (hHn ω) (y - z))
      (fun x => by
        have := (hder u u' hu huu' hu' (x + (y - z)) x).2.2.2.2
        rwa [add_sub_cancel_left] at this)
      (Y := fun ω => Y ω + z) (hY.add_const z)
    have h1 := hb.2 (fun _ => 1) measurable_const
    simp only [one_mul, lintegral_const, measure_univ, mul_one] at h1
    refine le_of_eq_of_le (lintegral_congr fun ω => ?_) h1
    congr 3
    rw [show Y ω + z + (y - z) = Y ω + y by abel]
  have := hK (H := fun ω x => fderiv ℝ (fderiv ℝ fun w => V u' ω w - V u ω w) x) (Y := Y) hr hM0
    (fun x => (hjm x).stronglyMeasurable) (fun ω => ((hf3 ω).fderiv_right (m := 2)
      (by norm_num)).continuous_fderiv (by norm_num)) (hY.mono (h.le u) le_rfl) hinc
  simpa [mul_assoc] using this

/-- The `ℤ`-indexed geometric series. -/
private theorem rem_tsum_int_le {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2) :
    ∑' n : ℤ, ENNReal.ofReal (a ^ n.natAbs) ≤ ENNReal.ofReal 4 := by
  have hinj : Function.Injective fun n : ℤ => (n.natAbs, decide (n < 0)) := by
    intro m n hmn
    simp only [Prod.mk.injEq, decide_eq_decide] at hmn
    omega
  have hg : ∑' m : ℕ, ENNReal.ofReal (a ^ m) ≤ ENNReal.ofReal 2 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => pow_nonneg ha0 m)
      (summable_geometric_of_lt_one ha0 (by linarith)), tsum_geometric_of_lt_one ha0 (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  calc ∑' n : ℤ, ENNReal.ofReal (a ^ n.natAbs)
      ≤ ∑' p : ℕ × Bool, ENNReal.ofReal (a ^ p.1) :=
        ENNReal.tsum_comp_le_tsum_of_injective hinj (fun p : ℕ × Bool => ENNReal.ofReal (a ^ p.1))
    _ = 2 * ∑' m : ℕ, ENNReal.ofReal (a ^ m) := by
        rw [ENNReal.tsum_prod (f := fun m _ => ENNReal.ofReal (a ^ m)), ← ENNReal.tsum_mul_left]
        refine tsum_congr fun m => ?_
        rw [tsum_fintype, Fintype.sum_bool, two_mul]
    _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal 2 := by
        gcongr
        exact (ENNReal.ofReal_ofNat 2).symm.le
    _ = ENNReal.ofReal 4 := by
        rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num

/-- The scale weight: `κ(n)² = 16ⁿ 4^{|n|} ≤ 16 t + 4096 t³` for `4^{n-2} < t`. -/
private theorem rem_kappa_sq_le (n : ℤ) {t : ℝ} (ht : (4 : ℝ) ^ (n - 2) < t) :
    ((4 : ℝ) ^ n * 2 ^ n.natAbs) ^ 2 ≤ 16 * t + 4096 * t ^ 3 := by
  have h4 : (4 : ℝ) ^ n < 16 * t := by
    have : (4 : ℝ) ^ n = 16 * 4 ^ (n - 2) := by
      rw [zpow_sub₀ (by norm_num), zpow_two]; field_simp; norm_num
    rw [this]; linarith
  have ht0 : 0 < t := lt_of_le_of_lt (by positivity) ht
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simp only [Int.natAbs_natCast, zpow_natCast] at h4 ⊢
    have h3 : ((4 : ℝ) ^ m) ^ 3 ≤ (16 * t) ^ 3 := pow_le_pow_left₀ (by positivity) h4.le 3
    have h2 : ((2 : ℝ) ^ m) ^ 2 = 4 ^ m := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have : ((4 : ℝ) ^ m * 2 ^ m) ^ 2 = ((4 : ℝ) ^ m) ^ 3 := by
      rw [mul_pow, h2]; ring
    rw [this]; nlinarith [pow_pos ht0 3]
  · simp only [Int.natAbs_neg, Int.natAbs_natCast, zpow_neg, zpow_natCast] at h4 ⊢
    have h2 : ((2 : ℝ) ^ m) ^ 2 = 4 ^ m := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have : (((4 : ℝ) ^ m)⁻¹ * 2 ^ m) ^ 2 = ((4 : ℝ) ^ m)⁻¹ := by
      rw [mul_pow, h2]; field_simp
    rw [this]; nlinarith [pow_pos ht0 3]

/-- The pointwise Hölder-type bound from the scale `n` containing `‖y‖`. -/
private theorem rem_scale_bound {S : ℤ → ℝ≥0∞} {Φ A : ℝ≥0∞} {t : ℝ} {n : ℤ}
    (hΦ : ENNReal.ofReal (((4 : ℝ) ^ n * 2 ^ n.natAbs)⁻¹) * S n ≤ Φ) (hA : A ≤ S n)
    (ht : (4 : ℝ) ^ (n - 2) < t) :
    A ^ 2 ≤ Φ ^ 2 * ENNReal.ofReal (16 * t + 4096 * t ^ 3) := by
  have hκ : 0 < (4 : ℝ) ^ n * 2 ^ n.natAbs := by positivity
  have h1 : A ≤ Φ * ENNReal.ofReal ((4 : ℝ) ^ n * 2 ^ n.natAbs) := by
    calc A ≤ S n := hA
      _ = ENNReal.ofReal (((4 : ℝ) ^ n * 2 ^ n.natAbs)⁻¹) * S n *
          ENNReal.ofReal ((4 : ℝ) ^ n * 2 ^ n.natAbs) := by
        rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hκ.ne',
          ENNReal.ofReal_one, one_mul]
      _ ≤ _ := by gcongr
  calc A ^ 2 ≤ (Φ * ENNReal.ofReal ((4 : ℝ) ^ n * 2 ^ n.natAbs)) ^ 2 := by gcongr
    _ = Φ ^ 2 * ENNReal.ofReal (((4 : ℝ) ^ n * 2 ^ n.natAbs) ^ 2) := by
        rw [mul_pow, ENNReal.ofReal_pow hκ.le]
    _ ≤ _ := by gcongr; exact rem_kappa_sq_le n ht

omit [IsProbabilityMeasure P] in
/-- The weighted supremum over the scales `4ⁿ`, `n ∈ ℤ`, of fields with moments `K (4ⁿ)^p`. -/
private theorem rem_phi_exists {p : ℕ} (hp : 1 ≤ p) {S : ℤ → Ω → ℝ≥0∞} {K : ℝ} (hK : 0 ≤ K)
    (hS : ∀ n, Measurable (S n))
    (hmom : ∀ n, ∫⁻ ω, S n ω ^ p ∂P ≤ ENNReal.ofReal (K * ((4 : ℝ) ^ n) ^ p)) :
    ∃ Φ : Ω → ℝ≥0∞, Measurable Φ ∧ ∫⁻ ω, Φ ω ^ p ∂P ≤ ENNReal.ofReal (4 * K) ∧
      ∀ n ω, ENNReal.ofReal (((4 : ℝ) ^ n * 2 ^ n.natAbs)⁻¹) * S n ω ≤ Φ ω := by
  set Φ : Ω → ℝ≥0∞ := fun ω => ⨆ n : ℤ, ENNReal.ofReal (((4 : ℝ) ^ n * 2 ^ n.natAbs)⁻¹) * S n ω
    with hΦ
  have hle : ∀ n ω, ENNReal.ofReal (((4 : ℝ) ^ n * 2 ^ n.natAbs)⁻¹) * S n ω ≤ Φ ω := fun n ω =>
    le_iSup (fun n : ℤ => ENNReal.ofReal (((4 : ℝ) ^ n * 2 ^ n.natAbs)⁻¹) * S n ω) n
  refine ⟨Φ, Measurable.iSup fun n => (hS n).const_mul _, ?_, hle⟩
  have hpt : ∀ ω, Φ ω ^ p ≤ ∑' n : ℤ, ENNReal.ofReal
      ((((4 : ℝ) ^ n * 2 ^ n.natAbs)⁻¹) ^ p) * S n ω ^ p := fun ω => by
    rw [hΦ, ENNReal.iSup_pow_of_ne_zero (by omega)]
    refine iSup_le fun n => ?_
    rw [mul_pow, ← ENNReal.ofReal_pow (by positivity)]
    exact ENNReal.le_tsum (f := fun n : ℤ => ENNReal.ofReal
      ((((4 : ℝ) ^ n * 2 ^ n.natAbs)⁻¹) ^ p) * S n ω ^ p) n
  have hterm : ∀ n : ℤ, ∫⁻ ω, ENNReal.ofReal ((((4 : ℝ) ^ n * 2 ^ n.natAbs)⁻¹) ^ p) *
      S n ω ^ p ∂P ≤ ENNReal.ofReal (K * (((1 : ℝ) / 2) ^ p) ^ n.natAbs) := fun n => by
    rw [lintegral_const_mul _ ((hS n).pow_const _)]
    refine (mul_le_mul' le_rfl (hmom n)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have h1 : ((4 : ℝ) ^ n * 2 ^ n.natAbs)⁻¹ * (4 : ℝ) ^ n = ((1 : ℝ) / 2) ^ n.natAbs := by
      have : (4 : ℝ) ^ n ≠ 0 := by positivity
      field_simp
      rw [← mul_pow]; norm_num
    calc _ = K * (((4 : ℝ) ^ n * 2 ^ n.natAbs)⁻¹ * (4 : ℝ) ^ n) ^ p := by
          rw [mul_pow]; ring
      _ = _ := by rw [h1, ← pow_mul, ← pow_mul, mul_comm (n.natAbs)]
  have ha : ((1 : ℝ) / 2) ^ p ≤ 1 / 2 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hp).trans (by norm_num)
  calc ∫⁻ ω, Φ ω ^ p ∂P ≤ ∫⁻ ω, ∑' n : ℤ, ENNReal.ofReal
        ((((4 : ℝ) ^ n * 2 ^ n.natAbs)⁻¹) ^ p) * S n ω ^ p ∂P := lintegral_mono hpt
    _ = ∑' n : ℤ, ∫⁻ ω, ENNReal.ofReal ((((4 : ℝ) ^ n * 2 ^ n.natAbs)⁻¹) ^ p) *
        S n ω ^ p ∂P := lintegral_tsum fun n => (((hS n).pow_const _).const_mul _).aemeasurable
    _ ≤ ∑' n : ℤ, ENNReal.ofReal K * ENNReal.ofReal ((((1 : ℝ) / 2) ^ p) ^ n.natAbs) :=
      ENNReal.tsum_le_tsum fun n => (hterm n).trans (ENNReal.ofReal_mul hK).le
    _ = ENNReal.ofReal K * ∑' n : ℤ, ENNReal.ofReal ((((1 : ℝ) / 2) ^ p) ^ n.natAbs) :=
      ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal K * ENNReal.ofReal 4 :=
      mul_le_mul' le_rfl (rem_tsum_int_le (by positivity) ha)
    _ = _ := by rw [← ENNReal.ofReal_mul hK]; congr 1; ring

/-- **A random Hölder-type constant of the Hessian around an adapted point.** There is `Φ` with
`E Φ^{d+4} ≲ (u' - u)^{(d+4)/2}` and `‖f''(Y + y) - f''(Y)‖² ≤ Φ² (16 ‖y‖ + 4096 ‖y‖³)`, for all `y`
at once (Hölder-`1/2` at small scales, growth `‖y‖^{3/2}` at large ones). -/
theorem IsFlowDriver.exists_hessian_holder (h : IsFlowDriver P 𝓕 s₀ Λ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u u' : ℝ≥0}, s₀ ≤ u → u ≤ u' → u' ≤ Λ →
      ∀ {Y : Ω → EuclideanSpace ℝ (Fin d)}, Measurable[𝓕 u] Y → ∃ Φ : Ω → ℝ≥0∞, Measurable Φ ∧
      ∫⁻ ω, Φ ω ^ (d + 4) ∂P ≤ ENNReal.ofReal (C * ((u' - u : ℝ≥0) : ℝ) ^ (((d + 4 : ℕ) : ℝ) / 2)) ∧
      ∀ (ω : Ω) (y : EuclideanSpace ℝ (Fin d)),
        ‖fderiv ℝ (fderiv ℝ fun z => V u' ω z - V u ω z) (Y ω + y) -
          fderiv ℝ (fderiv ℝ fun z => V u' ω z - V u ω z) (Y ω)‖ₑ ^ 2 ≤
        Φ ω ^ 2 * ENNReal.ofReal (16 * ‖y‖ + 4096 * ‖y‖ ^ 3) := by
  obtain ⟨C, hC, hS⟩ := h.exists_lintegral_sup_hessian_le
  refine ⟨4 * C, by positivity, fun {u u'} hu huu' hu' {Y} hY => ?_⟩
  obtain ⟨Φ, hΦm, hΦ, hle⟩ := rem_phi_exists (P := P) (p := d + 4) (by omega) (K := C * ((u' - u : ℝ≥0) : ℝ) ^
    (((d + 4 : ℕ) : ℝ) / 2)) (by positivity)
    (S := fun n ω => ⨆ y : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((4 : ℝ) ^ n),
      ‖fderiv ℝ (fderiv ℝ fun z => V u' ω z - V u ω z) (Y ω + y) -
        fderiv ℝ (fderiv ℝ fun z => V u' ω z - V u ω z) (Y ω)‖ₑ)
    (fun n => (hS hu huu' hu' hY (zpow_pos (by norm_num) n)).1)
    (fun n => (hS hu huu' hu' hY (zpow_pos (by norm_num) n)).2)
  refine ⟨Φ, hΦm, by rw [mul_assoc]; exact hΦ, fun ω y => ?_⟩
  by_cases hy : y = 0
  · have e : fderiv ℝ (fderiv ℝ fun z => V u' ω z - V u ω z) (Y ω + y) =
        fderiv ℝ (fderiv ℝ fun z => V u' ω z - V u ω z) (Y ω) := by rw [hy, add_zero]
    rw [e, rem_enorm_sub_self, zero_pow two_ne_zero]
    exact zero_le
  · have ht0 : 0 < ‖y‖ := norm_pos_iff.2 hy
    obtain ⟨m, hm1, hm2⟩ := exists_mem_Ioc_zpow ht0 (by norm_num : (1 : ℝ) < 4)
    have hlt : ‖y‖ < (4 : ℝ) ^ (m + 2) :=
      hm2.trans_lt (zpow_lt_zpow_right₀ (by norm_num) (by omega))
    refine rem_scale_bound (S := fun n => ⨆ y : Metric.ball (0 : EuclideanSpace ℝ (Fin d))
      ((4 : ℝ) ^ n), ‖fderiv ℝ (fderiv ℝ fun z => V u' ω z - V u ω z) (Y ω + y) -
        fderiv ℝ (fderiv ℝ fun z => V u' ω z - V u ω z) (Y ω)‖ₑ) (n := m + 2) (hle (m + 2) ω) ?_
      (by simpa using hm1)
    exact le_iSup (fun y : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((4 : ℝ) ^ (m + 2)) =>
      ‖fderiv ℝ (fderiv ℝ fun z => V u' ω z - V u ω z) (Y ω + y) -
        fderiv ℝ (fderiv ℝ fun z => V u' ω z - V u ω z) (Y ω)‖ₑ) ⟨y, by simpa using hlt⟩

end MatrixChaos
