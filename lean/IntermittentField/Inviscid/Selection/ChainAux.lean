module

public import IntermittentField.Inviscid.Selection.L1
public import IntermittentField.Inviscid.Selection.Linf
public import IntermittentField.Inviscid.Selection.Moment
public import IntermittentField.Inviscid.Derivative.Moment

/-!
# The dyadic chain bound (e.inv.chain) (07:106–109, Step 5): helpers

The scalar optimisation in the radius, one increment of the chain, the grid `t_i`, the first moment of the largest
increment of a level, Hölder's inequality and the exponent bookkeeping; the chain bound itself is in `Chain.lean`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 DivergenceFormProcess.Form
open scoped ENNReal

namespace IntermittentField

/-- The optimisation in the radius of (e.inv.interpolation): `‖w‖_∞ ≤ 2c a^{q} Y^{1-q}`, `q = 1/(2d+1)`. -/
theorem ivselA_scalar {d : ℕ} (hd : 0 < d) {M a Y c : ℝ} (ha : 0 ≤ a) (hY : 0 < Y)
    (hc : 1 ≤ c) (hMY : M ≤ Y)
    (h : ∀ r : ℝ, 0 < r → r ≤ 1 → M ≤ c * ((r ^ d)⁻¹ * a + r ^ (1 / 2 : ℝ) * Y)) :
    M ≤ 2 * c * a ^ (1 / (2 * d + 1) : ℝ) * Y ^ (1 - 1 / (2 * d + 1) : ℝ) := by
  set q : ℝ := 1 / (2 * d + 1) with hq
  have hd0 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by rw [hq, div_lt_one (by positivity)]; linarith
  have hc0 : 0 < c := by linarith
  rcases eq_or_lt_of_le ha with ha0 | ha0
  · subst ha0
    rw [Real.zero_rpow hq0.ne', mul_zero, zero_mul]
    by_contra hlt
    have hMp : 0 < M := not_le.1 hlt
    set r : ℝ := min 1 ((M / (2 * c * Y)) ^ 2) with hr
    have hr0 : 0 < r := lt_min one_pos (by positivity)
    have h1 := h r hr0 (min_le_left _ _)
    have hrr : r ^ (1 / 2 : ℝ) ≤ M / (2 * c * Y) := by
      calc r ^ (1 / 2 : ℝ) ≤ (((M / (2 * c * Y)) ^ 2) : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hr0.le (min_le_right _ _) (by norm_num)
        _ = M / (2 * c * Y) := by
            rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
    have : c * (r ^ (1 / 2 : ℝ) * Y) ≤ M / 2 := by
      calc c * (r ^ (1 / 2 : ℝ) * Y) ≤ c * (M / (2 * c * Y) * Y) := by gcongr
        _ = M / 2 := by field_simp
    simp only [mul_zero, zero_add] at h1
    linarith
  · by_cases hYa : Y ≤ a
    · calc M ≤ Y := hMY
        _ = Y ^ q * Y ^ (1 - q) := by rw [← Real.rpow_add hY]; simp
        _ ≤ a ^ q * Y ^ (1 - q) := by gcongr
        _ ≤ _ := by
          have : 0 ≤ a ^ q * Y ^ (1 - q) := by positivity
          nlinarith
    · have hYa := not_le.1 hYa
      set x : ℝ := a / Y with hx
      have hx0 : 0 < x := by positivity
      have hx1 : x ≤ 1 := ((div_le_one hY).2 hYa.le)
      set r : ℝ := x ^ (2 * q) with hr
      have hr0 : 0 < r := by positivity
      have hr1 : r ≤ 1 := Real.rpow_le_one hx0.le hx1 (by positivity)
      have h1 := h r hr0 hr1
      have h2q : 2 * q * d = 1 - q := by rw [hq]; field_simp; ring
      have e1 : (r ^ d)⁻¹ * a = x ^ q * Y := by
        rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le, h2q, ← Real.rpow_neg hx0.le,
          show a = x * Y by rw [hx]; field_simp, neg_sub, Real.rpow_sub hx0, Real.rpow_one]
        field_simp
      have e2 : r ^ (1 / 2 : ℝ) * Y = x ^ q * Y := by
        rw [hr, ← Real.rpow_mul hx0.le, show 2 * q * (1 / 2 : ℝ) = q by ring]
      have e3 : x ^ q * Y = a ^ q * Y ^ (1 - q) := by
        rw [hx, Real.div_rpow ha0.le hY.le, Real.rpow_sub hY, Real.rpow_one]
        field_simp
      rw [e1, e2, e3] at h1
      linarith

variable {d : ℕ} [NeZero d]

/-- The maximum principle: `‖u^t - u^s‖_{L^∞(D)} ≤ √d |e|`. -/
theorem ivselA_linf_le_sqrt (e : Vec d) (ω : ℤ → ShellField d) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ivselA_linf (ivderiv_w e ω t - ivderiv_w e ω s) ≤ ENNReal.ofReal (Real.sqrt d * vecNorm e) := by
  rw [← ivselA_eLpNorm_diff e ω ⟨t, ht⟩ ⟨s, hs⟩]
  have h1 := (ivpre_maxPrinciple ⟨t, ht⟩ ω e).1
  have h2 := (ivpre_maxPrinciple ⟨t, ht⟩ ω e).2
  have h3 := (ivpre_maxPrinciple ⟨s, hs⟩ ω e).1
  have h4 := (ivpre_maxPrinciple ⟨s, hs⟩ ω e).2
  refine (eLpNorm_sub_le le_top).trans ?_
  rw [← ofReal_lpNorm h1, ← ofReal_lpNorm h3, ← ENNReal.ofReal_add (lpNorm_nonneg) (lpNorm_nonneg)]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith [h2, h4]

/-- One increment of the chain (07:108): `‖w‖_∞ ≤ 2^{d+1} d A^q Y^{1-q}` with `A = ∫_s^t ‖u̇‖_{L¹}`,
`q = 1/(2d+1)` and `Y = √d + C_H (K₁ + K₂)`. -/
theorem ivselA_step (hd : 0 < d) (e : Vec d) (ω : ℤ → ShellField d) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (hn : vecNorm e ≤ 1) {CH K₁ K₂ : ℝ} (hCH : 0 < CH) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (h₁ : ∃ v : Vec d → ℝ, ContinuousOn v (closure (cube (0 : Vec d) 0)) ∧
      v =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
        (fun x ↦ vecDot e x + ZeroTraceSobolev.toL2 (ivderiv_w e ω t) x) ∧
      ∀ x ∈ closure (cube (0 : Vec d) 0), ∀ y ∈ closure (cube (0 : Vec d) 0),
        |v x - v y| ≤ CH * K₁ * vecNorm e * euclideanDist x y ^ (1 / 2 : ℝ))
    (h₂ : ∃ v : Vec d → ℝ, ContinuousOn v (closure (cube (0 : Vec d) 0)) ∧
      v =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
        (fun x ↦ vecDot e x + ZeroTraceSobolev.toL2 (ivderiv_w e ω s) x) ∧
      ∀ x ∈ closure (cube (0 : Vec d) 0), ∀ y ∈ closure (cube (0 : Vec d) 0),
        |v x - v y| ≤ CH * K₂ * vecNorm e * euclideanDist x y ^ (1 / 2 : ℝ)) :
    ivselA_linf (ivderiv_w e ω t - ivderiv_w e ω s) ≤ ENNReal.ofReal (2 * (2 ^ d * d) *
      (∫ τ in s..t, ivderiv_L1 e ω τ) ^ (1 / (2 * (d : ℝ) + 1)) *
        (Real.sqrt d + CH * (K₁ + K₂)) ^ (1 - 1 / (2 * (d : ℝ) + 1))) := by
  obtain ⟨v₁, hc₁, ha₁, hH₁⟩ := h₁
  obtain ⟨v₂, hc₂, ha₂, hH₂⟩ := h₂
  have hn0 := vecNorm_nonneg e
  set A := ∫ τ in s..t, ivderiv_L1 e ω τ with hA
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg hst fun x _ ↦ ivderiv_L1_nonneg e ω x
  set Y := Real.sqrt d + CH * (K₁ + K₂) with hY
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  have hY0 : 0 < Y := by positivity
  have hsq : Real.sqrt d * vecNorm e ≤ Y := by
    have : Real.sqrt d * vecNorm e ≤ Real.sqrt d := mul_le_of_le_one_right (Real.sqrt_nonneg _) hn
    have : 0 ≤ CH * (K₁ + K₂) := by positivity
    linarith
  have hlt : ivselA_linf (ivderiv_w e ω t - ivderiv_w e ω s) < ⊤ :=
    (ivselA_linf_le_sqrt e ω hs (hs.trans_le hst)).trans_lt ENNReal.ofReal_lt_top
  rw [← ENNReal.ofReal_toReal hlt.ne]
  refine ENNReal.ofReal_le_ofReal (ivselA_scalar hd (M := (ivselA_linf (ivderiv_w e ω t - ivderiv_w e ω s)).toReal)
    hA0 hY0 (c := 2 ^ d * d) ?_ ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hd1
  · refine ENNReal.toReal_le_of_le_ofReal hY0.le ((ivselA_linf_le_sqrt e ω hs (hs.trans_le hst)).trans ?_)
    exact ENNReal.ofReal_le_ofReal hsq
  · intro r hr hr1
    have h := ivselA_linf_le e ω hs hst (ϑ := 1 / 2) (r := r) (K₁ := CH * K₁ * vecNorm e)
      (K₂ := CH * K₂ * vecNorm e) (by norm_num) (by norm_num) hr hr1 (by positivity) (by positivity) hc₁ hc₂ ha₁ ha₂
      hH₁ hH₂
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h.trans (ENNReal.ofReal_le_ofReal ?_))
    have : CH * K₁ * vecNorm e + CH * K₂ * vecNorm e ≤ Y := by
      have : CH * K₁ * vecNorm e + CH * K₂ * vecNorm e ≤ CH * (K₁ + K₂) := by
        nlinarith [mul_nonneg hCH.le hK₁, mul_nonneg hCH.le hK₂, mul_le_mul_of_nonneg_left hn (mul_nonneg hCH.le hK₁),
          mul_le_mul_of_nonneg_left hn (mul_nonneg hCH.le hK₂)]
      linarith [Real.sqrt_nonneg d]
    gcongr

/-- A finite supremum of functions with `p`-th moments at most `B` has first moment at most `(#ι B)^{1/p}`. -/
theorem ivselA_lintegral_iSup_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype ι] {x : ι → Ω → ℝ≥0∞} (hx : ∀ i, Measurable (x i)) {p : ℝ} (hp : 1 < p) {B : ℝ≥0∞}
    (hB : ∀ i, ∫⁻ ω, x i ω ^ p ∂μ ≤ B) :
    ∫⁻ ω, ⨆ i, x i ω ∂μ ≤ (Fintype.card ι * B) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  set S : Ω → ℝ≥0∞ := fun ω ↦ ∑ i, x i ω ^ p with hSdef
  have hS : Measurable S := Finset.measurable_sum _ fun i _ ↦ (hx i).pow_const p
  have h1 : ∀ ω, ⨆ i, x i ω ≤ S ω ^ (1 / p) := fun ω ↦ iSup_le fun i ↦ by
    calc x i ω = (x i ω ^ p) ^ (1 / p) := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
      _ ≤ S ω ^ (1 / p) := ENNReal.rpow_le_rpow (Finset.single_le_sum (f := fun i ↦ x i ω ^ p) (fun _ _ ↦ zero_le)
          (Finset.mem_univ i)) (by positivity)
  calc ∫⁻ ω, ⨆ i, x i ω ∂μ ≤ ∫⁻ ω, S ω ^ (1 / p) ∂μ := lintegral_mono h1
    _ ≤ (∫⁻ ω, (S ω ^ (1 / p)) ^ p ∂μ) ^ (1 / p) := ivselA_lintegral_le_rpow (hS.pow_const _).aemeasurable hp
    _ = (∫⁻ ω, S ω ∂μ) ^ (1 / p) := by
        congr 1
        refine lintegral_congr fun ω ↦ ?_
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    _ ≤ (Fintype.card ι * B) ^ (1 / p) := by
        refine ENNReal.rpow_le_rpow ?_ (by positivity)
        rw [hSdef, lintegral_finsetSum _ fun i _ ↦ (hx i).pow_const p]
        calc _ ≤ ∑ _i : ι, B := Finset.sum_le_sum fun i _ ↦ hB i
          _ = _ := by simp

/-- Cauchy–Schwarz for the lower integral over a set. -/
theorem ivselA_cs (s : Set ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ t in s, f t) ^ 2 ≤ volume s * ∫⁻ t in s, f t ^ 2 := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict s) Real.HolderConjugate.two_two
    hf.aemeasurable (g := fun _ ↦ (1 : ℝ≥0∞)) aemeasurable_const
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, one_mul] at h
  have h2 := pow_le_pow_left₀ zero_le h 2
  refine h2.trans (le_of_eq ?_)
  rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  simp [mul_comm]

/-- The grid `t_i = (b/2)(1 + i 2^{-j})` of level `j` in `[b/2, b]` (07:107). -/
@[expose] noncomputable def ivselA_tau (b : ℝ) (j i : ℕ) : ℝ := b / 2 * (1 + (i : ℝ) / 2 ^ j)

theorem ivselA_tau_sub (b : ℝ) (j i : ℕ) : ivselA_tau b j (i + 1) - ivselA_tau b j i = b / 2 ^ (j + 1) := by
  unfold ivselA_tau
  push_cast
  field_simp
  ring

/-- The `L¹` mass `∫_{t_i}^{t_{i+1}} F` of one increment, and its largest value over a level: its first moment is
at most `X` (the mass of `[b/2, b]`) and at most `(2^j ℓ² Z)^{1/2}` (Cauchy–Schwarz, `ℓ = b 2^{-j-1}`). -/
theorem ivselA_chain_mass {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : ℝ → Ω → ℝ≥0∞} (hF : Measurable fun p : ℝ × Ω ↦ F p.1 p.2) {b : ℝ} (hb : 0 < b) (j : ℕ)
    {X Z : ℝ≥0∞} (hX : ∫⁻ ω, (∫⁻ t in Ioc (b / 2) b, F t ω) ∂μ ≤ X)
    (hZ : ∀ t ∈ Ioc (b / 2) b, ∫⁻ ω, F t ω ^ 2 ∂μ ≤ Z) :
    (∫⁻ ω, ⨆ i : Fin (2 ^ j), (∫⁻ t in Ioc (ivselA_tau b j i) (ivselA_tau b j (i + 1)), F t ω) ∂μ ≤ X) ∧
    ∫⁻ ω, ⨆ i : Fin (2 ^ j), (∫⁻ t in Ioc (ivselA_tau b j i) (ivselA_tau b j (i + 1)), F t ω) ∂μ ≤
      (2 ^ j * (ENNReal.ofReal (b / 2 ^ (j + 1)) ^ 2 * Z)) ^ (1 / 2 : ℝ) := by
  have hj : (0 : ℝ) < 2 ^ j := by positivity
  have hsub : ∀ i : Fin (2 ^ j), Ioc (ivselA_tau b j i) (ivselA_tau b j (i + 1)) ⊆ Ioc (b / 2) b := fun i ↦ by
    have hi : ((i : ℕ) : ℝ) + 1 ≤ 2 ^ j := by exact_mod_cast i.2
    refine Ioc_subset_Ioc ?_ ?_
    · unfold ivselA_tau; have : (0 : ℝ) ≤ (i : ℕ) / 2 ^ j := by positivity
      nlinarith
    · unfold ivselA_tau; push_cast
      have : ((i : ℕ) + 1 : ℝ) / 2 ^ j ≤ 1 := (div_le_one hj).2 hi
      nlinarith
  have hmeas : ∀ i : Fin (2 ^ j), Measurable fun ω ↦
      ∫⁻ t in Ioc (ivselA_tau b j i) (ivselA_tau b j (i + 1)), F t ω :=
    fun i ↦ (hF.comp measurable_swap).lintegral_prod_right'
  refine ⟨(lintegral_mono fun ω ↦ iSup_le fun i ↦ lintegral_mono_set (hsub i)).trans hX, ?_⟩
  set ℓ := ENNReal.ofReal (b / 2 ^ (j + 1)) with hℓ
  have hvol : ∀ i : Fin (2 ^ j), volume (Ioc (ivselA_tau b j i) (ivselA_tau b j (i + 1))) = ℓ := fun i ↦ by
    rw [Real.volume_Ioc, ivselA_tau_sub]
  refine (ivselA_lintegral_iSup_le hmeas (p := 2) (by norm_num) (B := ℓ ^ 2 * Z) fun i ↦ ?_).trans_eq ?_
  · set I := Ioc (ivselA_tau b j i) (ivselA_tau b j (i + 1))
    have hFm : ∀ ω, Measurable (F · ω) := fun ω ↦ hF.comp (measurable_id.prodMk measurable_const)
    calc ∫⁻ ω, (∫⁻ t in I, F t ω) ^ (2 : ℝ) ∂μ = ∫⁻ ω, (∫⁻ t in I, F t ω) ^ 2 ∂μ := by simp only [ENNReal.rpow_two]
      _ ≤ ∫⁻ ω, ℓ * (∫⁻ t in I, F t ω ^ 2) ∂μ := lintegral_mono fun ω ↦ by
          have := ivselA_cs I (hFm ω); rwa [hvol i] at this
      _ = ℓ * ∫⁻ t in I, (∫⁻ ω, F t ω ^ 2 ∂μ) := by
          rw [lintegral_const_mul' _ _ (by simp [hℓ])]
          congr 1
          exact lintegral_lintegral_swap ((hF.comp measurable_swap).pow_const 2).aemeasurable
      _ ≤ ℓ * ∫⁻ t in I, Z := by
          exact mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc fun t ht ↦ hZ t (hsub i ht)) _
      _ = ℓ ^ 2 * Z := by rw [setLIntegral_const, hvol i]; ring
  · simp

/-- Hölder's inequality `∫ f^q g^{1-q} ≤ (∫ f)^q (∫ g)^{1-q}`. -/
theorem ivselA_holder_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∫⁻ ω, f ω ^ q * g ω ^ (1 - q) ∂μ ≤ (∫⁻ ω, f ω ∂μ) ^ q * (∫⁻ ω, g ω ∂μ) ^ (1 - q) := by
  have hpq : (1 / q).HolderConjugate (1 / (1 - q)) :=
    Real.holderConjugate_iff.2 ⟨by rw [lt_div_iff₀ hq0]; linarith, by field_simp; ring⟩
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq (hf.pow_const q) (hg.pow_const (1 - q))
  simp only [Pi.mul_apply] at h
  have e1 : ∀ ω, (f ω ^ q) ^ (1 / q) = f ω := fun ω ↦ by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
  have e2 : ∀ ω, (g ω ^ (1 - q)) ^ (1 / (1 - q)) = g ω := fun ω ↦ by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel (by linarith : (1 - q) ≠ 0), ENNReal.rpow_one]
  simp only [e1, e2, one_div_one_div] at h
  exact h

/-- The exponent bookkeeping of (e.inv.chain). -/
theorem ivselA_real_assembly {d : ℕ} (hd : 0 < d) {C₁ Cm C₃ η κ : ℝ} (hC₁ : 0 < C₁) (hCm : 0 < Cm)
    (hC₃ : 0 < C₃) (hη : 0 < η) (j : ℕ) :
    ((C₁ * η ^ κ) ^ (1 / 2 : ℝ) * (Cm * (2 : ℝ) ^ (-(j : ℝ) / 2)) ^ (1 / 2 : ℝ)) ^ (1 / (2 * (d : ℝ) + 1)) *
      (C₃ * (2 : ℝ) ^ ((j : ℝ) / (16 * d))) ^ (1 - 1 / (2 * (d : ℝ) + 1)) =
    (C₁ * Cm) ^ (1 / (2 * (d : ℝ) + 1) / 2) * C₃ ^ (1 - 1 / (2 * (d : ℝ) + 1)) *
      η ^ (κ * (1 / (2 * (d : ℝ) + 1)) / 2) * (2 : ℝ) ^ (-((1 / (2 * (d : ℝ) + 1) / 8) * j)) := by
  set q : ℝ := 1 / (2 * (d : ℝ) + 1) with hq
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hq0 : 0 < q := by positivity
  have hq' : 1 - q = 2 * d * q := by rw [hq]; field_simp; ring
  have hL : 0 < ((C₁ * η ^ κ) ^ (1 / 2 : ℝ) * (Cm * (2 : ℝ) ^ (-(j : ℝ) / 2)) ^ (1 / 2 : ℝ)) ^ q *
      (C₃ * (2 : ℝ) ^ ((j : ℝ) / (16 * d))) ^ (1 - q) := by positivity
  have hR : 0 < (C₁ * Cm) ^ (q / 2) * C₃ ^ (1 - q) * η ^ (κ * q / 2) * (2 : ℝ) ^ (-((q / 8) * j)) := by positivity
  refine Real.log_injOn_pos (Set.mem_Ioi.2 hL) (Set.mem_Ioi.2 hR) ?_
  have l2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow]
  have : (1 - q) = 2 * d * q := hq'
  field_simp
  rw [this]
  ring

end IntermittentField
