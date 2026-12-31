module

public import MatrixChaos.Frozen.Defs.funPairing
public import MatrixChaos.Frozen.Defs.noiseRho
public import MatrixChaos.Frozen.Defs.chatAExp
public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.energyExponent
public import MatrixChaos.Frozen.Defs.frobNorm
import MatrixChaos.Noise.Moments3.Step
import MatrixChaos.Noise.Moments3.Bounds
import MatrixChaos.Noise.Moments.Limit
import MatrixChaos.Noise.Moments.Scale
import MatrixChaos.Noise.Moments.VarianceMass
import MatrixChaos.Noise.Moments2.Grid
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Kernel.K2

/-! The cube moment estimate on the aligned Euler grid: discrete BDG applied to the
spatially integrated Euler sums, with the summed predictable variances controlled by the
mass bound, and Fatou along the grid. -/

public section

open MeasureTheory ProbabilityTheory Filter Matrix TopologicalSpace
open scoped ENNReal NNReal

namespace MatrixChaos.Noise

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]
  {X Y E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The cube moment estimate before normalization. -/
theorem noise_cube_core (hd : 2 ≤ d) (hX : IsSepNoise P X (1 / 2) (1 / 2) k₀)
    (hk : SatisfiesK2 k₀ 1 φ) {β γ : ℝ} (hγ : β ^ 2 = γ) (hdγ : (d : ℝ) ≤ γ)
    (hE : IsJointVersion hX β E) (hm : ∀ t, Measurable (Function.uncurry (Y t)))
    (he : ∀ t x, (fun ω => Y t ω x) =ᵐ[P] fun ω => X t ω x)
    {p : ℝ} (hp2 : 2 < p) (hp3 : p ≤ 3) (hsub : energyExponent d (1 / 2) β * (p / 2) < 2 * d)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (hAb : Bornology.IsBounded A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s u : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin d))
      {Φ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}, Measurable Φ →
      ∀ {F : ℝ}, (∀ x, frobNorm (Φ x) ≤ F) →
      (∀ x, x ∉ (fun x => Real.exp (s : ℝ) • (x - x₀)) ⁻¹' A → Φ x = 0) →
      Integrable (fun ω => |funPairing Φ (fun x => E (s + u) ω x - E s ω x)| ^ p) P ∧
      ∫ ω, |funPairing Φ (fun x => E (s + u) ω x - E s ω x)| ^ p ∂P ≤
        C * F ^ p * (Real.exp ((2 * γ * chatAExp d p / p - 2 * d) * s) *
          noiseRho d γ u ^ 2) ^ (p / 2) := by
  have hS : (0 : ℝ) < 1 / 2 := by norm_num
  have hΩ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hne : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ≠ (0, 0) := fun h => by
    have := congrArg Prod.fst h
    norm_num at this
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hβ : β ≠ 0 := by
    rintro rfl
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hγ
    linarith
  have hk0 := Kernel.k2_apply_zero hk
  obtain ⟨B, hB⟩ := exists_integral_rpow_noiseCubeMass_le hd hS hΩ hk hβ hE
    (q := p / 2) (by linarith) (by linarith) hsub hA hAb
  obtain ⟨K, κ, hK, hκ, hstep⟩ := noise_step_moments (hX := hX) hd hS.le hΩ hne hk hE hm he
    (p := p) hp2.le
  obtain ⟨Cb, hCb, hbdg⟩ := exists_integral_abs_rpow_noiseLimit_le.{u_1} hp2.le hK
  let cρ : ℝ := if γ = d then 1 else (γ - d)⁻¹
  have hcρ : 0 ≤ cρ := by
    dsimp only [cρ]
    split_ifs
    exacts [zero_le_one, inv_nonneg.2 (sub_nonneg.2 hdγ)]
  refine ⟨Cb * (κ * (d * (B : ℝ)) * cρ) ^ (p / 2), by positivity, ?_⟩
  intro s u x₀ Φ hΦm F hΦ hΦ0
  have hF0 : 0 ≤ F := (frobNorm_nonneg _).trans (hΦ 0)
  let S := EuclideanSpace ℝ (Fin d)
  let Q : Set S := (fun x => Real.exp (s : ℝ) • (x - x₀)) ⁻¹' A
  have hQm : MeasurableSet Q := hA.preimage (by fun_prop)
  have hfin : IsFiniteMeasure (volume.restrict Q) := by
    let g (z : S) : S := x₀ + Real.exp (-(s : ℝ)) • z
    have hg : Continuous g := by fun_prop
    have hgf (x : S) : g (Real.exp (s : ℝ) • (x - x₀)) = x := by
      simp only [g, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul,
        add_sub_cancel]
    have hQb : Bornology.IsBounded Q :=
      ((hAb.isCompact_closure.image hg).isBounded).subset fun x hx =>
        ⟨_, subset_closure hx, hgf x⟩
    exact ⟨by
      rw [Measure.restrict_apply_univ]
      exact hQb.measure_lt_top⟩
  let ℱ := augmentedFiltration P X (fun r => Measurable.of_eval (hX.measurable r))
  let t := noiseGridTime s u
  let G (n : ℕ) : Filtration ℕ mΩ :=
    ⟨fun j => ℱ (t n j), fun _ _ h => ℱ.mono (monotone_noiseGridTime s u n h), fun j => ℱ.le _⟩
  have th (n j : ℕ) : t n j ≤ t n (j + 1) := monotone_noiseGridTime s u n (Nat.le_succ j)
  have tb (n j : ℕ) : s ≤ t n j := le_self_add
  choose ξ V hξm hξL hVm hV0 hVdom h0 h2 hq hint hae using
    fun n j => hstep hQm hfin hΦm hΦ (th n j)
  have hp0 : 0 < p := by linarith
  have hdB : 0 ≤ (d : ℝ) * B := by positivity
  let Yq (n j : ℕ) (ω : Ω) : ℝ := ∫ x in Q, frobNorm (E (t n j) ω x) ^ 2
  have hYq0 (n j : ℕ) (ω : Ω) : 0 ≤ Yq n j ω := integral_nonneg fun x => sq_nonneg _
  have hmass (n j : ℕ) : Integrable (fun ω => Yq n j ω ^ (p / 2)) P ∧
      (∫ ω, Yq n j ω ^ (p / 2) ∂P) ≤ ((d : ℝ) * B) ^ (p / 2) *
        Real.exp (β ^ 2 * chatAExp d p * s + (-(d : ℝ) * s +
          β ^ 2 * (((t n j - s : ℝ≥0) : ℝ))) * (p / 2)) := by
    have h := hB s (t n j - s) x₀
    rw [add_tsub_cancel_of_le (tb n j)] at h
    have hA2 : tensorAExp d (1 / 2) (1 / 2) (2 * (p / 2)) = chatAExp d p := by
      rw [chatAExp, mul_div_cancel₀ _ (two_ne_zero)]
    have hC : tensorC (1 / 2 : ℝ) (1 / 2) = 1 := by norm_num [tensorC]
    simpa only [hA2, hC, one_mul] using h
  let c (n j : ℕ) : ℝ := κ * (((t n (j + 1) : ℝ≥0) : ℝ) - (t n j : ℝ≥0)) *
    Real.exp (-(d : ℝ) * (t n j : ℝ≥0)) * F ^ 2
  have hc0 (n j : ℕ) : 0 ≤ c n j := by
    have := NNReal.coe_le_coe.2 (th n j)
    have : 0 ≤ (((t n (j + 1) : ℝ≥0) : ℝ) - (t n j : ℝ≥0)) := sub_nonneg.2 this
    positivity
  have hVY (n j : ℕ) := memLp_and_integral_rpow_le (P := P) (V := V n j) (Y := Yq n j) (p := p)
    (c := c n j) hp0 (hc0 n j) ((hVm n j).mono (ℱ.le _)).aestronglyMeasurable (hV0 n j)
    (hYq0 n j) (hVdom n j) (hmass n j).1
  have hJ (ω : Ω) : funPairing Φ (fun x => E (s + u) ω x - E s ω x) =
      ∫ x in Q, frob (Φ x) (E (s + u) ω x - E s ω x) := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    simp [hΦ0 x hx, frob]
  let J (ω : Ω) := funPairing Φ (fun x => E (s + u) ω x - E s ω x)
  have hJm : AEStronglyMeasurable J P := by
    have hFm : Measurable (fun z : Ω × S => frob (Φ z.2) (E (s + u) z.1 z.2 - E s z.1 z.2)) := by
      simp only [frob_eq_sum_entries, Matrix.sub_apply]
      exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
        ((hΦm.comp measurable_snd).eval_matrix).mul
          (((hE.1 _).eval_matrix).sub ((hE.1 _).eval_matrix))
    have := (hFm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict Q)).aestronglyMeasurable
      (μ := P)
    exact this.congr (.of_forall fun ω => (hJ ω).symm)
  have hconv : TendstoInMeasure P (fun n ω => ∑ j ∈ Finset.range (2 ^ n), ξ n j ω) atTop J := by
    have hlim := tendstoInMeasure_noiseGridPairing (hX := hX) (Y := Y) hd hS.le hΩ hk0 hE hm he
      (μ := volume.restrict Q) hΦm hΦ s u (fun n j => hint n j)
    refine hlim.congr (fun n => ?_) (.of_forall fun ω => (hJ ω).symm) 
    filter_upwards [ae_all_iff.2 (fun j : ℕ => hae n j)] with ω hω
    exact Finset.sum_congr rfl fun j _ => hω j
  let δ (n : ℕ) : ℝ≥0 := u / (2 ^ n : ℕ)
  let X' : ℝ := 2 * γ * chatAExp d p / p - 2 * d
  let Kc : ℝ := κ * F ^ 2 * ((d : ℝ) * B) * Real.exp (X' * s)
  have hterm (n j : ℕ) (hj : j < 2 ^ n) : (∫ ω, V n j ω ^ (p / 2) ∂P) ^ (2 / p) ≤
      Kc * ((δ n : ℝ) * Real.exp ((γ - d) * (j * (δ n : ℝ)))) := by
    refine (hVY n j).2.trans ((mul_le_mul_of_nonneg_left (rpow_integral_le_mul_exp hp0 hdB
      (integral_nonneg fun ω => Real.rpow_nonneg (hYq0 n j ω) _) (hmass n j).2)
      (hc0 n j)).trans_eq ?_)
    have hstep1 : ((t n (j + 1) : ℝ≥0) : ℝ) = (t n j : ℝ≥0) + δ n := by
      exact_mod_cast congrArg (fun x : ℝ≥0 => (x : ℝ)) (noiseGridTime_step s u hj)
    have htj : ((t n j : ℝ≥0) : ℝ) = s + j * δ n := by
      simp only [t, noiseGridTime, min_eq_left hj.le, NNReal.coe_add, NNReal.coe_mul,
        NNReal.coe_natCast]
      rfl
    have hts : ((t n j - s : ℝ≥0) : ℝ) = j * δ n := by
      rw [NNReal.coe_sub (tb n j), htj]; ring
    have e : Real.exp (-(d : ℝ) * (s + j * δ n)) * Real.exp ((β ^ 2 * chatAExp d p * s +
        (-(d : ℝ) * s + β ^ 2 * (j * δ n)) * (p / 2)) * (2 / p)) =
        Real.exp (X' * s) * Real.exp ((γ - d) * (j * δ n)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      subst hγ
      simp only [X']
      field_simp
      ring
    simp only [c, Kc, hts, hstep1, htj, add_sub_cancel_left]
    calc _ = κ * F ^ 2 * ((d : ℝ) * B) * (δ n : ℝ) *
          (Real.exp (-(d : ℝ) * (s + j * δ n)) * Real.exp ((β ^ 2 * chatAExp d p * s +
          (-(d : ℝ) * s + β ^ 2 * (j * δ n)) * (p / 2)) * (2 / p))) := by ring
      _ = _ := by rw [e]; ring
  have hKc : 0 ≤ Kc := by positivity
  have hsum (n : ℕ) : ∑ j ∈ Finset.range (2 ^ n), (∫ ω, V n j ω ^ (p / 2) ∂P) ^ (2 / p) ≤
      Kc * (cρ * noiseRho d γ u ^ 2) := by
    refine (Finset.sum_le_sum fun j hj => hterm n j (Finset.mem_range.1 hj)).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hKc
    have h := sum_exp_noiseTime_le hdγ (δ n) (2 ^ n)
    have hmul : ((2 ^ n : ℕ) : ℝ≥0) * δ n = u := mul_div_cancel₀ _ (by positivity)
    rwa [hmul] at h
  obtain ⟨hI, hle⟩ := hbdg P (fun n => 2 ^ n) G ξ V J hJm hξm (fun n j => hVm n j) hξL
    (fun n j => (hVY n j).1) hV0 h0 h2 hq hconv _ hsum
  refine ⟨hI, hle.trans_eq ?_⟩
  have hD : Kc * (cρ * noiseRho d γ u ^ 2) = (κ * ((d : ℝ) * B) * cρ) * F ^ 2 *
      (Real.exp (X' * s) * noiseRho d γ u ^ 2) := by simp only [Kc]; ring
  have hF2 : (F ^ 2) ^ (p / 2) = F ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hF0]
    norm_num [mul_div_cancel₀]
  rw [hD, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    hF2]
  ring

end MatrixChaos.Noise
