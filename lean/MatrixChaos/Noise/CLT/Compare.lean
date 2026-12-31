module

public import MatrixChaos.Noise.CLT.Boundary
public import MatrixChaos.Noise.CLT.EnergyMean
public import MatrixChaos.Noise.CLT.Approx
public import MatrixChaos.Frozen.Defs.energyDensity
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Noise.CLT.Moment

/-! # Comparing the cube sum of the variances with the total

`sections/10-pf-noise.tex:56–58`: `V_Q := (c/d) Σ_Q ∫_{Q'} tr(Φᵗ Φ 𝓟_s)` differs from
`V_s := (c/d) ∫_{B(0,R)} tr(Φᵗ Φ 𝓟_s)` by a nonnegative quantity of mean at most
`(c/d) F² (2d/L)(2R+3)^d`, so `|E[ζ e^{-V_Q/2}] - E[ζ e^{-V_s/2}]|` is at most half of this. -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal

namespace MatrixChaos.Noise

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ} (hX : IsSepNoise P X (1 / 2) (1 / 2) k₀)
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {Φ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
theorem frob_gram_energyDensity_nonneg (A : Matrix (Fin d) (Fin d) ℝ) (n : ℝ≥0) (ω : Ω)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ frob (Aᵀ * A) (energyDensity (1 / 2) (1 / 2) β E' n ω x) := by
  set B := E' n ω x
  have h : frob (Aᵀ * A) (Bᵀ * B) = frob (B * Aᵀ) (B * Aᵀ) := by
    simp only [frob, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc _ = (Bᵀ * B * (Aᵀ * A)).trace := Matrix.trace_mul_comm _ _
      _ = (A * (Bᵀ * B * Aᵀ)).trace := by rw [Matrix.trace_mul_comm A]; simp [Matrix.mul_assoc]
      _ = _ := by simp [Matrix.mul_assoc]
  have h2 : 0 ≤ frob (B * Aᵀ) (B * Aᵀ) := by
    rw [frob_eq_sum_entries]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
  unfold energyDensity
  simp only [frob, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at h h2 ⊢
  exact mul_nonneg (Real.exp_pos _).le (by rw [h]; exact h2)

theorem ae_integrable_gram_energyDensity (hd : 2 ≤ d) (hk : SatisfiesK2 k₀ 1 φ)
    (hE' : IsJointVersion hX β E') {R F : ℝ} (hΦ : IsAdm R F Φ) (n : ℝ≥0) :
    ∀ᵐ ω ∂P, Integrable fun x => frob ((Φ x)ᵀ * Φ x) (energyDensity (1 / 2) (1 / 2) β E' n ω x) := by
  have hb := Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin d))) (r := R)
  have hi : Integrable (fun p : Ω × EuclideanSpace ℝ (Fin d) =>
      frob ((Φ p.2)ᵀ * Φ p.2) (energyDensity (1 / 2) (1 / 2) β E' n p.1 p.2))
      (P.prod (volume.restrict (Metric.ball 0 R))) := by
    simp only [frob_eq_sum_entries]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_prod_gram_energyDensity hX hd hk hE' hΦ.1 hΦ.2.1 hb n i j
  filter_upwards [hi.prod_right_ae] with ω h
  refine (integrableOn_iff_integrable_of_support_subset (s := Metric.ball 0 R) ?_).1 h
  intro x hx
  by_contra hxb
  exact hx (by simp [hΦ.2.2 x hxb, frob])

/-- The cube sum of the variances is close to the total. -/
theorem norm_integral_mul_exp_cubes_sub_le (hd : 2 ≤ d) (hk : SatisfiesK2 k₀ 1 φ)
    (hE' : IsJointVersion hX β E') {R F : ℝ} (hΦ : IsAdm R F Φ) (hR : 0 ≤ R) {c : ℝ} (hc : 0 ≤ c)
    {L : ℝ} (hL : 2 ≤ L) {n : ℕ} (hn : Real.log L ≤ n) {ζ : Ω → ℂ}
    (hζm : AEStronglyMeasurable ζ P) (hζ : ∀ ω, ‖ζ ω‖ ≤ 1) :
    ‖∫ ω, ζ ω * (Real.exp (-(c * ∑ a ∈ cubeIndexBox d R (L * Real.exp (-n)),
        ∫ x in innerCube (Real.exp (-n)) L a,
          frob ((Φ x)ᵀ * Φ x) (energyDensity (1 / 2) (1 / 2) β E' n ω x)) / 2) : ℂ) ∂P -
      ∫ ω, ζ ω * (Real.exp (-(c * ∫ x in Metric.ball 0 R,
          frob ((Φ x)ᵀ * Φ x) (energyDensity (1 / 2) (1 / 2) β E' n ω x)) / 2) : ℂ) ∂P‖ ≤
      c * (F ^ 2 * (2 * d / L * (2 * R + 3) ^ d)) / 2 := by
  have hL0 : 0 < L := by linarith
  have hr : 0 < Real.exp (-(n : ℝ)) := Real.exp_pos _
  have hrL : L * Real.exp (-(n : ℝ)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact (Real.log_le_iff_le_exp hL0).1 hn
  set T := cubeIndexBox d R (L * Real.exp (-n))
  set g : Ω → EuclideanSpace ℝ (Fin d) → ℝ := fun ω x =>
    frob ((Φ x)ᵀ * Φ x) (energyDensity (1 / 2) (1 / 2) β E' n ω x) with hg
  have hg0 (ω x) : 0 ≤ g ω x := frob_gram_energyDensity_nonneg _ _ _ _
  have hgz (ω) (x) (hx : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) : g ω x = 0 := by
    simp [hg, hΦ.2.2 x hx, frob]
  set Vg : Ω → ℝ := fun ω => c * ∑ a ∈ T, ∫ x in innerCube (Real.exp (-n)) L a, g ω x with hVg
  set Vn : Ω → ℝ := fun ω => c * ∫ x in Metric.ball 0 R, g ω x with hVn
  have hIn := integral_integral_frob_energyDensity hX hd hk hE' hΦ.1 hΦ.2.1
    (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin d))) (r := R)) n
  have hIq (a) := integral_integral_frob_energyDensity hX hd hk hE' hΦ.1 hΦ.2.1
    (isBounded_innerCube (Real.exp (-n)) L a) n
  have hVni : Integrable Vn P := hIn.1.const_mul c
  have hVgi : Integrable Vg P := (integrable_finsetSum T fun a _ => (hIq a).1).const_mul c
  have hae : ∀ᵐ ω ∂P, 0 ≤ Vg ω ∧ Vg ω ≤ Vn ω := by
    filter_upwards [ae_integrable_gram_energyDensity hX hd hk hE' hΦ n] with ω hω
    have hsum : ∑ a ∈ T, ∫ x in innerCube (Real.exp (-n)) L a, g ω x =
        ∫ x in ⋃ a ∈ T, innerCube (Real.exp (-n)) L a, g ω x :=
      (integral_biUnion_finset T (fun a _ => measurableSet_innerCube _ L a)
        (fun a _ b _ hab => (disjoint_outerCube (mul_pos hL0 hr) hab).mono
          (innerCube_subset_outerCube hr a) (innerCube_subset_outerCube hr b))
        fun a _ => hω.integrableOn).symm
    have h1 : ∫ x in ⋃ a ∈ T, innerCube (Real.exp (-n)) L a, g ω x ≤ ∫ x, g ω x :=
      setIntegral_le_integral hω (.of_forall (hg0 ω))
    have h2 : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, g ω x = ∫ x, g ω x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (hgz ω)
    refine ⟨mul_nonneg hc (Finset.sum_nonneg fun a _ => integral_nonneg (hg0 ω)), ?_⟩
    simp only [hVg, hVn]
    exact mul_le_mul_of_nonneg_left (hsum ▸ h2 ▸ h1) hc
  have hv0 : ∀ᵐ ω ∂P, 0 ≤ Vg ω := hae.mono fun ω h => h.1
  have hv0' : ∀ᵐ ω ∂P, 0 ≤ Vn ω := hae.mono fun ω h => h.1.trans h.2
  have I1 := integrable_mul_exp_neg hζm hζ hVgi.aestronglyMeasurable hv0
  have I2 := integrable_mul_exp_neg hζm hζ hVni.aestronglyMeasurable hv0'
  have hdiff : ∫ ω, (Vn ω - Vg ω) / 2 ∂P ≤ c * (F ^ 2 * (2 * d / L * (2 * R + 3) ^ d)) / 2 := by
    rw [integral_div, integral_sub hVni hVgi]
    simp only [hVg, hVn, integral_const_mul]
    rw [hIn.2, integral_finsetSum T fun a _ => (hIq a).1]
    simp only [(hIq _).2]
    have hb := integral_sub_sum_le hΦ hr hL (d := d)
    have hh : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, frobNorm (Φ x) ^ 2 =
        ∫ x, frobNorm (Φ x) ^ 2 :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        simp [hΦ.2.2 x hx, frobNorm, frob]
    have hcard := card_cubeIndexBox_mul_le (d := d) (mul_pos hL0 hr) hR
    have hcard' : (T.card : ℝ) * (L * Real.exp (-n)) ^ d ≤ (2 * R + 3) ^ d :=
      hcard.trans (pow_le_pow_left₀ (by positivity) (by linarith) d)
    have : F ^ 2 * (T.card * (2 * d / L * (L * Real.exp (-n)) ^ d)) ≤
        F ^ 2 * (2 * d / L * (2 * R + 3) ^ d) := by
      calc _ = F ^ 2 * (2 * d / L * ((T.card : ℝ) * (L * Real.exp (-n)) ^ d)) := by ring
        _ ≤ _ := by gcongr
    rw [hh, ← mul_sub]
    have := mul_le_mul_of_nonneg_left (hb.trans this) hc
    linarith
  calc _ = ‖∫ ω, (ζ ω * (Real.exp (-(Vg ω) / 2) : ℂ) - ζ ω * (Real.exp (-(Vn ω) / 2) : ℂ)) ∂P‖ := by
        rw [integral_sub I1 I2]
    _ ≤ ∫ ω, (Vn ω - Vg ω) / 2 ∂P := by
        refine norm_integral_le_of_norm_le ((hVni.sub hVgi).div_const 2) ?_
        filter_upwards [hae] with ω h using norm_mul_exp_sub_le (hζ ω) h.1 h.2
    _ ≤ _ := hdiff

end MatrixChaos.Noise
