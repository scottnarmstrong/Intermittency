module

public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Common.Euler.L2.Energy
import MatrixChaos.Common.Euler.L2.Limit
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # `L²` limits of energy-Cauchy sequences; the `L²` modulus of a bounded continuous process

A sequence of random matrices which is Cauchy for the energy has an `L²` limit.  A uniformly
bounded measurable process with continuous paths (almost surely) has `E|O_u - O_v|² ≤ ε` for
`|u - v| ≤ δ` on every compact time interval (dominated convergence and uniform continuity of
`(u, v) ↦ E|O_u - O_v|²` on `[0, T]²`).
-/

public section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open MatrixChaos.EulerL2
open scoped NNReal ENNReal

namespace MatrixChaos
variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

theorem gram_frobNorm_sub_le (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobNorm (A - B) ≤ frobNorm A + frobNorm B := by
  have := frobNorm_add_le A ((-1 : ℝ) • B)
  rwa [frobNorm_smul_eq, abs_neg, abs_one, one_mul, neg_one_smul, ← sub_eq_add_neg] at this

/-- An energy-Cauchy sequence of square-integrable random matrices has an `L²` limit. -/
theorem gram_exists_tendstoInL2 [IsProbabilityMeasure P] {A : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ n i j, MemLp (fun ω => A n ω i j) 2 P)
    (hC : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ m ≥ N, energy P (fun ω => A n ω - A m ω) ≤ ε) :
    ∃ L : Ω → Matrix (Fin d) (Fin d) ℝ, Measurable L ∧ TendstoInL2 P A atTop L := by
  have hentry (i j : Fin d) :
      ∃ f : Ω → ℝ, Measurable f ∧ MemLp f 2 P ∧
        Tendsto (fun n => eLpNorm (fun ω => A n ω i j - f ω) 2 P) atTop (𝓝 0) := by
    let x (n : ℕ) : Lp ℝ 2 P := (hA n i j).toLp _
    have hx : CauchySeq x := by
      refine Metric.cauchySeq_iff.2 fun ε hε => ?_
      obtain ⟨N, hN⟩ := hC (ε ^ 2 / 2) (by positivity)
      refine ⟨N, fun n hn m hm => ?_⟩
      rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
      have hsub : MemLp (fun ω => A n ω i j - A m ω i j) 2 P := (hA n i j).sub (hA m i j)
      have h1 : (eLpNorm (fun ω => A n ω i j - A m ω i j) 2 P).toReal ≤ Real.sqrt (ε ^ 2 / 2) := by
        change lpNorm _ 2 P ≤ _
        rw [lpNorm_two_eq_sqrt_integral_sq hsub]
        refine Real.sqrt_le_sqrt ((entry_sq_le_energy (X := fun ω => A n ω - A m ω)
          (fun i j => (hA n i j).sub (hA m i j)) i j).trans (hN n hn m hm))
      refine h1.trans_lt ?_
      rw [Real.sqrt_lt' hε]; nlinarith [sq_nonneg ε]
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hx
    let f := (Lp.aestronglyMeasurable y).mk y
    have hfy : ⇑y =ᵐ[P] f := (Lp.aestronglyMeasurable y).ae_eq_mk
    have hf := (Lp.memLp y).ae_eq hfy
    refine ⟨f, (Lp.aestronglyMeasurable y).stronglyMeasurable_mk.measurable, hf,
      tendsto_eLpNorm_two_zero (.of_forall fun n => (hA n i j).sub hf) ?_⟩
    have hyf : hf.toLp f = y := Lp.ext (hf.coeFn_toLp.trans hfy.symm)
    have hlim := hy.sub (tendsto_const_nhds (x := y))
    rw [sub_self] at hlim
    have hn := hlim.norm
    rw [norm_zero] at hn
    refine hn.congr fun n => ?_
    change ‖x n - y‖ = _
    rw [← hyf, ← MemLp.toLp_sub, Lp.norm_toLp]
    rfl
  choose f hfm hf hfl using hentry
  exact ⟨fun ω => Matrix.of fun i j => f i j ω,
    Measurable.of_eval fun i => Measurable.of_eval fun j => hfm i j, hf, hfl⟩

private theorem gram_continuous_sq_frobNorm :
    Continuous fun M : Matrix (Fin d) (Fin d) ℝ => frobNorm M ^ 2 := by
  simpa only [Real.rpow_two] using continuous_frobNorm_rpow (d := d) (q := 2) zero_le_two

/-- **The `L²` modulus of a bounded process with continuous paths.** -/
theorem gram_modulus [IsProbabilityMeasure P] {O : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hOm : ∀ t, Measurable (O t)) (hOb : ∀ t ω, frobNorm (O t ω) ≤ Real.sqrt d)
    (hOc : ∀ᵐ ω ∂P, Continuous fun t => O t ω) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u ≤ T, ∀ v ≤ T, |(u : ℝ) - v| ≤ δ →
      energy P (fun ω => O u ω - O v ω) ≤ ε := by
  let F (p : ℝ≥0 × ℝ≥0) : ℝ := energy P (fun ω => O p.1 ω - O p.2 ω)
  have hsub : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have hF : Continuous F := by
    refine continuous_of_dominated (bound := fun _ => 4 * (d : ℝ)) (fun p => ?_) (fun p => ?_)
      (integrable_const _) ?_
    · exact ((gram_continuous_sq_frobNorm.measurable.comp
        ((hOm p.1).sub (hOm p.2)))).aestronglyMeasurable
    · refine .of_forall fun ω => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h := (gram_frobNorm_sub_le (O p.1 ω) (O p.2 ω)).trans
        (add_le_add (hOb _ ω) (hOb _ ω))
      calc frobNorm (O p.1 ω - O p.2 ω) ^ 2 ≤ (Real.sqrt d + Real.sqrt d) ^ 2 :=
            pow_le_pow_left₀ (frobNorm_nonneg _) h 2
        _ = 4 * d := by rw [← two_mul, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring
    · filter_upwards [hOc] with ω hω
      exact gram_continuous_sq_frobNorm.comp ((hω.comp continuous_fst).sub (hω.comp continuous_snd))
  have hK : IsCompact (Set.Icc (0 : ℝ≥0) T ×ˢ Set.Icc (0 : ℝ≥0) T) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hF.continuousOn) ε hε
  refine ⟨δ / 2, half_pos hδ, fun u hu v hv huv => ?_⟩
  have h := hδ' (u, v) ⟨⟨zero_le, hu⟩, ⟨zero_le, hv⟩⟩ (u, u) ⟨⟨zero_le, hu⟩, ⟨zero_le, hu⟩⟩
    (by
      rw [Prod.dist_eq, dist_self, NNReal.dist_eq]
      refine max_lt hδ ?_
      rw [abs_sub_comm]; linarith)
  have h0 : F (u, u) = 0 := by simp [F, energy, frobNorm, frob]
  rw [Real.dist_eq, h0, sub_zero, abs_of_nonneg (energy_nonneg _)] at h
  exact h.le

/-- Convergence of the energy of the differences is convergence in `L²`. -/
theorem gram_tendstoInL2_of_energy {ι : Type*} {l : Filter ι} {A : ι → Ω → Matrix (Fin d) (Fin d) ℝ}
    {L : Ω → Matrix (Fin d) (Fin d) ℝ} (hL : ∀ i j, MemLp (fun ω => L ω i j) 2 P)
    (hA : ∀ᶠ n in l, ∀ i j, MemLp (fun ω => A n ω i j) 2 P)
    (h : ∀ ε > 0, ∀ᶠ n in l, energy P (fun ω => A n ω - L ω) ≤ ε) : TendstoInL2 P A l L := by
  refine ⟨hL, fun i j => ?_⟩
  refine tendsto_eLpNorm_two_zero (hA.mono fun n hn => (hn i j).sub (hL i j))
    (Metric.tendsto_nhds.2 fun ε hε => ?_)
  filter_upwards [h ((ε / 2) ^ 2) (by positivity), hA] with n hn hA'
  have hs : MemLp (fun ω => A n ω i j - L ω i j) 2 P := (hA' i j).sub (hL i j)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ lpNorm _ 2 P from ENNReal.toReal_nonneg),
    lpNorm_two_eq_sqrt_integral_sq hs]
  refine lt_of_le_of_lt (Real.sqrt_le_sqrt ((entry_sq_le_energy (X := fun ω => A n ω - L ω)
    (fun i j => (hA' i j).sub (hL i j)) i j).trans hn)) ?_
  rw [Real.sqrt_sq (by positivity)]; linarith

/-- Convergence in `L²` is convergence of the energy of the differences. -/
theorem gram_energy_of_tendstoInL2 {ι : Type*} {l : Filter ι} {A : ι → Ω → Matrix (Fin d) (Fin d) ℝ}
    {L : Ω → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ n i j, MemLp (fun ω => A n ω i j) 2 P)
    (h : TendstoInL2 P A l L) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in l, energy P (fun ω => A n ω - L ω) ≤ ε := by
  have hn (i j : Fin d) : ∀ᶠ n in l, ∫ ω, (A n ω i j - L ω i j) ^ 2 ∂P ≤ ε / (d * d + 1) := by
    have hs (n : ι) : MemLp (fun ω => A n ω i j - L ω i j) 2 P := (hA n i j).sub (h.1 i j)
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h.2 i j)
    have h2 := (h1.pow 2)
    rw [Function.comp_def, ENNReal.toReal_zero, zero_pow two_ne_zero] at h2
    filter_upwards [h2.eventually (gt_mem_nhds (show (0 : ℝ) < ε / (d * d + 1) by positivity))]
      with n hn
    refine le_of_eq_of_le ?_ hn.le
    have := lpNorm_two_eq_sqrt_integral_sq (hs n)
    change (eLpNorm _ 2 P).toReal = _ at this
    show _ = (eLpNorm (fun ω => A n ω i j - L ω i j) 2 P).toReal ^ 2
    rw [this, Real.sq_sqrt (integral_nonneg fun ω => sq_nonneg _)]
  have hall : ∀ᶠ n in l, ∀ i j, ∫ ω, (A n ω i j - L ω i j) ^ 2 ∂P ≤ ε / (d * d + 1) :=
    eventually_all.2 fun i => eventually_all.2 fun j => hn i j
  filter_upwards [hall] with n hn'
  rw [energy_eq_sum (X := fun ω => A n ω - L ω) fun i j => (hA n i j).sub (h.1 i j)]
  have : ∑ i : Fin d, ∑ j : Fin d, ∫ ω, (A n ω - L ω) i j ^ 2 ∂P ≤ ∑ _i : Fin d, ∑ _j : Fin d, ε / (d * d + 1) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hn' i j
  refine this.trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith [hε.le]

end MatrixChaos
