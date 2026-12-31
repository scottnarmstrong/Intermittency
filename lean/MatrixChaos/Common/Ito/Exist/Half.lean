module

public import MatrixChaos.Common.Ito.Exist.StratOrth
public import MatrixChaos.Common.Ito.Exist.StratRem
public import MatrixChaos.Common.Ito.Exist.Ito
import MatrixChaos.Common.Euler.Defs.Driver
import MatrixChaos.Common.Law.Convergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Instances.Matrix

/-! # The Stratonovich sums of the Euler limit

`sections/01-statements.tex:95`, `sections/06-pf-brownian.tex:21` (the Stratonovich equation of `𝐇`,
`H° = e^{β²ht/2} H`). The trapezoid sum of `Z = e^{hh s/2} Y` against the grid products `Π_j` is
compared with the telescoping sum (`StratAlg`); the error splits into an orthogonal part
(`StratOrth`) and an `L¹` part (`StratRem`), both small uniformly in the refinement, and passes to
the Euler limit as in the Itô case.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open MatrixChaos.EulerL2
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {Λ : ℝ≥0} {C₀ : ℝ}
  {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}

/-- The Stratonovich sum of `e^{hh s/2} Y` on the grid, in terms of the weights `a_j`. -/
theorem itoEx_stochSum_half (Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (hh : ℝ) (t : ℝ≥0) (N : ℕ)
    (ω : Ω) :
    stochSum (1 / 2) B (fun _ _ => 1) (fun s ω => Real.exp (hh * s / 2) • Y s ω) 0 t N ω =
      ∑ l ∈ range N, itoInc B t N l ω * ((1 / 2 : ℝ) • (itoA hh t N l • Y (itoTime t N l) ω +
        itoA hh t N (l + 1) • Y (itoTime t N (l + 1)) ω)) := by
  refine sum_congr rfl fun l _ => ?_
  have e : ((1 - 1 / 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) + (1 / 2 : ℝ) • 1) = 1 := by
    rw [← add_smul]; norm_num
  simp only [itoInc, itoTime, itoA, tsub_zero, zero_add, Nat.cast_add, Nat.cast_one, e, one_mul]
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  simp only [show ∀ x : ℝ, hh / 2 * x = hh * x / 2 from fun x => by ring]
  congr 1
  module
theorem itoA_self (hh : ℝ) {t : ℝ≥0} {N : ℕ} (hN : N ≠ 0) :
    itoA hh t N N = Real.exp (hh * t / 2) := by
  rw [itoA, itoTime_self hN]
  congr 1
  ring

theorem measurable_itoStrat (h : IsEulerDriver P Λ C₀ B Sig) (hh : ℝ) (t : ℝ≥0) (N K : ℕ) :
    Measurable (itoStrat B hh t N K) := by
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have : MeasurableAdd₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableAdd₂ (Fin d → Fin d → ℝ))
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have : MeasurableMul₂ (Matrix (Fin d) (Fin d) ℝ) := inferInstance
  have : MeasurableSMul ℝ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSMul ℝ (Fin d → Fin d → ℝ))
  unfold itoStrat
  exact (Finset.measurable_sum _ fun l _ => (measurable_itoInc' h t N l).fun_mul
    ((((measurable_itoProd' h t N K l).fun_const_smul _).fun_add
      ((measurable_itoProd' h t N K (l + 1)).fun_const_smul _)).fun_const_smul _)).fun_sub
    (((measurable_itoProd' h t N K N).fun_const_smul _).fun_sub measurable_const)

/-- The split of the error into the orthogonal and the `L¹` part. -/
theorem itoStrat_split (hh : ℝ) {t : ℝ≥0} {N K : ℕ} (hN : N ≠ 0) (hK : K ≠ 0) (ω : Ω) :
    itoStrat B hh t N K ω = ∑ j ∈ range N, itoU B hh t N K j ω * itoProd B t N K j ω +
      ∑ j ∈ range N, itoV B hh t N K j ω * itoProd B t N K j ω := by
  rw [itoStrat_eq B hh hN hK ω, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => add_mul _ _ _

/-- The tail of the finite-level error: orthogonal part (Chebyshev) plus `L¹` part (Markov). -/
theorem itoStrat_measure_le [IsProbabilityMeasure P] (hh : ℝ) {t : ℝ≥0} {N K : ℕ} (hN : N ≠ 0)
    (hK : K ≠ 0) {c₁ c₂ δ₁ δ₂ : ℝ}
    (hO : (∀ a b, MemLp (fun ω => (∑ j ∈ range N, itoU B hh t N K j ω *
        itoProd B t N K j ω) a b) 2 P) ∧
      energy P (fun ω => ∑ j ∈ range N, itoU B hh t N K j ω * itoProd B t N K j ω) ≤ c₁ * δ₁)
    (hV : Integrable (fun ω => frobNorm (∑ j ∈ range N, itoV B hh t N K j ω *
        itoProd B t N K j ω)) P ∧
      ∫ ω, frobNorm (∑ j ∈ range N, itoV B hh t N K j ω * itoProd B t N K j ω) ∂P ≤ c₂ * δ₂)
    {η : ℝ} (hη : 0 < η) (i j : Fin d) :
    P {ω | η / 2 ≤ |itoStrat B hh t N K ω i j|} ≤
      ENNReal.ofReal (c₁ * δ₁ / (η / 4) ^ 2) + ENNReal.ofReal (c₂ * δ₂ / (η / 4)) := by
  have hη4 : 0 < η / 4 := by positivity
  set X₁ : Ω → Matrix (Fin d) (Fin d) ℝ := fun ω => ∑ l ∈ range N,
    itoU B hh t N K l ω * itoProd B t N K l ω with hX₁
  set X₂ : Ω → Matrix (Fin d) (Fin d) ℝ := fun ω => ∑ l ∈ range N,
    itoV B hh t N K l ω * itoProd B t N K l ω with hX₂
  have hsub : {ω | η / 2 ≤ |itoStrat B hh t N K ω i j|} ⊆
      {ω | η / 4 ≤ |X₁ ω i j|} ∪ {ω | η / 4 ≤ |frobNorm (X₂ ω)|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hcon
    rw [not_or, not_le, not_le] at hcon
    have e : itoStrat B hh t N K ω i j = X₁ ω i j + X₂ ω i j := by
      rw [itoStrat_split hh hN hK]
      rfl
    have h2 : |X₂ ω i j| ≤ |frobNorm (X₂ ω)| := by
      rw [abs_of_nonneg (frobNorm_nonneg _)]
      exact abs_apply_le_frobNorm _ _ _
    rw [e] at hω
    linarith [abs_add_le (X₁ ω i j) (X₂ ω i j), hcon.1, hcon.2]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
  · exact itoEx_measure_sq_le (hO.1 i j) (c := c₁ * δ₁) ((entry_sq_le_energy hO.1 i j).trans hO.2) hη4
  · exact itoEx_measure_abs_le hV.1 (c := c₂ * δ₂)
      (by simpa only [abs_of_nonneg (frobNorm_nonneg _)] using hV.2) hη4

/-- The finite-level errors converge almost surely, along a subsequence of refinements, to the
Stratonovich sum of the Euler limit minus `Z_t - 1`. -/
theorem itoStrat_tendsto_ae (h : IsEulerDriver P Λ C₀ B Sig) (hh : ℝ)
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hY : ∀ s ≤ Λ, TendstoInL2 P (fun n : ℕ => eulerProd B (uniformPartition s (2 ^ n))) atTop (Y s))
    {t : ℝ≥0} (ht : t ≤ Λ) {N : ℕ} (hN : 0 < N) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P, Tendsto (fun m => itoStrat B hh t N (2 ^ φ m) ω) atTop
      (𝓝 (stochSum (1 / 2) B (fun _ _ => 1) (fun s ω => Real.exp (hh * s / 2) • Y s ω)
        0 t N ω - (Real.exp (hh * t / 2) • Y t ω - 1))) := by
  obtain ⟨φ, hφ, hae⟩ := exists_ae_tendsto_itoProd h hY ht hN
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hae] with ω hω
  have e : Y (itoTime t N N) ω = Y t ω := by rw [itoTime_self hN.ne']
  rw [itoEx_stochSum_half, ← itoA_self hh hN.ne', ← e]
  simp only [itoStrat]
  have hF (D : Matrix (Fin d) (Fin d) ℝ) (a a' : ℝ) : Continuous (fun p :
      Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ =>
      D * ((1 / 2 : ℝ) • (a • p.1 + a' • p.2))) := by fun_prop
  have hG (a : ℝ) : Continuous (fun p : Matrix (Fin d) (Fin d) ℝ => a • p - 1) := by fun_prop
  have h1 : Tendsto (fun m => ∑ l ∈ range N, itoInc B t N l ω * ((1 / 2 : ℝ) •
      (itoA hh t N l • itoProd B t N (2 ^ φ m) l ω +
        itoA hh t N (l + 1) • itoProd B t N (2 ^ φ m) (l + 1) ω))) atTop
      (𝓝 (∑ l ∈ range N, itoInc B t N l ω * ((1 / 2 : ℝ) •
        (itoA hh t N l • Y (itoTime t N l) ω + itoA hh t N (l + 1) • Y (itoTime t N (l + 1)) ω)))) :=
    tendsto_finsetSum _ fun l hl => by
      have hl' := mem_range.1 hl
      have h3 := (hω l (by omega)).prodMk_nhds (hω (l + 1) (by omega))
      have h4 := (hF (itoInc B t N l ω) (itoA hh t N l) (itoA hh t N (l + 1))).continuousAt.tendsto.comp h3
      exact h4
  have h2 : Tendsto (fun m => itoA hh t N N • itoProd B t N (2 ^ φ m) N ω - 1) atTop
      (𝓝 (itoA hh t N N • Y (itoTime t N N) ω - 1)) :=
    ((hG _).tendsto _).comp (hω _ le_rfl)
  exact Filter.Tendsto.sub h1 h2

/-- **Existence for the Stratonovich equation (left products).** For a Step-1 driver `B` on `[0, Λ]`
with `E[Δ Δ] = (b - a) hh · 1` for its increments, and any version `Y` of the `L²` limits of its
dyadic Euler products, the dyadic Stratonovich sums of `Z_s = e^{hh s/2} Y_s` converge in
probability to `Z_t - 1`, entrywise. -/
theorem tendstoInMeasure_stochSum_half_left (h : IsEulerDriver P Λ C₀ B Sig) {hh : ℝ}
    (hΔ : ∀ a b : ℝ≥0, a ≤ b → b ≤ Λ → ∀ i k,
      ∫ ω, ((B b ω - B a ω) * (B b ω - B a ω)) i k ∂P =
        ((b : ℝ) - a) * (hh * (1 : Matrix (Fin d) (Fin d) ℝ) i k))
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hY : ∀ s ≤ Λ, TendstoInL2 P (fun n : ℕ => eulerProd B (uniformPartition s (2 ^ n))) atTop (Y s))
    {t : ℝ≥0} (ht : t ≤ Λ) (i j : Fin d) :
    TendstoInMeasure P (fun n ω => stochSum (1 / 2) B (fun _ _ => 1)
      (fun s ω => Real.exp (hh * s / 2) • Y s ω) 0 t (2 ^ n) ω i j) atTop
      (fun ω => (Real.exp (hh * t / 2) • Y t ω - 1) i j) := by
  have := h.isProbabilityMeasure
  rw [tendstoInMeasure_iff_norm]
  intro η hη
  rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with rfl | ht0
  · -- the degenerate interval: both sides vanish
    have h1 : Y 0 =ᵐ[P] fun _ => 1 := by
      refine (hY 0 ht).ae_eq (A := fun n : ℕ => eulerProd B (uniformPartition 0 (2 ^ n))) ?_
      refine ⟨fun a b => memLp_const _, fun a b => ?_⟩
      simp
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => (measure_mono_null ?_
      (ae_iff.1 h1)).symm)
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    intro hω1
    refine absurd hω (not_le.2 ?_)
    rw [itoEx_stochSum_half]
    simp [itoInc, itoTime, hω1]
    exact hη
  obtain ⟨c₁, hc₁, hO⟩ := itoStrat_orth h hΔ ht0 ht
  obtain ⟨c₂, hc₂, hV⟩ := itoV_sum_le h hh ht0 ht
  let δ : ℕ → ℝ := fun n => ((t / ((2 ^ n : ℕ) : ℝ≥0) : ℝ≥0) : ℝ)
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    have hN : Tendsto (fun n : ℕ => ((2 ^ n : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by decide))
    simpa [δ] using (tendsto_const_nhds (x := (t : ℝ))).div_atTop hN
  have hsq : Tendsto (fun n => Real.sqrt (δ n)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hδ0
    simpa [Function.comp_def] using this
  let b : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (c₁ * δ n / (η / 4) ^ 2) +
    ENNReal.ofReal (c₂ * Real.sqrt (δ n) / (η / 4))
  have hb0 : Tendsto b atTop (𝓝 0) := by
    have e1 := ENNReal.tendsto_ofReal ((hδ0.const_mul c₁).div_const ((η / 4) ^ 2))
    have e2 := ENNReal.tendsto_ofReal ((hsq.const_mul c₂).div_const (η / 4))
    simp only [mul_zero, zero_div, ENNReal.ofReal_zero] at e1 e2
    simpa using e1.add e2
  have hev : ∀ᶠ n in atTop, |hh / 2 * δ n| ≤ 1 := by
    have := ((hδ0.const_mul (hh / 2)).abs)
    simp only [mul_zero, abs_zero] at this
    exact (this.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => h.le
  have hbound (n : ℕ) (hx : |hh / 2 * δ n| ≤ 1) :
      P {ω | η ≤ ‖stochSum (1 / 2) B (fun _ _ => 1) (fun s ω => Real.exp (hh * s / 2) • Y s ω)
        0 t (2 ^ n) ω i j - (Real.exp (hh * t / 2) • Y t ω - 1) i j‖} ≤ b n := by
    have hN : 0 < 2 ^ n := by positivity
    obtain ⟨φ, hφ, hae⟩ := itoStrat_tendsto_ae h hh hY ht hN
    have hev : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ => M i j) :=
      (continuous_apply j).comp (continuous_apply i)
    have hZ := tendstoInMeasure_of_tendsto_ae (μ := P)
      (f := fun m ω => itoStrat B hh t (2 ^ n) (2 ^ φ m) ω i j)
      (fun m => (Measurable.comp (g := fun M : Matrix (Fin d) (Fin d) ℝ => M i j)
        ((measurable_pi_apply j).comp (measurable_pi_apply i))
        (measurable_itoStrat h hh t (2 ^ n) (2 ^ φ m))).aestronglyMeasurable)
      (g := fun ω => (stochSum (1 / 2) B (fun _ _ => 1) (fun s ω => Real.exp (hh * s / 2) • Y s ω)
          0 t (2 ^ n) ω - (Real.exp (hh * t / 2) • Y t ω - 1)) i j)
      (hae.mono fun ω hω => (hev.tendsto _).comp hω)
    have hb := itoEx_measure_le hZ hη (b := b n) fun m => ?_
    · simpa [Real.norm_eq_abs] using hb
    have hK : 0 < 2 ^ φ m := by positivity
    exact itoStrat_measure_le hh hN.ne' hK.ne' (hO hN hK hx) (hV hN hK hx) hη i j
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb0
    (Eventually.of_forall fun _ => zero_le) (hev.mono hbound)

end MatrixChaos
