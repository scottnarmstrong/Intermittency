module

public import QuenchedIntermittency.Separation.DirField.Average
import QuenchedIntermittency.Separation.Direction.Continuity
import QuenchedIntermittency.Separation.Direction.Fubini
import QuenchedIntermittency.Separation.Direction.Moments
import AnomalousScaling.Fresh.Cov.CubeMoments
import AnomalousScaling.Prelim.CountGeo.Paths

/-! # The variable `X = Ψ_{□_{r₀}}(0)_{11}` is a limit of ball averages (`08-separation.tex:42-46`)

The ball averages `|S|⁻¹ ∫_S Ψ_U(x)_{11} dx` of `Average.lean` converge to `Ψ_U(0)_{11}` in `L²`: for
`Z` the difference, Fubini and the increment bound (e.fr.incr) of AZ, `06-fresh.tex:24-27`,
give `E[Z²] ≤ C η (E[Z²])^{1/2}`, with `η` the modulus of continuity of `Ψ_U` on `S`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02 Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling AnomalousScaling.Fresh
open scoped Real

namespace QuenchedIntermittency.Separation

variable {d : ℕ} [NeZero d]

/-- The variable `X_{r₀} = Ψ_{□_{r₀}}(0)_{11}` of the shell `j` (`08-separation.tex:46`). -/
@[expose] noncomputable def qidirB_X (r₀ : ℤ) (j : ShellField d) : ℝ :=
  oneShellMatrix (cube_isDomain (0 : Vec d) r₀) j 0 0 0

/-- The ball averages of `Ψ_{□_{r₀}}_{11}` are `L²`-close to `X_{r₀}` where `Ψ` is nearly constant. -/
theorem qidirB_average_sq_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (Mg : ABKModel d) (γ c : ℝ), IsShellModel Mg γ c →
      IsCentredGaussianProcess qicm_coord Mg.P.toMeasure → ∀ (r₀ : ℤ) {S : Set (Vec d)},
      MeasurableSet S → S ⊆ cube (0 : Vec d) r₀ → 0 < volume S → volume S < ⊤ → ∀ {η : ℝ},
      (∀ x ∈ S, Real.sqrt (vecNormSq (x - 0)) *
        (1 + log⁺ (1 / Real.sqrt (vecNormSq (x - 0)))) ≤ η) →
      Real.sqrt (∫ j, ((volume S).toReal⁻¹ * (∫ x in S, oneShellMatrix (cube_isDomain (0 : Vec d) r₀) j x 0 0) -
        qidirB_X r₀ j) ^ 2 ∂(ShellField.zeroShellLaw Mg.P).toMeasure) ≤ C * η := by
  obtain ⟨C, hC, hinc⟩ := qidir_exists_expect_increment.{0} d
  obtain ⟨B1, hB1, hB1b⟩ := qidir_exists_psi_sq.{0} d
  refine ⟨C, hC, fun Mg γ c hM hg r₀ S hS hSU hS0 hSfin η hη ↦ ?_⟩
  set P := Mg.P.toMeasure with hP
  set μ₀ := (ShellField.zeroShellLaw Mg.P).toMeasure with hμ₀
  have hU := cube_isDomain (0 : Vec d) r₀
  have h0U : (0 : Vec d) ∈ cube (0 : Vec d) r₀ := by
    rw [mem_cube_iff_norm_sub_lt, sub_zero, norm_zero]
    positivity
  have hmp : MeasurePreserving (fun ω : ℤ → ShellField d ↦ ω 0) P μ₀ :=
    ⟨measurable_pi_apply 0, rfl⟩
  have hvS : (volume S).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hS0.ne', hSfin.ne⟩
  have hvS0 : 0 < (volume S).toReal := ENNReal.toReal_pos hS0.ne' hSfin.ne
  set κ : ℝ := (volume S).toReal⁻¹ with hκ
  set F : Vec d → (ℤ → ShellField d) → ℝ := fun x ω ↦ oneShellMatrix hU (ω 0) x 0 0 with hF
  have hFm : Measurable (Function.uncurry F) := measurable_uncurry_oneShellMatrix_coordinate r₀ 0 0
  have hFb : ∀ x ∈ cube (0 : Vec d) r₀, MemLp (F x) 2 P ∧ (∫ ω, F x ω ^ 2 ∂P) ≤ B1 :=
    fun x hx ↦ hB1b Mg γ c hM (g := fun ω ↦ ω) measurable_id (by simp [hP]) r₀ x hx 0 0
  obtain ⟨hA, -, hAm⟩ := qidirB_average_mem_gaussianSpace Mg hg hU hS hSU 0 0
  have hAm' : Measurable fun j : ShellField d ↦ ∫ x in S, oneShellMatrix hU j x 0 0 :=
    hAm.mono (iSup₂_le fun y _ ↦ (ShellField.measurable_eval y).comap_le) le_rfl
  set Z : (ℤ → ShellField d) → ℝ := fun ω ↦ κ * (∫ x in S, F x ω) - F 0 ω with hZdef
  have hZm : Measurable Z := ((hAm'.comp (measurable_pi_apply 0)).const_mul κ).sub
    ((measurable_oneShellMatrix hU h0U 0 0).comp (measurable_pi_apply 0))
  have hZ : MemLp Z 2 P := ((hA.comp_measurePreserving hmp).const_mul κ).sub (hFb 0 h0U).1
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hSfin.ne
  set B : ℝ := max B1 (∫ ω, Z ω ^ 2 ∂P) with hB
  obtain ⟨hfub1, hfub⟩ := qidir_fubini (ν := volume.restrict S) (P := P) (F := F) hFm (B := B)
    ((ae_restrict_of_forall_mem hS fun x hx ↦ hFb x (hSU hx)).mono fun x hx ↦
      ⟨hx.1, hx.2.trans (le_max_left _ _)⟩) hZm hZ (le_max_right _ _) (v := fun _ ↦ 1)
      measurable_const (integrable_const 1)
  simp only [one_mul] at hfub hfub1
  have hint : Integrable (fun x ↦ ∫ ω, F x ω * Z ω ∂P) (volume.restrict S) := by
    simpa only [one_mul] using hfub1.integral_prod_left
  set s : ℝ := Real.sqrt (∫ ω, Z ω ^ 2 ∂P) with hs
  have hηnn : 0 ≤ η := by
    obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero hS0.ne'
    refine le_trans ?_ (hη x hx)
    have := Real.posLog_nonneg (x := 1 / Real.sqrt (vecNormSq (x - 0)))
    positivity
  -- the pointwise increment bound
  have hbd : ∀ x ∈ S, |(∫ ω, F x ω * Z ω ∂P) - ∫ ω, F 0 ω * Z ω ∂P| ≤ C * η * s := fun x hx ↦ by
    refine (hinc Mg γ c hM (g := fun ω ↦ ω) measurable_id (by simp [hP]) r₀ x 0 (hSU hx) h0U hZ
      0 0).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hη x hx) hC.le) (Real.sqrt_nonneg _)
  have hsq : ∫ ω, Z ω ^ 2 ∂P ≤ C * η * s := by
    have hG : MemLp (fun ω ↦ ∫ x in S, F x ω) 2 P := hA.comp_measurePreserving hmp
    have e0 : (∫ ω, F 0 ω * Z ω ∂P) = κ * ∫ x in S, (∫ ω, F 0 ω * Z ω ∂P) := by
      rw [setIntegral_const, Measure.real, smul_eq_mul, hκ, ← mul_assoc, inv_mul_cancel₀ hvS, one_mul]
    have e1 : ∫ ω, Z ω ^ 2 ∂P = κ * ∫ x in S, ((∫ ω, F x ω * Z ω ∂P) - ∫ ω, F 0 ω * Z ω ∂P) := by
      calc ∫ ω, Z ω ^ 2 ∂P
          = ∫ ω, (κ * ((∫ x in S, F x ω) * Z ω) - F 0 ω * Z ω) ∂P := by
            refine integral_congr_ae (.of_forall fun ω ↦ ?_)
            simp only [hZdef, pow_two]
            ring
        _ = κ * ∫ ω, (∫ x in S, F x ω) * Z ω ∂P - ∫ ω, F 0 ω * Z ω ∂P := by
            have h1 : Integrable (fun ω ↦ κ * ((∫ x in S, F x ω) * Z ω)) P :=
              (hG.integrable_mul hZ).const_mul κ
            have h2 : Integrable (fun ω ↦ F 0 ω * Z ω) P := (hFb 0 h0U).1.integrable_mul hZ
            rw [integral_sub h1 h2, integral_const_mul]
        _ = κ * (∫ x in S, (∫ ω, F x ω * Z ω ∂P)) - κ * (∫ x in S, (∫ ω, F 0 ω * Z ω ∂P)) := by
            rw [hfub]
            linarith only [e0]
        _ = _ := by
            rw [integral_sub hint (integrable_const (∫ ω, F 0 ω * Z ω ∂P)), mul_sub]
    rw [e1]
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := S) (C := C * η * s) hSfin
      (f := fun x ↦ (∫ ω, F x ω * Z ω ∂P) - ∫ ω, F 0 ω * Z ω ∂P) (fun x hx ↦ hbd x hx)
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_of_pos (inv_pos.2 hvS0)]
    rw [Real.norm_eq_abs, Measure.real] at this
    calc κ * |∫ x in S, ((∫ ω, F x ω * Z ω ∂P) - ∫ ω, F 0 ω * Z ω ∂P)|
        ≤ κ * ((volume S).toReal * (C * η * s)) :=
          mul_le_mul_of_nonneg_left (this.trans_eq (mul_comm _ _)) (inv_pos.2 hvS0).le
      _ = C * η * s := by rw [hκ, ← mul_assoc, inv_mul_cancel₀ hvS, one_mul]
  have hs2 : s ^ 2 ≤ C * η * s := by
    rw [hs, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact hsq
  have hsle : s ≤ C * η := by
    rcases (Real.sqrt_nonneg (∫ ω, Z ω ^ 2 ∂P)).eq_or_lt with h0 | hpos
    · rw [← hs] at h0
      rw [← h0]
      positivity
    · rw [← hs] at hpos
      nlinarith only [hs2, hpos]
  have hconv : ∫ j, ((volume S).toReal⁻¹ * (∫ x in S, oneShellMatrix hU j x 0 0) - qidirB_X r₀ j) ^ 2 ∂μ₀
      = ∫ ω, Z ω ^ 2 ∂P := by
    have hm : Measurable fun j : ShellField d ↦
        ((volume S).toReal⁻¹ * (∫ x in S, oneShellMatrix hU j x 0 0) - qidirB_X r₀ j) ^ 2 :=
      Measurable.pow_const (f := fun j : ShellField d ↦ κ * (∫ x in S, oneShellMatrix hU j x 0 0) - qidirB_X r₀ j)
        ((hAm'.const_mul κ).sub (measurable_oneShellMatrix hU h0U 0 0)) 2
    rw [← hmp.map_eq, integral_map hmp.aemeasurable hm.aestronglyMeasurable]
    rfl
  rw [hconv]
  exact hsle

omit [NeZero d] in
/-- The balls `B(0, ε/(n+1))` shrink to `0`. -/
private theorem qidirB_eventually_ball_sub {ε : ℝ} (hε : 0 < ε) {V : Set (Vec d)}
    (hV : V ∈ 𝓝 (0 : Vec d)) : ∀ᶠ n : ℕ in atTop, Metric.ball (0 : Vec d) (ε / (n + 1)) ⊆ V := by
  obtain ⟨ρ, hρ, hρV⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hρ hε)
  filter_upwards [eventually_ge_atTop N] with n hn
  refine (Metric.ball_subset_ball ?_).trans hρV
  have h1 : (1 : ℝ) / (n + 1) ≤ 1 / (N + 1) := one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hn 1)
  calc ε / (n + 1) = ε * (1 / (n + 1)) := by ring
    _ ≤ ε * (ρ / ε) := mul_le_mul_of_nonneg_left (h1.trans hN.le) hε.le
    _ = ρ := by field_simp

/-- **`X_{r₀}` lies in the Gaussian space of the shell** `g_0` (`08-separation.tex:42-46`):
`X = Ψ_{□_{r₀}}(0)_{11}` is square integrable, is the `L²` limit of finite-range linear functionals (ball
averages), and depends measurably on the values of the shell on `closure □_{r₀}`. -/
theorem qidirB_mem_gaussianSpace (Mg : ABKModel d) {γ c : ℝ} (hM : IsShellModel Mg γ c)
    (hg : IsCentredGaussianProcess qicm_coord Mg.P.toMeasure) (r₀ : ℤ) :
    ∃ hX : MemLp (qidirB_X (d := d) r₀) 2 (ShellField.zeroShellLaw Mg.P).toMeasure,
      hX.toLp _ ∈ qicm_gaussianSpace qicm_shellCoord (ShellField.zeroShellLaw Mg.P).toMeasure ∧
      Measurable[⨆ y ∈ closure (cube (0 : Vec d) r₀),
          MeasurableSpace.comap (fun g : ShellField d ↦ g y) inferInstance] (qidirB_X (d := d) r₀) := by
  obtain ⟨C, hC, hlim⟩ := qidirB_average_sq_le d
  obtain ⟨B1, -, hB1b⟩ := qidir_exists_psi_sq.{0} d
  set μ₀ := (ShellField.zeroShellLaw Mg.P).toMeasure with hμ₀
  have hU := cube_isDomain (0 : Vec d) r₀
  have h0U : (0 : Vec d) ∈ cube (0 : Vec d) r₀ := by
    rw [mem_cube_iff_norm_sub_lt, sub_zero, norm_zero]
    positivity
  have hmp : MeasurePreserving (fun ω : ℤ → ShellField d ↦ ω 0) Mg.P.toMeasure μ₀ :=
    ⟨measurable_pi_apply 0, rfl⟩
  have hXm : Measurable (qidirB_X (d := d) r₀) := measurable_oneShellMatrix hU h0U 0 0
  have hX : MemLp (qidirB_X (d := d) r₀) 2 μ₀ := by
    rw [← hmp.map_eq]
    exact (memLp_map_measure_iff hXm.aestronglyMeasurable hmp.aemeasurable).2
      (hB1b Mg γ c hM (g := fun ω ↦ ω) measurable_id (by simp) r₀ 0 h0U 0 0).1
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU.1 0 h0U
  set S : ℕ → Set (Vec d) := fun n ↦ Metric.ball (0 : Vec d) (ε / (n + 1)) with hS
  have hSU : ∀ n, S n ⊆ cube (0 : Vec d) r₀ := fun n ↦
    (Metric.ball_subset_ball (div_le_self hε.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))).trans hεU
  have hSpos : ∀ n, 0 < volume (S n) := fun n ↦ Metric.measure_ball_pos _ _ (by positivity)
  have hSfin : ∀ n, volume (S n) < ⊤ := fun n ↦ measure_ball_lt_top
  have hAn := fun n ↦ qidirB_average_mem_gaussianSpace Mg hg hU (S := S n) measurableSet_ball (hSU n) 0 0
  set κ : ℕ → ℝ := fun n ↦ (volume (S n)).toReal⁻¹ with hκ
  set A : ℕ → ShellField d → ℝ := fun n j ↦ κ n * ∫ x in S n, oneShellMatrix hU j x 0 0 with hA
  have hAmem : ∀ n, ∃ h : MemLp (A n) 2 μ₀, h.toLp _ ∈ qicm_gaussianSpace qicm_shellCoord μ₀ ∧
      Measurable[⨆ y ∈ closure (cube (0 : Vec d) r₀),
        MeasurableSpace.comap (fun g : ShellField d ↦ g y) inferInstance] (A n) := fun n ↦ by
    obtain ⟨h, h1, h2⟩ := hAn n
    refine ⟨h.const_mul (κ n), ?_, h2.const_mul (κ n)⟩
    have : (h.const_mul (κ n)).toLp (A n) = κ n • h.toLp _ := (h.toLp_const_smul (κ n)).symm
    rw [this]
    exact Submodule.smul_mem _ _ h1
  have : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) r₀)) :=
    isFiniteMeasure_restrict.2 hU.2.1.measure_lt_top.ne
  -- pointwise convergence of the averages
  have hlim_pt : ∀ j : ShellField d, Tendsto (fun n ↦ A n j) atTop (𝓝 (qidirB_X (d := d) r₀ j)) := by
    intro j
    rw [Metric.tendsto_nhds]
    intro η hη
    have hcont := (continuousOn_oneShellMatrix_apply hU j 0 0).continuousAt (hU.1.mem_nhds h0U)
    obtain ⟨ρ, hρ, hρη⟩ := Metric.continuousAt_iff.1 hcont (η / 2) (half_pos hη)
    filter_upwards [qidirB_eventually_ball_sub hε (Metric.ball_mem_nhds (0 : Vec d) hρ)] with n hn
    have hint : IntegrableOn (fun x ↦ oneShellMatrix hU j x 0 0) (S n) volume :=
      IntegrableOn.mono_set ((memLp_oneShellMatrix hU j 0 0).integrable one_le_two) (hSU n)
    have : IsFiniteMeasure (volume.restrict (S n)) := isFiniteMeasure_restrict.2 (hSfin n).ne
    have hv : (volume (S n)).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨(hSpos n).ne', (hSfin n).ne⟩
    have hv0 : 0 < (volume (S n)).toReal := ENNReal.toReal_pos (hSpos n).ne' (hSfin n).ne
    have hdiff : A n j - qidirB_X (d := d) r₀ j =
        κ n * ∫ x in S n, (oneShellMatrix hU j x 0 0 - oneShellMatrix hU j 0 0 0) := by
      rw [integral_sub hint (integrable_const _), setIntegral_const, mul_sub, Measure.real, smul_eq_mul,
        hκ]
      simp only [hA, qidirB_X]
      rw [← mul_assoc _ _ (oneShellMatrix hU j 0 0 0), inv_mul_cancel₀ hv, one_mul]
    rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos (inv_pos.2 hv0)]
    have hb := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := S n) (C := η / 2)
      (f := fun x ↦ oneShellMatrix hU j x 0 0 - oneShellMatrix hU j 0 0 0) (hSfin n)
      (fun x hx ↦ (hρη (hn hx)).le)
    rw [Real.norm_eq_abs, Measure.real] at hb
    calc (volume (S n)).toReal⁻¹ * |∫ x in S n, (oneShellMatrix hU j x 0 0 - oneShellMatrix hU j 0 0 0)|
        ≤ (volume (S n)).toReal⁻¹ * ((volume (S n)).toReal * (η / 2)) :=
          mul_le_mul_of_nonneg_left (hb.trans_eq (mul_comm _ _)) (inv_pos.2 hv0).le
      _ = η / 2 := by rw [← mul_assoc, inv_mul_cancel₀ hv, one_mul]
      _ < η := half_lt_self hη
  refine ⟨hX, ?_, ?_⟩
  · -- `L²` convergence of the averages
    refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (b := atTop) ?_
      (.of_forall fun n ↦ (hAmem n).choose_spec.1)
    rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
    intro ε' hε'
    obtain ⟨δ, hδ, -, hδη⟩ := qidir_exists_small_log (ε' / (2 * C)) (by positivity)
    have hcr : Continuous fun x : Vec d ↦ Real.sqrt (vecNormSq (x - 0)) := by
      have : Continuous (vecNormSq : Vec d → ℝ) := by
        unfold vecNormSq vecDot
        fun_prop
      exact (this.comp (continuous_id.sub continuous_const)).sqrt
    have hV : {x : Vec d | Real.sqrt (vecNormSq (x - 0)) < δ} ∈ 𝓝 (0 : Vec d) :=
      hcr.continuousAt.eventually (gt_mem_nhds (by simpa [vecNormSq, vecDot] using hδ))
    filter_upwards [qidirB_eventually_ball_sub hε hV] with n hn
    have hsq := hlim Mg γ c hM hg r₀ measurableSet_ball (hSU n) (hSpos n) (hSfin n)
      (η := ε' / (2 * C)) fun x hx ↦ (hδη _ (Real.sqrt_nonneg _) (hn hx)).le
    have hnorm : ‖(hAmem n).choose.toLp (A n) - hX.toLp (qidirB_X (d := d) r₀)‖ =
        Real.sqrt (∫ j, (κ n * (∫ x in S n, oneShellMatrix hU j x 0 0) - qidirB_X (d := d) r₀ j) ^ 2
          ∂μ₀) := by
      rw [← MemLp.toLp_sub, norm_eq_sqrt_real_inner, L2.inner_def]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [((hAmem n).choose.sub hX).coeFn_toLp] with g h
      simp only [h, pow_two]
      rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), hnorm]
    refine lt_of_le_of_lt hsq ?_
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith only [hε', hC]
  · have hT : Tendsto A atTop (𝓝 (qidirB_X (d := d) r₀)) := tendsto_pi_nhds.2 hlim_pt
    have hAm2 : ∀ n, Measurable[⨆ y ∈ closure (cube (0 : Vec d) r₀),
        MeasurableSpace.comap (fun g : ShellField d ↦ g y) inferInstance] (A n) :=
      fun n ↦ (hAmem n).choose_spec.2
    exact @measurable_of_tendsto_metrizable (ShellField d) ℝ
      (⨆ y ∈ closure (cube (0 : Vec d) r₀),
        MeasurableSpace.comap (fun g : ShellField d ↦ g y) inferInstance) _ _ _ _
      A (qidirB_X (d := d) r₀) hAm2 hT

end QuenchedIntermittency.Separation
