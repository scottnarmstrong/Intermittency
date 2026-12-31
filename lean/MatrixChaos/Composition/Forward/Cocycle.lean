module

public import MatrixChaos.Composition.Forward.Limit
import MatrixChaos.Common.FieldLaw.Freezing
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # The fixed-point forward flow property

The second Euler composition can be evaluated at the first composition's
terminal point. The point is measurable for the past band, and the second
composition and its continuous limit are measurable for the future band.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MatrixChaos

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {g : ℝ≥0 → ℝ}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

omit [IsProbabilityMeasure P] in
private theorem forward_measurable_band (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) {s t : ℝ≥0} (hst : s ≤ t)
    (hm : ∀ x, Measurable (fun ω => φ s t ω x))
    (hc : ∀ ω, Continuous (φ s t ω))
    (hl : ∀ x, Tendsto (fun n : ℕ => eLpNorm
      (fun ω => compEulerFlow W g s t (2 ^ n) ω x - φ s t ω x) 2 P) atTop (𝓝 0)) :
    @Measurable (Ω × E d) (E d) (.prod (compSigma P W s t) inferInstance) _
      (fun p => φ s t p.1 p.2) := by
  let h := hW.isFlowDriver_forward hd hQ s t
  let : MeasurableSpace Ω := compSigma P W s t
  refine (measurable_uncurry_of_continuous_of_measurable
    (u := fun x ω => φ s t ω x) hc fun x => ?_).comp measurable_swap
  refine measurable_compSigma_of_tendstoInMeasure hW (fun n => ?_) (hm x)
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) (hl x))
  rw [compEulerFlow_eq_flowEuler _ _ _ _ _ (by positivity)]
  exact (h.measurable_flowEuler_band le_rfl (fun _ => mem_Icc_of_mem_gridOn hst)).comp
    (measurable_id.prodMk measurable_const)

private theorem forward_freeze_sq {A B : Ω → E d → E d} {Y : Ω → E d} {𝒢 ℋ : MeasurableSpace Ω}
    (h𝒢 : 𝒢 ≤ mΩ) (hℋ : ℋ ≤ mΩ) (hind : Indep ℋ 𝒢 P) (hY : Measurable[𝒢] Y)
    (hA : @Measurable (Ω × E d) (E d) (.prod ℋ inferInstance) _ (Function.uncurry A))
    (hB : @Measurable (Ω × E d) (E d) (.prod ℋ inferInstance) _ (Function.uncurry B))
    (c : ℝ≥0∞) (hb : ∀ x, eLpNorm (fun ω => A ω x - B ω x) 2 P ≤ c) :
    eLpNorm (fun ω => A ω (Y ω) - B ω (Y ω)) 2 P ≤ c := by
  have hm : @Measurable Ω (E d) mΩ _ (fun ω => A ω (Y ω) - B ω (Y ω)) :=
    (hA.sub hB).comp ((measurable_id'' hℋ).prodMk (hY.mono h𝒢 le_rfl))
  have hmx (x : E d) : @Measurable Ω (E d) mΩ _ (fun ω => A ω x - B ω x) :=
    (hA.sub hB).comp ((measurable_id'' hℋ).prodMk measurable_const)
  have he {f : Ω → E d} (hf : @Measurable Ω (E d) mΩ _ f) :
      (eLpNorm f 2 P) ^ (2 : ℝ) = ∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℝ) ∂P := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hf.aestronglyMeasurable
  have hh : @Measurable (E d × Ω) ℝ≥0∞ (.prod inferInstance ℋ) _
      (fun p => ‖A p.2 p.1 - B p.2 p.1‖ₑ ^ (2 : ℝ)) :=
    ((hA.sub hB).comp measurable_swap).enorm.pow_const _
  have hid : @Measurable Ω Ω mΩ ℋ id := measurable_id'' hℋ
  have hi : Indep (MeasurableSpace.comap id ℋ) 𝒢 P := by simpa only [MeasurableSpace.comap_id] using hind
  have hf := lintegral_comp_indep_eq
    (h := fun p : E d × Ω => ‖A p.2 p.1 - B p.2 p.1‖ₑ ^ (2 : ℝ)) h𝒢 hY hid hi hh
  dsimp only [id] at hf
  rw [← ENNReal.rpow_le_rpow_iff (show (0 : ℝ) < 2 by norm_num), he hm, hf]
  calc
    _ ≤ ∫⁻ _ : Ω, c ^ (2 : ℝ) ∂P := lintegral_mono fun ω => by
      exact (he (hmx (Y ω))).symm.trans_le (ENNReal.rpow_le_rpow (hb (Y ω)) (by norm_num))
    _ = _ := by simp

/-- At fixed times and a fixed starting point, the Euler limits compose almost surely. -/
theorem compFlow_flowProperty_ae (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g)
    (hm : ∀ s t x, s ≤ t → Measurable (fun ω => φ s t ω x))
    (hc : ∀ s t, s ≤ t → ∀ ω, Continuous (φ s t ω))
    (hl : ∀ s t x, s ≤ t → Tendsto (fun n : ℕ => eLpNorm
      (fun ω => compEulerFlow W g s t (2 ^ n) ω x - φ s t ω x) 2 P) atTop (𝓝 0))
    {r s t : ℝ≥0} (hrs : r ≤ s) (hst : s ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂P, φ r t ω x = φ s t ω (φ r s ω x) := by
  let V : ℝ≥0 → Ω → E d → E d := fun u ω y => -W u ω y
  let κ : ℝ≥0 → ℝ := fun u => Real.sqrt (g u)
  let b : ℝ≥0 → ℝ≥0 → ℝ := fun u _ => κ u
  let π (n : ℕ) := gridOn r s (n + 1)
  let ρ (n : ℕ) := gridOn s t (n + 1)
  let Y (n : ℕ) (ω : Ω) := flowEuler V b (π n) ω x
  let A (n : ℕ) := flowEuler V b (ρ n)
  have hκ : Continuous κ := Real.continuous_sqrt.comp hg
  have hb (a a' : ℝ≥0) (haa' : a ≤ a') : ∃ τ ∈ Icc a a', b a a' = κ τ :=
    ⟨a, ⟨le_rfl, haa'⟩, rfl⟩
  let h₁ := hW.isFlowDriver_forward hd hQ r s
  let h₂ := hW.isFlowDriver_forward hd hQ s t
  have hπ (n : ℕ) : IsFlowPartition r s (π n) := isFlowPartition_gridOn hrs n.succ_pos
  have hρ (n : ℕ) : IsFlowPartition s t (ρ n) := isFlowPartition_gridOn hst n.succ_pos
  have hmπ := tendsto_mesh_gridOn (tendsto_add_atTop_nat 1) r s
  have hmρ := tendsto_mesh_gridOn (tendsto_add_atTop_nat 1) s t
  have hym (n : ℕ) : Measurable[compSigma P W r s] (Y n) :=
    (h₁.measurable_flowEuler_band le_rfl (fun _ => (hπ n).mem_Icc)).comp
      (measurable_id.prodMk measurable_const)
  have ham (n : ℕ) : @Measurable (Ω × E d) (E d) (.prod (compSigma P W s t) inferInstance) _
      (Function.uncurry (A n)) := h₂.measurable_flowEuler_band le_rfl (fun _ => (hρ n).mem_Icc)
  have hφm := forward_measurable_band hd hQ hW hst
    (fun y => hm s t y hst) (hc s t hst) (fun y => hl s t y hst)
  have hy : TendstoInMeasure P Y atTop (fun ω => φ r s ω x) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
      (tendsto_flowEuler_forward_of_dyadic hd hQ hW hg hrs x (hl r s x hrs)
        atTop π (.of_forall hπ) hmπ)
  have hab : TendstoInMeasure P (fun n ω => A n ω (Y n ω)) atTop (fun ω => φ r t ω x) := by
    refine (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
      (tendsto_flowEuler_forward_of_dyadic hd hQ hW hg (hrs.trans hst) x
        (hl r t x (hrs.trans hst)) atTop (fun n => π n ++ (ρ n).tail)
        (.of_forall fun n => (hπ n).split_append (hρ n))
        (flowPartition_tendsto_mesh_split_append hπ hρ hmπ hmρ))).congr_left ?_
    exact fun n => .of_forall fun ω => congrFun (flowEuler_append (hπ n).2.1 (hρ n).1 ω) x
  have hdiff : TendstoInMeasure P (fun n ω => A n ω (Y n ω) - φ s t ω (Y n ω))
      atTop (fun _ => 0) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) ?_
    simp only [Pi.sub_def, sub_zero]
    obtain ⟨C, hC0, hC⟩ := flowDriver_eLpNorm_sub_limit_le h₂ hκ hb (q := 2) le_rfl
    refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
    obtain ⟨e, he, heδ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hδ
    let ε : ℝ := (e : ℝ) / (C + 1)
    have hε : 0 < ε := div_pos (by exact_mod_cast he) (by positivity)
    have hu := isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ≥0) t)
      hκ.continuousOn
    obtain ⟨η, hη, hη'⟩ := Metric.uniformContinuousOn_iff_le.1 hu (ε / 2) (by positivity)
    filter_upwards [hmρ.eventually_le_const hη,
      hmρ.eventually_le_const (show (0 : ℝ) < ε ^ 2 / 2 by positivity)] with n hn hn'
    have hroot : Real.sqrt (mesh (ρ n) + (ε / 2) ^ 2) ≤ ε := by
      rw [Real.sqrt_le_left hε.le]
      linear_combination hn' + (1 / 4 : ℝ) * sq_nonneg ε
    refine (forward_freeze_sq (h₁.le _) (h₂.le _) (hW.indep_compSigma_bands r s t)
      (hym n) (ham n) hφm (ENNReal.ofReal (C * ε)) fun y => ?_).trans ?_
    · have hlim := tendsto_flowEuler_forward_of_dyadic hd hQ hW hg hst y (hl s t y hst)
        atTop ρ (.of_forall hρ) hmρ
      have hh := hC s t le_rfl le_rfl y (φ s t · y) (hm s t y hst).aestronglyMeasurable
        atTop ρ (.of_forall hρ) hmρ (by exact_mod_cast hlim) (ρ n) (hρ n) (ε / 2)
        (fun u hu v hv huv => by
          rw [← Real.dist_eq]
          exact hη' u ⟨zero_le, hu⟩ v ⟨zero_le, hv⟩ (huv.trans hn))
      exact (by exact_mod_cast hh : eLpNorm _ 2 P ≤ _).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hroot hC0))
    · have hεe : C * ε ≤ e := by
        dsimp only [ε]
        rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < C + 1)]
        nlinarith only [show (0 : ℝ) ≤ e by positivity]
      exact ((ENNReal.ofReal_le_ofReal hεe).trans_eq ENNReal.ofReal_coe_nnreal).trans heδ.le
  obtain ⟨a, ha, ha'⟩ := hab.exists_seq_tendsto_ae
  obtain ⟨c, hc', hc''⟩ := (hy.comp ha.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨k, hk, hk'⟩ := (hdiff.comp (ha.comp hc').tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [ha', hc'', hk'] with ω h₁ω h₂ω h₃ω
  have h₄ω := ((hc s t hst ω).tendsto _).comp (h₂ω.comp hk.tendsto_atTop)
  have h₅ω := ((h₁ω.comp hc'.tendsto_atTop).comp hk.tendsto_atTop).sub h₄ω
  have hEq := tendsto_nhds_unique h₅ω h₃ω
  exact sub_eq_zero.mp hEq

end MatrixChaos
