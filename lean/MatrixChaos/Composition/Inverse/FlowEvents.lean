module

public import MatrixChaos.Composition.Forward.Cocycle
public import MatrixChaos.Composition.Inverse.Proper
import MatrixChaos.Common.Law.Convergence
import MatrixChaos.Composition.Forward.LimitMoments
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Simultaneous cocycle and properness events for forward Euler limits -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace MatrixChaos

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {g : ℝ≥0 → ℝ}
  {F : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

omit [MeasurableSpace Ω] in
private theorem compFlow_continuous_spatial
    (hc : ∀ ω, ContinuousOn (fun p : ℝ≥0 × ℝ≥0 × E d => F p.1 p.2.1 ω p.2.2)
      {p | p.1 ≤ p.2.1}) {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) : Continuous (F s t ω) :=
  (hc ω).comp_continuous (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    (fun _ => hst)

omit [IsProbabilityMeasure P] in
private theorem compFlow_lintegral_pow_le_of_tendstoInMeasure
    {X Y : ℕ → Ω → E d} {x y : Ω → E d} {q : ℕ} {C : ℝ≥0∞}
    (hmX : ∀ n, Measurable (X n)) (hmY : ∀ n, Measurable (Y n))
    (hx : TendstoInMeasure P X atTop x) (hy : TendstoInMeasure P Y atTop y)
    (h : ∀ n, (∫⁻ ω, ‖X n ω - Y n ω‖ₑ ^ q ∂P) ≤ C) :
    ∫⁻ ω, ‖x ω - y ω‖ₑ ^ q ∂P ≤ C := by
  obtain ⟨ns, _, hns⟩ := (tendstoInMeasure_prodMk hx hy).exists_seq_tendsto_ae
  have he (ω : Ω) (hω : Tendsto (fun n => (X (ns n) ω, Y (ns n) ω)) atTop (𝓝 (x ω, y ω))) :
      liminf (fun n => ‖X (ns n) ω - Y (ns n) ω‖ₑ ^ q) atTop = ‖x ω - y ω‖ₑ ^ q :=
    (((ENNReal.continuous_pow q).comp (continuous_fst.sub continuous_snd).enorm).tendsto
      (x ω, y ω) |>.comp hω).liminf_eq
  rw [lintegral_congr_ae (hns.mono fun ω hω => (he ω hω).symm)]
  exact (lintegral_liminf_le fun n => ((hmX (ns n)).sub (hmY (ns n))).enorm.pow_const q).trans
    (liminf_le_of_frequently_le' <| (Eventually.of_forall fun n => h (ns n)).frequently)

/-- At fixed ordered times, forward Euler limits inherit the uniform displacement and
spatial increment moment bounds of the schemes. -/
theorem exists_forwardLimit_spatial_bounds (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g) {s t : ℝ≥0} (hst : s ≤ t)
    {q : ℕ} (hq : 2 ≤ q) {f : Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hlim : ∀ x, Tendsto (fun n : ℕ => eLpNorm
      (fun ω => compEulerFlow W g s t (2 ^ n) ω x - f ω x) 2 P) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ x, ∫⁻ ω, ‖f ω x - x‖ₑ ^ q ∂P ≤ ENNReal.ofReal C) ∧
      ∀ x y, ∫⁻ ω, ‖f ω x - f ω y‖ₑ ^ q ∂P ≤ ENNReal.ofReal (C * ‖x - y‖ ^ q) := by
  let V : ℝ≥0 → Ω → E d → E d := fun u ω y => -W u ω y
  let b : ℝ≥0 → ℝ≥0 → ℝ := fun a _ => Real.sqrt (g a)
  let π (n : ℕ) := gridOn s t (2 ^ n)
  let A (n : ℕ) := flowEuler V b (π n)
  have hπ (n : ℕ) : IsFlowPartition s t (π n) := isFlowPartition_gridOn hst (by positivity)
  have hsingle : IsFlowPartition s s [s] := ⟨rfl, rfl, List.pairwise_singleton _ _⟩
  obtain ⟨B, hB⟩ := forward_bounded_multiplier hg t
  obtain ⟨C, hC⟩ := exists_forwardEuler_moment_bounds hd hQ hW t B hq
  let D := (C : ℝ) * (1 + dist t s ^ ((q : ℝ) / 2))
  have hD : 0 ≤ D := by positivity
  have hmA (n : ℕ) (x : E d) : Measurable fun ω => A n ω x := by
    let h := hW.isFlowDriver_forward hd hQ s t
    exact (h.measurable_flowEuler_band le_rfl (fun _ => (hπ n).mem_Icc)).comp
      ((measurable_id'' (h.le t)).prodMk measurable_const)
  have ht (x : E d) : TendstoInMeasure P (fun n ω => A n ω x) atTop (fun ω => f ω x) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero ((hlim x).congr fun n => ?_)
    rw [compEulerFlow_eq_flowEuler W g s t _ (by positivity)]
    rfl
  have he (n : ℕ) (x y : E d) := hC hB le_rfl hst le_rfl hsingle (hπ n) x y
  refine ⟨D, hD, fun x => ?_, fun x y => ?_⟩
  · refine compFlow_lintegral_pow_le_of_tendstoInMeasure (Y := fun _ _ => x) (fun n => hmA n x)
      (fun _ => measurable_const) (ht x) ?_ fun n => ?_
    · exact fun ε hε => by simp [not_le_of_gt hε]
    · have h' := (he n x x).1
      simp only [List.singleton_append, List.cons_head?_tail (hπ n).1, flowEuler_singleton, id_eq] at h'
      refine ((le_add_of_nonneg_right zero_le).trans h').trans ?_
      rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity),
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by dsimp [D]; nlinarith [C.coe_nonneg])
  · refine compFlow_lintegral_pow_le_of_tendstoInMeasure (fun n => hmA n x)
      (fun n => hmA n y) (ht x) (ht y) fun n => ?_
    refine ((le_add_of_nonneg_right zero_le).trans (he n x y).2.2.1).trans ?_
    rw [edist_dist, dist_eq_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right C.coe_nonneg (le_add_of_nonneg_right (by positivity))) (by positivity))

/-- A continuous forward Euler limit at fixed ordered times is proper almost surely. -/
theorem compFlow_ae_isProperMap_of_dyadic (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g) {s t : ℝ≥0} (hst : s ≤ t)
    {f : Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hm : ∀ x, Measurable fun ω => f ω x) (hc : ∀ ω, Continuous (f ω))
    (hlim : ∀ x, Tendsto (fun n : ℕ => eLpNorm
      (fun ω => compEulerFlow W g s t (2 ^ n) ω x - f ω x) 2 P) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, IsProperMap (f ω) := by
  obtain ⟨_, hC, hdisp, hspace⟩ :=
    exists_forwardLimit_spatial_bounds hd hQ hW hg hst (q := d + 2) (by omega) hlim
  exact compFlow_ae_isProperMap hC hm hc hdisp hspace

/-- The diagonal identity and cocycle of a forward version hold simultaneously at all ordered
times and points, by continuity and a countable dense subset. -/
theorem compFlow_ae_diag_and_cocycle (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g)
    (hm : ∀ s t x, Measurable fun ω => F s t ω x)
    (hc : ∀ ω, ContinuousOn
      (fun p : ℝ≥0 × ℝ≥0 × EuclideanSpace ℝ (Fin d) => F p.1 p.2.1 ω p.2.2) {p | p.1 ≤ p.2.1})
    (hl : ∀ s t, s ≤ t → ∀ x, Tendsto (fun n : ℕ => eLpNorm
      (fun ω => compEulerFlow W g s t (2 ^ n) ω x - F s t ω x) 2 P) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, (∀ s, F s s ω = id) ∧
      ∀ r s t, r ≤ s → s ≤ t → F r t ω = F s t ω ∘ F r s ω := by
  have diag (s : ℝ≥0) (x : E d) : ∀ᵐ ω ∂P, F s s ω x = x := by
    have he (n : ℕ) (ω : Ω) : compEulerFlow W g s s n ω = id := by
      unfold compEulerFlow
      apply List.foldl_fixed'
      intro j
      simp only [tsub_self, mul_zero, zero_div, add_zero, sub_self, smul_zero, sub_zero]
      rfl
    have h := tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero (hl s s le_rfl x)
    simp only [he, id_eq] at h
    exact tendstoInMeasure_ae_unique h (fun ε hε => by simp [not_le_of_gt hε])
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (ℝ≥0 × E d)
  let S : Set (ℝ≥0 × ℝ≥0 × ℝ≥0 × E d) := {p | p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2.1}
  obtain ⟨T, hTc, hTd⟩ := TopologicalSpace.exists_countable_dense S
  have hD := (ae_ball_iff hDc).2 fun p _ => diag p.1 p.2
  have hT := (ae_ball_iff hTc).2 fun p _ =>
    compFlow_flowProperty_ae hd hQ hW hg (fun s t x _ => hm s t x)
      (fun _ _ hst => compFlow_continuous_spatial hc hst)
      (fun s t x hst => hl s t hst x) p.2.1 p.2.2 p.1.2.2.2
  filter_upwards [hD, hT] with ω hdiag hcomp
  refine ⟨fun s => ?_, fun r s t hrs hst => ?_⟩
  · have h : Continuous (fun p : ℝ≥0 × E d => F p.1 p.1 ω p.2) :=
      (hc ω).comp_continuous (continuous_fst.prodMk (continuous_fst.prodMk continuous_snd))
        (fun _ => le_rfl)
    exact funext fun x => congrFun (Continuous.ext_on hDd h continuous_snd hdiag) (s, x)
  · let rtx (p : S) : ℝ≥0 × ℝ≥0 × E d := (p.1.1, p.1.2.2.1, p.1.2.2.2)
    let rsx (p : S) : ℝ≥0 × ℝ≥0 × E d := (p.1.1, p.1.2.1, p.1.2.2.2)
    have h₁ : Continuous (fun p : S => F p.1.1 p.1.2.2.1 ω p.1.2.2.2) :=
      (hc ω).comp_continuous (f := rtx) (by fun_prop) (fun p => p.2.1.trans p.2.2)
    have h₂ : Continuous (fun p : S => F p.1.1 p.1.2.1 ω p.1.2.2.2) :=
      (hc ω).comp_continuous (f := rsx) (by fun_prop) (fun p => p.2.1)
    have h₃ : Continuous (fun p : S => F p.1.2.1 p.1.2.2.1 ω (F p.1.1 p.1.2.1 ω p.1.2.2.2)) :=
      (hc ω).comp_continuous
        (f := fun p : S => (p.1.2.1, p.1.2.2.1, F p.1.1 p.1.2.1 ω p.1.2.2.2))
        ((by fun_prop : Continuous fun p : S => p.1.2.1).prodMk
          ((by fun_prop : Continuous fun p : S => p.1.2.2.1).prodMk h₂)) (fun p => p.2.2)
    exact funext fun x => congrFun (Continuous.ext_on hTd h₁ h₃ hcomp) ⟨(r, s, t, x), hrs, hst⟩

end MatrixChaos
