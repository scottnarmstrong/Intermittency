module

public import AnomalousScaling.Frozen.Defs.solutionGrad
public import LagrangianIntermittency.Frozen.Defs.continuousSolution
public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
public import LagrangianIntermittency.Frozen.Defs.pathDissipation
public import LagrangianIntermittency.Frozen.Defs.pathIncrement
public import LagrangianIntermittency.Laws.QuadVar.Bound
import LagrangianIntermittency.Laws.QuadVar.Pointwise
import LagrangianIntermittency.Frozen.pathIncrement_martingale
import LagrangianIntermittency.Process.Quadratic.Dissipation
import LagrangianIntermittency.Paths.Measurable.Path
import LagrangianIntermittency.Paths.Measurable.Solution
import LagrangianIntermittency.PathLaw.Moments.Compare
import LagrangianIntermittency.PathLaw.Triple.Window

/-!
# Partition sums of `𝖬` for one sample of the shells (Theorem 3.18, Step 3)

For `ω ∈ Ω_♮` and almost every starting point `x ∈ □_m`, `A_t` is finite at all times, and the sum
of the squared increments of `a 𝖬` over a uniform partition of `[0, s]` differs from `a² A_s` by
more than `ε` with probability at most `4 ε⁻² 𝔼^x g`, where `g = m² a²A_s + m⁴ + a_k a²A_s`, with
`m`, `a_k` the largest increments of `a 𝖬` and `a² A` over the partition (`llqv_g`).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity MarkovProcess DivergenceFormProcess.Form
open scoped ENNReal NNReal Topology

namespace LagrangianIntermittency.PathLaw

open Laws.QuadVar

variable {d : ℕ}

/-- A martingale restricted to a measurable set of full measure, for the trace filtration; `f'` is
an adapted modification of the martingale `f`. -/
private theorem llpath2_martingale_subtype {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {S : Set Ω} (hS : MeasurableSet S) (hS1 : ∀ᵐ w ∂P, w ∈ S)
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    (𝒢 : Filtration ℝ≥0 (inferInstance : MeasurableSpace S))
    (h𝒢 : ∀ i, 𝒢 i = (ℱ i).comap Subtype.val)
    {f f' : ℝ≥0 → Ω → ℝ} (hf : Martingale f ℱ P) (hf' : ∀ t, StronglyMeasurable[ℱ t] (f' t))
    (hff : ∀ t, f' t =ᵐ[P] f t) :
    Martingale (fun t (w : S) ↦ f' t w) 𝒢 (P.comap Subtype.val) := by
  have hemb : MeasurableEmbedding (Subtype.val : S → Ω) := MeasurableEmbedding.subtype_coe hS
  have hmap : (P.comap (Subtype.val : S → Ω)).map Subtype.val = P := by
    rw [map_comap_subtype_coe hS, Measure.restrict_eq_self_of_ae_mem hS1]
  have : IsFiniteMeasure (P.comap (Subtype.val : S → Ω)) :=
    ⟨by rw [hemb.comap_apply]; exact measure_lt_top _ _⟩
  have hint (t : ℝ≥0) : Integrable (fun w : S ↦ f' t w) (P.comap Subtype.val) := by
    refine (hemb.integrable_map_iff (g := f' t)).1 ?_
    rw [hmap]
    exact (hf.integrable t).congr (hff t).symm
  have had (t : ℝ≥0) : StronglyMeasurable[𝒢 t] fun w : S ↦ f' t w := by
    rw [h𝒢]
    exact (hf' t).comp_measurable (comap_measurable _)
  refine ⟨had, fun i j hij ↦ (ae_eq_condExp_of_forall_setIntegral_eq (𝒢.le i) (hint j)
    (fun _ _ _ ↦ (hint i).integrableOn) (fun T hT _ ↦ ?_) (had i).aestronglyMeasurable).symm⟩
  rw [h𝒢] at hT
  obtain ⟨T₀, hT₀, rfl⟩ := hT
  have h (t : ℝ≥0) : ∫ w in Subtype.val ⁻¹' T₀, f' t (w : S) ∂(P.comap Subtype.val) =
      ∫ y in T₀, f t y ∂P := by
    rw [← hemb.setIntegral_map (f' t), hmap]
    exact integral_congr_ae (ae_restrict_of_ae (hff t))
  rw [h i, h j]
  exact hf.setIntegral_eq hij hT₀

/-- The sup of `|f|` over `[0, s]`, computed in `ℝ≥0∞`. -/
private theorem llpath2_iSup_abs {f : ℝ≥0 → ℝ} (hf : Continuous f) (s : ℝ≥0) {B : ℝ}
    (hB : ∀ t, |f t| ≤ B) :
    (⨆ t ≤ s, |f t|) = (⨆ t ∈ Set.Icc (0 : ℝ≥0) s, ENNReal.ofReal |f t|).toReal := by
  have h0 : 0 ≤ ⨆ t ≤ s, |f t| :=
    Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _
  have htop : (⨆ t ∈ Set.Icc (0 : ℝ≥0) s, ENNReal.ofReal |f t|) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (iSup₂_le fun t _ ↦ ENNReal.ofReal_le_ofReal (hB t))
  refine le_antisymm ?_ (ENNReal.toReal_le_of_le_ofReal h0
    (iSup₂_le fun t ht ↦ ENNReal.ofReal_le_ofReal (llqv_le_sup hf ht.2)))
  refine Real.iSup_le (fun t ↦ Real.iSup_le (fun ht ↦ ?_) ENNReal.toReal_nonneg)
    ENNReal.toReal_nonneg
  exact (ENNReal.ofReal_le_iff_le_toReal htop).1
    (le_iSup₂ (f := fun t _ ↦ ENNReal.ofReal |f t|) t ⟨zero_le, ht⟩)

/-- The second-moment bound of the partition sums and Chebyshev's inequality, when `A` is monotone
only on a set `S` of full measure. -/
private theorem llpath2_chebyshev {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    {X A Y : ℝ≥0 → Ω → ℝ} {S : Set Ω} (hS : MeasurableSet S) (hS1 : ∀ᵐ w ∂P, w ∈ S)
    (hX : Martingale X ℱ P) (hY : Martingale Y ℱ P) (hAm : ∀ t, StronglyMeasurable[ℱ t] (A t))
    (hYA : ∀ t, (fun w ↦ X t w ^ 2 - A t w) =ᵐ[P] Y t)
    (hcont : ∀ w, Continuous fun t ↦ X t w) (hmono : ∀ w ∈ S, Monotone fun t ↦ A t w)
    (hA0 : ∀ w, A 0 w = 0) (s : ℝ≥0)
    (hint : Integrable (fun w ↦ (⨆ t ≤ s, |X t w|) ^ 4 + A s w ^ 2) P) (k : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    P {w | ε < |llqv_err X A s k w|} ≤
      ENNReal.ofReal (4 / ε ^ 2) * ∫⁻ w, ENNReal.ofReal (llqv_g X A s k w) ∂P := by
  let 𝒢 : Filtration ℝ≥0 (inferInstance : MeasurableSpace S) :=
    ⟨fun i ↦ (ℱ i).comap Subtype.val, fun i j h ↦ MeasurableSpace.comap_mono (ℱ.mono h),
      fun i ↦ MeasurableSpace.comap_mono (ℱ.le i)⟩
  have hemb : MeasurableEmbedding (Subtype.val : S → Ω) := MeasurableEmbedding.subtype_coe hS
  have : IsProbabilityMeasure (P.comap (Subtype.val : S → Ω)) := ⟨by
    rw [hemb.comap_apply, Set.image_univ, Subtype.range_coe]
    exact (mem_ae_iff_prob_eq_one hS).1 hS1⟩
  have h1 : Martingale (fun t (w : S) ↦ X t w) 𝒢 (P.comap Subtype.val) :=
    llpath2_martingale_subtype hS hS1 𝒢 (fun _ ↦ rfl) hX hX.1 fun _ ↦ EventuallyEq.rfl
  have h2 : Martingale (fun t (w : S) ↦ X t w ^ 2 - A t w) 𝒢 (P.comap Subtype.val) :=
    llpath2_martingale_subtype hS hS1 𝒢 (fun _ ↦ rfl) hY
      (f' := fun t w ↦ X t w ^ 2 - A t w) (fun t ↦ ((hX.1 t).pow 2).sub (hAm t)) hYA
  have hint' : Integrable (fun w : S ↦ (⨆ t ≤ s, |X t w|) ^ 4 + A s w ^ 2)
      (P.comap Subtype.val) := by
    refine (hemb.integrable_map_iff
      (g := fun w ↦ (⨆ t ≤ s, |X t w|) ^ 4 + A s w ^ 2)).1 ?_
    rw [map_comap_subtype_coe hS]
    exact hint.restrict
  obtain ⟨hL2, hgm, hg, hle⟩ := llqv_second_moment_le 𝒢 (X := fun t (w : S) ↦ X t w)
    (A := fun t (w : S) ↦ A t w) h1 h2 (fun w ↦ hcont w) (fun w ↦ hmono w w.2)
    (fun w ↦ hA0 w) s hint' k
  set e : S → ℝ := llqv_err (fun t (w : S) ↦ X t w) (fun t (w : S) ↦ A t w) s k with he
  set q : S → ℝ := llqv_g (fun t (w : S) ↦ X t w) (fun t (w : S) ↦ A t w) s k with hq
  have hgint : Integrable q (P.comap Subtype.val) := by
    refine (hint'.const_mul 18).mono' hgm.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hg w).1]
    exact (hg w).2
  have hcheb : P.comap Subtype.val {w : S | ε < |e w|} ≤
      ENNReal.ofReal (4 / ε ^ 2) * ∫⁻ w : S, ENNReal.ofReal (q w) ∂(P.comap Subtype.val) := by
    have hε2 : ENNReal.ofReal (ε ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (pow_pos hε 2)).ne'
    have hsub : {w : S | ε < |e w|} ⊆
        {w : S | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal (e w ^ 2)} := fun w hw ↦
      ENNReal.ofReal_le_ofReal (by
        rw [← sq_abs (e w)]
        exact pow_le_pow_left₀ hε.le (le_of_lt hw) 2)
    refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div
      hL2.integrable_sq.aemeasurable.ennreal_ofReal hε2 ENNReal.ofReal_ne_top).trans ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal hL2.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hgint (ae_of_all _ fun w ↦ (hg w).1),
      ← ENNReal.ofReal_div_of_pos (pow_pos hε 2), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hle (sq_nonneg ε)
  have hset : P {w | ε < |llqv_err X A s k w|} = P.comap Subtype.val {w : S | ε < |e w|} := by
    rw [hemb.comap_apply]
    refine measure_congr (eventuallyEqSet_iff.2 (hS1.mono fun w hw ↦ ?_))
    exact ⟨fun h ↦ ⟨⟨w, hw⟩, h, rfl⟩, fun ⟨v, hv, hvw⟩ ↦ hvw ▸ hv⟩
  have hlint : ∫⁻ w : S, ENNReal.ofReal (q w) ∂(P.comap Subtype.val) =
      ∫⁻ w, ENNReal.ofReal (llqv_g X A s k w) ∂P := by
    refine (lintegral_subtype_comap hS (fun w ↦ ENNReal.ofReal (llqv_g X A s k w))).trans ?_
    rw [Measure.restrict_eq_self_of_ae_mem (s := S) hS1]
  rw [hset, ← hlint]
  exact hcheb

/-- `t ↦ a 𝖬_t` is continuous. -/
private theorem llpath2_continuous_increment {U : Set (Vec d)} {u : Vec d → ℝ} (hu : Continuous u)
    (a : ℝ) (w : ContinuousPath (Vec d)) : Continuous fun t ↦ a * pathIncrement U u t w := by
  have h1 : Continuous fun t : ℝ≥0 ↦ w (stoppedTime U t w) :=
    w.continuous.comp (llpath1_continuous_stoppedTime U w)
  have h2 : Continuous fun t : ℝ≥0 ↦ u (w (stoppedTime U t w)) := hu.comp h1
  exact continuous_const.mul (h2.sub continuous_const)

/-- The fourth power of `sup_{t ≤ s} |a 𝖬_t|` is integrable when `𝖬` is bounded. -/
private theorem llpath2_integrable_sup {U : Set (Vec d)} (hUo : IsOpen U) {u : Vec d → ℝ}
    (hu : Continuous u) (a B : ℝ) (hMpb : ∀ t p, |pathIncrement U u t p| ≤ B)
    (P : Measure (ContinuousPath (Vec d))) [IsFiniteMeasure P] (s : ℝ≥0) :
    Integrable (fun w ↦ (⨆ t ≤ s, |a * pathIncrement U u t w|) ^ 4) P := by
  have hB (w : ContinuousPath (Vec d)) (t : ℝ≥0) : |a * pathIncrement U u t w| ≤ |a| * B := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hMpb t w) (abs_nonneg _)
  have h0B (w : ContinuousPath (Vec d)) : 0 ≤ |a| * B := (abs_nonneg _).trans (hB w 0)
  have hcont (w : ContinuousPath (Vec d)) : Continuous fun t ↦ a * pathIncrement U u t w :=
    llpath2_continuous_increment hu a w
  have hm : Measurable fun w : ContinuousPath (Vec d) ↦
      pathMaxIncrement U (fun y ↦ a * u y) s w := by
    have hv : Continuous fun y ↦ a * u y := continuous_const.mul hu
    have hq : Measurable fun q : Unit × Vec d ↦ a * u q.2 := hv.measurable.comp measurable_snd
    have h := Paths.measurable_pathMaxIncrement (S := Unit) (U := U) hUo
      (u := fun _ y ↦ a * u y) hq (fun _ ↦ hv) s
    have h2 : Measurable fun w : ContinuousPath (Vec d) ↦ ((), w) := measurable_prodMk_left
    have h3 := h.comp h2
    simp only [Function.comp_def] at h3
    exact h3
  have e (w : ContinuousPath (Vec d)) : (⨆ t ≤ s, |a * pathIncrement U u t w|) =
      (pathMaxIncrement U (fun y ↦ a * u y) s w).toReal := by
    rw [llpath2_iSup_abs (hcont w) s (hB w), pathMaxIncrement]
    simp only [pathIncrement, mul_sub]
  have h0 (w : ContinuousPath (Vec d)) : 0 ≤ ⨆ t ≤ s, |a * pathIncrement U u t w| :=
    Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _
  have hle (w : ContinuousPath (Vec d)) : (⨆ t ≤ s, |a * pathIncrement U u t w|) ≤ |a| * B :=
    Real.iSup_le (fun t ↦ Real.iSup_le (fun _ ↦ hB w t) (h0B w)) (h0B w)
  have hm' : Measurable fun w : ContinuousPath (Vec d) ↦
      ⨆ t ≤ s, |a * pathIncrement U u t w| := by
    simp_rw [e]
    exact hm.ennreal_toReal
  refine Integrable.of_bound (hm'.pow_const 4).aestronglyMeasurable ((|a| * B) ^ 4)
    (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (h0 w) 4)]
  exact pow_le_pow_left₀ (h0 w) (hle w) 4

/-- The partition-sum estimate under one law `P` of the path: `a𝖬` and `(a𝖬)² − a²A` are
martingales, with `A` computed with `g`, and `g'` gives the same process as `g`. -/
private theorem llpath2_partition_aux {U : Set (Vec d)} (hUo : IsOpen U) {u : Vec d → ℝ}
    (hu : Continuous u) {g g' : Vec d → Vec d} (hg' : Measurable g') (ν a B : ℝ)
    {P : Measure (ContinuousPath (Vec d))} [IsProbabilityMeasure P]
    (hMpb : ∀ t p, |pathIncrement U u t p| ≤ B)
    (hMpx : Martingale (fun t p ↦ pathIncrement U u t p) ContinuousPath.canonicalFiltration P)
    (hMA : Martingale (fun t p ↦ pathIncrement U u t p ^ 2 - (pathDissipation U ν g t p).toReal)
      ContinuousPath.canonicalFiltration P)
    (hAg : ∀ t, ∫⁻ p, pathDissipation U ν g t p ^ 2 ∂P ≠ ⊤)
    (hxc : ∀ᵐ p ∂P, ∀ t : ℝ≥0, pathDissipation U ν g' t p = pathDissipation U ν g t p) :
    (∀ᵐ w ∂P, ∀ t, pathDissipation U ν g' t w < ⊤ ∧
      pathDissipation U ν g' t w = pathDissipation U ν g t w) ∧
    ∀ (s : ℝ≥0) (k : ℕ) (ε : ℝ), 0 < ε →
      P {w | ε < |llqv_err (fun t w ↦ a * pathIncrement U u t w)
          (fun t w ↦ a ^ 2 * (pathDissipation U ν g' t w).toReal) s k w|} ≤
        ENNReal.ofReal (4 / ε ^ 2) *
          ∫⁻ w, ENNReal.ofReal (llqv_g (fun t w ↦ a * pathIncrement U u t w)
            (fun t w ↦ a ^ 2 * (pathDissipation U ν g' t w).toReal) s k w) ∂P := by
  have hadapt := Process.ljmartB_adapted_A hUo ν hg'
  have hAm (t : ℝ≥0) : Measurable (pathDissipation U ν g' t) :=
    (hadapt.1 t).mono (ContinuousPath.canonicalFiltration.le t) le_rfl
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ≥0 → ContinuousPath (Vec d) → ℝ,
      X = fun t w ↦ a * pathIncrement U u t w := ⟨_, rfl⟩
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ≥0 → ContinuousPath (Vec d) → ℝ,
      A = fun t w ↦ a ^ 2 * (pathDissipation U ν g' t w).toReal := ⟨_, rfl⟩
  rw [← hXdef, ← hAdef]
  have hX : Martingale X ContinuousPath.canonicalFiltration P := by
    rw [hXdef]
    exact hMpx.smul a
  have hA2 (t : ℝ≥0) : ∫⁻ p, pathDissipation U ν g' t p ^ 2 ∂P ≠ ⊤ := by
    rw [lintegral_congr_ae (hxc.mono fun p hp ↦ congrArg (· ^ 2) (hp t))]
    exact hAg t
  have hfin : ∀ᵐ w ∂P, ∀ k : ℕ, pathDissipation U ν g' k w < ⊤ := by
    refine ae_all_iff.2 fun k ↦ ?_
    have h := ae_lt_top ((hAm k).pow_const 2) (hA2 k)
    exact h.mono fun w hw ↦ (ENNReal.pow_lt_top_iff.1 hw).resolve_right two_ne_zero
  obtain ⟨S, hSd⟩ : ∃ S : Set (ContinuousPath (Vec d)),
      S = {w | ∀ k : ℕ, pathDissipation U ν g' k w < ⊤} := ⟨_, rfl⟩
  have hSm : MeasurableSet S := by
    have e : S = ⋂ k : ℕ, {w | pathDissipation U ν g' k w < ⊤} := by
      ext w; simp [hSd]
    rw [e]
    exact MeasurableSet.iInter fun k ↦ measurableSet_lt (hAm k) measurable_const
  have hSae : ∀ᵐ w ∂P, w ∈ S := by rw [hSd]; exact hfin
  have hSfin (w : ContinuousPath (Vec d)) (hw : w ∈ S) (t : ℝ≥0) :
      pathDissipation U ν g' t w < ⊤ := by
    rw [hSd] at hw
    exact (lllaw1_pathDissipation_mono _ _ _ (Nat.le_ceil t) w).trans_lt (hw _)
  refine ⟨?_, fun s k ε hε ↦ ?_⟩
  · filter_upwards [hSae, hxc] with w hw hwc t
    exact ⟨hSfin w hw t, hwc t⟩
  -- the martingale `X² − A`
  have hAℱ (t : ℝ≥0) : StronglyMeasurable[ContinuousPath.canonicalFiltration (alpha := Vec d) t]
      (A t) := by
    rw [hAdef]
    exact ((hadapt.1 t).ennreal_toReal.const_mul (a ^ 2)).stronglyMeasurable
  have hXA : Martingale (a ^ 2 • fun t p ↦ pathIncrement U u t p ^ 2 -
      (pathDissipation U ν g t p).toReal) ContinuousPath.canonicalFiltration P :=
    hMA.smul (a ^ 2)
  have hYA (t : ℝ≥0) : (fun w ↦ X t w ^ 2 - A t w) =ᵐ[P]
      (a ^ 2 • fun t p ↦ pathIncrement U u t p ^ 2 - (pathDissipation U ν g t p).toReal) t := by
    filter_upwards [hxc] with w hw
    have e : (pathDissipation U ν g' t w).toReal = (pathDissipation U ν g t w).toReal :=
      congrArg ENNReal.toReal (hw t)
    simp only [Pi.smul_apply, smul_eq_mul, hXdef, hAdef, e]
    ring
  have hcont (w : ContinuousPath (Vec d)) : Continuous fun t ↦ X t w := by
    rw [hXdef]
    exact llpath2_continuous_increment hu a w
  have hmono (w : ContinuousPath (Vec d)) (hw : w ∈ S) : Monotone fun t ↦ A t w := by
    rw [hAdef]
    exact fun t t' h ↦ mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (hSfin w hw t').ne
      (lllaw1_pathDissipation_mono _ _ _ h _)) (sq_nonneg a)
  have hA0 (w : ContinuousPath (Vec d)) : A 0 w = 0 := by
    have h : stoppedTime U 0 w = 0 := by simp [stoppedTime]
    simp only [hAdef, pathDissipation, h, NNReal.coe_zero, Set.Ico_self, Measure.restrict_empty,
      lintegral_zero_measure, ENNReal.toReal_zero, mul_zero]
  have hint : Integrable (fun w ↦ (⨆ t ≤ s, |X t w|) ^ 4 + A s w ^ 2) P := by
    refine Integrable.add ?_ ?_
    · rw [hXdef]
      exact llpath2_integrable_sup hUo hu a B hMpb P s
    · have h := (integrable_toReal_of_lintegral_ne_top ((hAm s).pow_const 2).aemeasurable
        (hA2 s)).const_mul (a ^ 4)
      refine h.congr (ae_of_all _ fun w ↦ ?_)
      simp only [hAdef, ENNReal.toReal_pow]
      ring
  exact llpath2_chebyshev hSm hSae hX hXA hAℱ hYA hcont hmono hA0 s hint k hε

/-- **The partition-sum estimate for one sample.** For `ω ∈ Ω_♮`, a unit slope `ξ`, a Borel
representative `g'` of `∇u_m[ξ]` and `a ∈ ℝ`: for almost every `x ∈ □_m`, `𝖯^x_ω`-almost surely
`A_t < ∞` for all `t` and `g'` gives the same process as `solutionGrad`; and the partition sums of
`a𝖬` over `[0, s]` are close to `a² A_s` up to `4 ε⁻² 𝔼^x g_k` in probability. -/
theorem llpath2_partition_bound (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (M : ABKModel d)
    (m : ℤ) {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ) (ξ : Vec d)
    (hξ : Book.Ch02.vecNorm ξ = 1) (g' : Vec d → Vec d) (hg' : Measurable g') (a : ℝ) :
    haveI : NeZero d := ⟨by omega⟩
    let L : Vec d → PathLaw d := cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω
    let U : Set (Vec d) := cube 0 m
    let g : Vec d → Vec d := solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
      (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0
    let X : ℝ≥0 → ContinuousPath (Vec d) → ℝ := fun t w ↦
      a * pathIncrement U (continuousSolution M m ξ ω) t w
    let A : ℝ≥0 → ContinuousPath (Vec d) → ℝ := fun t w ↦
      a ^ 2 * (pathDissipation U M.nu g' t w).toReal
    (∀ᵐ x ∂volume.restrict U, g' x = g x) →
    ∀ᵐ x ∂volume.restrict U,
      (∀ᵐ w ∂(L x).toMeasure, ∀ t, pathDissipation U M.nu g' t w < ⊤ ∧
        pathDissipation U M.nu g' t w = pathDissipation U M.nu g t w) ∧
      ∀ (s : ℝ≥0) (k : ℕ) (ε : ℝ), 0 < ε →
        (L x).toMeasure {w | ε < |llqv_err X A s k w|} ≤
          ENNReal.ofReal (4 / ε ^ 2) *
            ∫⁻ w, ENNReal.ofReal (llqv_g X A s k w) ∂(L x).toMeasure := by
  have : NeZero d := ⟨by omega⟩
  intro L U g X A hae
  have hUo : IsOpen U := (cube_isDomain (0 : Vec d) m).1
  have hfacts := pathIncrement_martingale hd hγ M m hω ξ hξ
  have hMpb : ∀ t p, |pathIncrement U (continuousSolution M m ξ ω) t p| ≤
      Real.sqrt d * (3 : ℝ) ^ m := hfacts.1
  have hMp : ∀ x ∈ U, Martingale (fun t p ↦ pathIncrement U (continuousSolution M m ξ ω) t p)
      ContinuousPath.canonicalFiltration (L x).toMeasure := hfacts.2.1
  have hA : ∀ᵐ x ∂volume.restrict U,
      (∀ t, ∫⁻ p, pathDissipation U M.nu g t p ∂(L x).toMeasure < ⊤) ∧
      Martingale (fun t p ↦ pathIncrement U (continuousSolution M m ξ ω) t p ^ 2 -
        (pathDissipation U M.nu g t p).toReal) ContinuousPath.canonicalFiltration
        (L x).toMeasure ∧
      ∀ t : ℝ≥0, ∀ q : ℝ, 1 ≤ q →
        ∫⁻ p, ENNReal.ofReal (pathIncrement U (continuousSolution M m ξ ω) t p ^ 2)
            ∂(L x).toMeasure = ∫⁻ p, pathDissipation U M.nu g t p ∂(L x).toMeasure ∧
        ∫⁻ p, pathDissipation U M.nu g t p ^ q ∂(L x).toMeasure ≤
          ENNReal.ofReal ((4 * q) ^ q) *
            ∫⁻ p, pathMaxIncrement U (continuousSolution M m ξ ω) t p ^ (2 * q)
              ∂(L x).toMeasure := hfacts.2.2.1
  have hcongr : ∀ᵐ x ∂volume.restrict U, ∀ᵐ p ∂(L x).toMeasure, ∀ t : ℝ≥0,
      pathDissipation U M.nu g' t p = pathDissipation U M.nu g t p :=
    Process.ljmartB_dissipation_congr hd hγ M m hω ξ g' hg' hae
  filter_upwards [hA, hcongr, ae_restrict_mem hUo.measurableSet] with x hx hxc hxU
  have : IsProbabilityMeasure (L x).toMeasure := (L x).2
  refine llpath2_partition_aux hUo (Paths.isContinuousRep_continuousSolution M m ξ ω).1 hg' M.nu a
    _ hMpb (hMp x hxU) hx.2.1 (fun t ↦ ?_) hxc
  have h := (hx.2.2 t 2 (by norm_num)).2
  simp only [ENNReal.rpow_two] at h
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_) h
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (Real.sqrt d * (3 : ℝ) ^ m) ^ (2 * (2 : ℝ)))
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) ?_
  refine (lintegral_mono fun p ↦ ENNReal.rpow_le_rpow
    (iSup₂_le fun s _ ↦ ENNReal.ofReal_le_ofReal (hMpb s p)) (by norm_num)).trans_eq ?_
  rw [lintegral_const, measure_univ, mul_one]

end LagrangianIntermittency.PathLaw
