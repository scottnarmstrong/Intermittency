module

public import MatrixChaos.Brownian.Api.Basic
public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Frozen.Defs.brownianSL
import MatrixChaos.Brownian.Api.Symmetries
import MatrixChaos.Brownian.Law.Transpose
import MatrixChaos.Common.Euler.Defs.Brownian
import MatrixChaos.Common.Euler.L2.Limit
import MatrixChaos.Common.Law.Convergence
import MatrixChaos.Common.Law.NullSets
import MatrixChaos.Frozen.brownianSL_spec
import MatrixChaos.Frozen.leftBrownian_spec
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Trim

/-! # Restart of the matrix Brownian motions

Split the partition at the restart time, then take limits using partition independence.
The shifted product is independent of the augmented past, and the original product is adapted.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology TopologicalSpace
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ}

private theorem leftBrownian_zero_ae (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) :
    (fun ω => leftBrownian hG β 0 ω) =ᵐ[P] fun _ => 1 := by
  refine (leftBrownian_spec hG β 0).1.ae_eq ?_
  refine ⟨fun i j => memLp_const _, fun i j => ?_⟩
  simp [eulerProduct_eq_eulerProd]

private theorem leftBrownian_restart_eq (hG : IsSlBrownian P G σS2 σΩ2)
    (β : ℝ) (s t : ℝ≥0) :
    (fun ω => leftBrownian hG β (t + s) ω) =ᵐ[P]
      fun ω => leftBrownian (hG.shift t) β s ω * leftBrownian hG β t ω := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ s) with rfl | hs
  · filter_upwards [leftBrownian_zero_ae (hG.shift t) β] with ω hω
    simp only [add_zero, hω, one_mul]
  rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with rfl | ht
  · have hshift : ∀ᵐ ω ∂P, ∀ q, G (0 + q) ω - G 0 ω = G q ω :=
      hG.zero.mono fun ω hω q => by rw [zero_add, hω, sub_zero]
    have h := (leftBrownian_spec (hG.shift 0) β s).1
    have hg : TendstoInL2 P (fun n : ℕ => eulerProduct G β s (2 ^ n)) atTop
        (leftBrownian (hG.shift 0) β s) := by
      refine ⟨h.1, fun i j => (h.2 i j).congr fun n => eLpNorm_congr_ae ?_⟩
      filter_upwards [hshift] with ω hω
      simp only [eulerProduct_eq_eulerProd]
      exact congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M i j - leftBrownian (hG.shift 0) β s ω i j)
        (eulerProd_congr _ fun p _ => by rw [hω p.1, hω p.2])
    filter_upwards [(leftBrownian_spec hG β s).1.ae_eq hg, leftBrownian_zero_ae hG β]
      with ω he hω
    simpa only [zero_add, hω, mul_one] using he
  let π (u : ℝ≥0) (n : ℕ) := uniformPartition u (2 ^ n)
  have hπ {u : ℝ≥0} (hu : 0 < u) (n : ℕ) : IsPartition u (π u n) :=
    isPartition_uniformPartition hu (by positivity)
  have hmesh (u : ℝ≥0) : Tendsto (fun n => (mesh (π u n) : ℝ)) atTop (𝓝 0) :=
    EulerL2.tendsto_mesh_uniformPartition (tendsto_pow_atTop_atTop_of_one_lt (by decide)) u
  let ρ (n : ℕ) := π t n ++ (π s n).tail.map (t + ·)
  obtain ⟨L, _, hL⟩ := (hG.isEulerDriver β (t + s)).exists_limit
  have hc := hL atTop ρ (.of_forall fun n => (hπ ht n).append (hπ hs n)) (by
    simp only [ρ, (hπ ht _).mesh_append (hπ hs _), NNReal.coe_max]
    simpa only [max_self] using (hmesh t).max (hmesh s))
  have hu : TendstoInL2 P (fun n => eulerProd (fun u ω => β • G u ω) (π (t + s) n))
      atTop (leftBrownian hG β (t + s)) := by
    simpa only [π, eulerProduct_eq_eulerProd] using (leftBrownian_spec hG β (t + s)).1
  have he := hu.ae_eq (hL atTop (π (t + s)) (.of_forall (hπ (add_pos ht hs))) (hmesh _))
  have h₁ := (leftBrownian_spec hG β t).1
  have h₂ := (leftBrownian_spec (hG.shift t) β s).1
  obtain ⟨φ, _, hφ⟩ := (tendstoInMeasure_prodMk hc.tendstoInMeasure
    (tendstoInMeasure_prodMk h₁.tendstoInMeasure h₂.tendstoInMeasure)).exists_seq_tendsto_ae
  filter_upwards [he, hφ] with ω hω hp
  have hfirst := continuous_fst.continuousAt.tendsto.comp hp
  have hrest := continuous_snd.continuousAt.tendsto.comp hp
  have hpast := continuous_fst.continuousAt.tendsto.comp hrest
  have hfuture := continuous_snd.continuousAt.tendsto.comp hrest
  have hprod := (show Tendsto (fun n => eulerProduct (fun u ω => G (t + u) ω - G t ω)
      β s (2 ^ φ n) ω) atTop (𝓝 (leftBrownian (hG.shift t) β s ω)) from hfuture).mul
    (show Tendsto (fun n => eulerProduct G β t (2 ^ φ n) ω)
      atTop (𝓝 (leftBrownian hG β t ω)) from hpast)
  refine hω.trans (tendsto_nhds_unique (X := Fin d → Fin d → ℝ) hfirst (hprod.congr fun n => ?_))
  change eulerProduct (fun u ω => G (t + u) ω - G t ω) β s (2 ^ (φ n)) ω *
    eulerProduct G β t (2 ^ (φ n)) ω = eulerProd (fun u ω => β • G u ω) (ρ (φ n)) ω
  simp only [eulerProduct_eq_eulerProd, ρ, π,
    eulerProd_append _ (hπ ht (φ n)).2.1 (hπ hs (φ n)).1, smul_sub]

omit [IsProbabilityMeasure P] in
private theorem measurable_eulerProduct_of {𝒢 : MeasurableSpace Ω}
    (β : ℝ) (t : ℝ≥0) (n : ℕ) (hm : ∀ u ≤ t, Measurable[𝒢] (G u)) :
    Measurable[𝒢] (eulerProduct G β t (2 ^ n)) := by
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with rfl | ht
  · have he : eulerProduct G β 0 (2 ^ n) = fun _ => 1 := by
      funext ω
      rw [eulerProduct_eq_eulerProd, eulerProd_uniformPartition_zero]
    rw [he]
    exact measurable_const
  rw [eulerProduct_eq_eulerProd]
  have hπ := isPartition_uniformPartition ht (N := 2 ^ n) (by positivity)
  refine measurable_eulerProd _ fun p hp => ?_
  have h₁ := hπ.le_of_mem (List.of_mem_zip hp).1
  have h₂ := hπ.le_of_mem (List.mem_of_mem_tail (List.of_mem_zip hp).2)
  exact ((hm _ h₂).const_smul β).fun_sub ((hm _ h₁).const_smul β)

omit [IsProbabilityMeasure P] in
private theorem measurable_matrixLimit_of {A : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {X : Ω → Matrix (Fin d) (Fin d) ℝ} (h : TendstoInL2 P A atTop X)
    {𝒢 : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ mΩ) (hm : ∀ n, Measurable[𝒢] (A n)) :
    ∃ L : Ω → Matrix (Fin d) (Fin d) ℝ, Measurable[𝒢] L ∧ @Filter.EventuallyEq _ _ (ae P) L X := by
  let _ : MeasurableSpace Ω := mΩ
  obtain ⟨φ, _, hφ⟩ := h.exists_seq_ae_tendsto
  let f (n : ℕ) (ω : Ω) : Fin d → Fin d → ℝ := Matrix.of.symm (A (φ n) ω)
  have hf (n : ℕ) : Measurable[𝒢] (f n) := hm _
  have hset : MeasurableSet[𝒢] {ω | ∃ l, Tendsto (fun n => f n ω) atTop (𝓝 l)} :=
    @measurableSet_exists_tendsto _ _ _ 𝒢 _ _ _ _ _ _ _ _ _ hf
  have hex : ∀ᵐ ω ∂P.trim h𝒢, ∃ l, Tendsto (fun n => f n ω) atTop (𝓝 l) := by
    rw [ae_iff]
    exact (trim_measurableSet_eq h𝒢 hset.compl).trans
      (ae_iff.1 (hφ.mono fun ω hω => ⟨Matrix.of.symm (X ω), hω⟩))
  obtain ⟨L, hLm, hL⟩ := @measurable_limit_of_tendsto_metrizable_ae Ω _ 𝒢 _ _ _ _ _ _
    (P.trim h𝒢) f atTop _ (fun n => (hf n).aemeasurable) hex
  refine ⟨fun ω => Matrix.of (L ω), hLm, ?_⟩
  filter_upwards [ae_of_ae_trim h𝒢 hL, hφ] with ω hLω hω
  exact congrArg Matrix.of (tendsto_nhds_unique hLω hω)

omit [IsProbabilityMeasure P] in
private theorem measurable_augmented_of_matrixLimit {A : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {X : Ω →ₘ[P] Matrix (Fin d) (Fin d) ℝ} (h : TendstoInL2 P A atTop X)
    (hG : IsSlBrownian P G σS2 σΩ2) (t : ℝ≥0)
    (hA : ∀ (𝒢 : MeasurableSpace Ω), (∀ u ≤ t, Measurable[𝒢] (G u)) →
      ∀ n, Measurable[𝒢] (A n)) :
    Measurable[augmentedFiltration P G hG.measurable t] X := by
  let 𝒢 : MeasurableSpace Ω := ⨆ u ≤ t, MeasurableSpace.comap (G u) inferInstance
  have h𝒢 : 𝒢 ≤ mΩ := iSup₂_le fun u _ => (hG.measurable u).comap_le
  let _ : MeasurableSpace Ω := mΩ
  obtain ⟨L, hm, he⟩ := measurable_matrixLimit_of h h𝒢 (hA 𝒢 fun u hu =>
    Measurable.of_comap_le (le_iSup₂ (f := fun u (_ : u ≤ t) =>
      MeasurableSpace.comap (G u) inferInstance) u hu))
  have : PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  exact measurable_sup_nullSets_of_ae_eq h𝒢 X.measurable hm he.symm

/-- The left Brownian motion at time `t` is measurable for the augmented past of its driver. -/
theorem measurable_leftBrownian_augmentedFiltration (hG : IsSlBrownian P G σS2 σΩ2)
    (β : ℝ) (t : ℝ≥0) :
    Measurable[augmentedFiltration P G hG.measurable t] (leftBrownian hG β t) :=
  measurable_augmented_of_matrixLimit (leftBrownian_spec hG β t).1 hG t
    (fun _ hm n => measurable_eulerProduct_of β t n hm)

omit [IsProbabilityMeasure P] in
private theorem indep_shifted_matrixLimit (hG : IsSlBrownian P G σS2 σΩ2) (t : ℝ≥0)
    {A : ℝ≥0 → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {X : ℝ≥0 → Ω →ₘ[P] Matrix (Fin d) (Fin d) ℝ}
    (hX : ∀ s, TendstoInL2 P (A s) atTop (X s))
    (hA : ∀ s n, Measurable[⨆ u, MeasurableSpace.comap
      (fun ω => G (t + u) ω - G t ω) inferInstance] (A s n)) :
    Indep (⨆ s, MeasurableSpace.comap (X s) inferInstance)
      (augmentedFiltration P G hG.measurable t) P := by
  let 𝒢 : MeasurableSpace Ω :=
    ⨆ u, MeasurableSpace.comap (fun ω => G (t + u) ω - G t ω) inferInstance
  let _ : MeasurableSpace Ω := mΩ
  have h𝒢 : 𝒢 ≤ mΩ := iSup_le fun u => ((hG.shift t).measurable u).comap_le
  have : PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  refine indep_of_indep_of_le_left (Indep.sup_nullSets (hG.indep_shift t).symm).symm
    (iSup_le fun s => ?_)
  obtain ⟨L, hm, he⟩ := measurable_matrixLimit_of (hX s) h𝒢 (hA s)
  exact (measurable_sup_nullSets_of_ae_eq h𝒢 (X s).measurable hm he.symm).comap_le

/-- Left restart: the shifted solution multiplies on the left. Its entire future process is
independent of the augmented past of the driver. -/
theorem leftBrownian_restart (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (s t : ℝ≥0) :
    ((fun ω => leftBrownian hG β (t + s) ω) =ᵐ[P]
      fun ω => leftBrownian (hG.shift t) β s ω * leftBrownian hG β t ω) ∧
    Indep (⨆ u, MeasurableSpace.comap (leftBrownian (hG.shift t) β u) inferInstance)
      (augmentedFiltration P G hG.measurable t) P := by
  refine ⟨leftBrownian_restart_eq hG β s t, indep_shifted_matrixLimit hG t
    (fun u => (leftBrownian_spec (hG.shift t) β u).1) (fun u n => ?_)⟩
  exact measurable_eulerProduct_of β u n fun v _ =>
    Measurable.of_comap_le (le_iSup (fun v => MeasurableSpace.comap
      (fun ω => G (t + v) ω - G t ω) inferInstance) v)

omit [IsProbabilityMeasure P] in
private theorem measurable_eulerProductRight_of {𝒢 : MeasurableSpace Ω}
    (t : ℝ≥0) (n : ℕ) (hm : ∀ u ≤ t, Measurable[𝒢] (G u)) :
    Measurable[𝒢] (eulerProductRight G t (2 ^ n)) := by
  have he : eulerProductRight G t (2 ^ n) =
      fun ω => (eulerProduct (fun u ω => (G u ω)ᵀ) 1 t (2 ^ n) ω)ᵀ := by
    funext ω
    rw [← transpose_eulerProductRight, transpose_transpose]
  rw [he]
  have htr : Measurable (fun M : Matrix (Fin d) (Fin d) ℝ => Mᵀ) :=
    continuous_id.matrix_transpose.measurable
  exact htr.comp (measurable_eulerProduct_of 1 t n fun u hu => htr.comp (hm u hu))

/-- The right Brownian motion at time `t` is measurable for the augmented past of its driver. -/
theorem measurable_brownianSL_augmentedFiltration
    (hG : IsSlBrownian P G (1 / 2) (1 / 2)) (t : ℝ≥0) :
    Measurable[augmentedFiltration P G hG.measurable t] (brownianSL hG t) :=
  measurable_augmented_of_matrixLimit (brownianSL_spec hG t).1 hG t
    (fun _ hm n => measurable_eulerProductRight_of t n hm)

/-- Right restart: the shifted solution multiplies on the right. Its entire future process is
independent of the augmented past of the driver. -/
theorem brownianSL_restart (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    (s t : ℝ≥0) :
    ((fun ω => brownianSL hG (t + s) ω) =ᵐ[P]
      fun ω => brownianSL hG t ω * brownianSL (hG.shift t) s ω) ∧
    Indep (⨆ u, MeasurableSpace.comap (brownianSL (hG.shift t) u) inferInstance)
      (augmentedFiltration P G hG.measurable t) P := by
  constructor
  · have hGt := hG.transpose hd
    have hshift : IsSlBrownian P (fun u ω => (G (t + u) ω - G t ω)ᵀ)
        (1 / 2) (1 / 2) := (hG.shift t).transpose hd
    have he : (fun u ω => (G (t + u) ω - G t ω)ᵀ) =
        (fun u ω => (G (t + u) ω)ᵀ - (G t ω)ᵀ) := by
      funext u ω
      rw [transpose_sub]
    have hshift' : leftBrownian hshift 1 s = leftBrownian (hGt.shift t) 1 s := by
      congr 1
    filter_upwards [leftBrownian_restart_eq hGt 1 s t,
      hG.transpose_brownianSL_ae_eq hGt (t + s), hG.transpose_brownianSL_ae_eq hGt t,
      (hG.shift t).transpose_brownianSL_ae_eq hshift s] with ω hr hts ht hs
    have h : (brownianSL hG (t + s) ω)ᵀ =
        (brownianSL (hG.shift t) s ω)ᵀ * (brownianSL hG t ω)ᵀ := by
      rw [hts, hr, ← hshift', ← hs, ← ht]
    simpa only [transpose_mul, transpose_transpose] using congrArg transpose h
  · refine indep_shifted_matrixLimit hG t (fun u => (brownianSL_spec (hG.shift t) u).1)
      (fun u n => ?_)
    exact measurable_eulerProductRight_of u n fun v _ =>
      Measurable.of_comap_le (le_iSup (fun v => MeasurableSpace.comap
        (fun ω => G (t + v) ω - G t ω) inferInstance) v)

end MatrixChaos
