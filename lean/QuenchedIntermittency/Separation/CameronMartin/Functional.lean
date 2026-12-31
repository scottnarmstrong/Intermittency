module

public import QuenchedIntermittency.Separation.CameronMartin.Shells
import AnomalousScaling.Exports.ABKCellP3
import Mathlib.Topology.ContinuousMap.Compact

/-! # Linear functionals of a Gaussian shell (`08-separation.tex:46`)

A continuous linear functional `L` of the values of the shell `j_0` on a compact set `K`,
`X(j) = L(j|_K)`, is square integrable and lies in the Gaussian space of the shell `0`
(`qicm_functional_mem_gaussianSpace`): the interpolations of `j|_K` by a partition of unity are
finite combinations of point values and converge to `j|_K` in `L²`.  Together with
`qicm_exists_field` this gives the Cameron–Martin field of `X`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02 Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField
open Algsuperdiff.Section3 Algsuperdiff.Section5.Support AnomalousScaling AnomalousScaling.Root
open scoped ENNReal Matrix.Norms.Elementwise

namespace QuenchedIntermittency.Separation

variable {d : ℕ}

/-- The entries of the values of a shell field on a set `K`. -/
@[expose] noncomputable def qicm_restrictShell (K : Set (Vec d)) (g : ShellField d) :
    C(K, Fin d → Fin d → ℝ) :=
  ⟨fun x a b ↦ g x.1 a b, continuous_pi fun a ↦ continuous_pi fun b ↦
    (continuous_apply b).comp ((continuous_apply a).comp
      (g.1.1.continuous.comp continuous_subtype_val))⟩

/-- On a compact set the sup norm of the shell `0` is square integrable. -/
private theorem qicm_memLp_norm_restrict (M : ABKModel d) {K : Set (Vec d)} [CompactSpace K]
    (hK : IsCompact K) :
    MemLp (fun g : ShellField d ↦ ‖qicm_restrictShell K g‖) 2
      (ShellField.zeroShellLaw M.P).toMeasure := by
  have : NeZero d := ⟨by have := M.shellPrefix.dimension; lia⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun z : Vec d ↦ cube z 0)
    (fun z ↦ (isOpen_openCubeSet (originCube d 0)).vadd z)
    fun y _ ↦ Set.mem_iUnion.2 ⟨y, 0, by
      rw [mem_openCubeSet_originCube_iff]
      intro i
      rw [Pi.zero_apply]
      norm_num, add_zero y⟩
  have hcov : K ⊆ ⋃ i : Fin s.card, closure (cube (s.equivFin.symm i).1 0) := by
    intro y hy
    obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.1 (hs hy)
    exact Set.mem_iUnion.2 ⟨s.equivFin ⟨z, hz⟩, subset_closure (by simpa using hyz)⟩
  obtain ⟨C, -, h⟩ := eLpNorm_shellSize_le
  have hS := h d M 0 K s.card _ hcov 2 (by norm_num)
  rw [ENNReal.ofReal_ofNat] at hS
  have hmp : MeasurePreserving (fun ω : ℤ → ShellField d ↦ ω 0) M.P.toMeasure
      (ShellField.zeroShellLaw M.P).toMeasure := ⟨measurable_pi_apply 0, rfl⟩
  have hm : Continuous fun g : ShellField d ↦ ‖qicm_restrictShell K g‖ := by
    refine (ContinuousMap.continuous_of_continuous_uncurry _ ?_).norm
    have hval : Continuous fun q : ShellField d × K ↦ q.1 q.2.1 :=
      ContinuousEval.continuous_eval.comp
        (((continuous_subtype_val.comp continuous_fst).fst).prodMk
          (continuous_subtype_val.comp continuous_snd))
    exact continuous_pi fun a ↦ continuous_pi fun b ↦
      (continuous_apply b).comp ((continuous_apply a).comp hval)
  have hSz : MemLp (fun g : ShellField d ↦ shellSize M.gamma 0 K g) 2
      (ShellField.zeroShellLaw M.P).toMeasure := by
    refine lt_of_le_of_lt (le_of_eq ?_) (hS.trans_lt ENNReal.ofReal_lt_top)
    rw [← hmp.map_eq]
    exact eLpNorm_map_measure (measurable_shellSize _ _ _).aestronglyMeasurable
      hmp.aemeasurable
  have hfin : ∀ g : ShellField d, shellSize M.gamma 0 K g ≠ ⊤ := fun g ↦ by
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    obtain ⟨B, hB⟩ := hK.bddAbove_image (rootContinuous_shellWeight 0 g).continuousOn
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (iSup₂_le fun y hy ↦ ENNReal.ofReal_le_ofReal (hB ⟨y, hy, rfl⟩))
  refine lt_of_le_of_lt (eLpNorm_mono_enorm hm.aestronglyMeasurable fun g ↦ ?_) hSz
  rw [enorm_norm, enorm_eq_self, ← ofReal_norm]
  refine ENNReal.ofReal_le_of_le_toReal ((ContinuousMap.norm_le _ ENNReal.toReal_nonneg).2
    fun y ↦ ?_)
  refine (ENNReal.ofReal_le_iff_le_toReal (hfin g)).1 ?_
  have h1 : ‖qicm_restrictShell K g y‖ ≤ shellWeight 0 g y := by
    have h : ‖qicm_restrictShell K g y‖ ≤ matrixOperatorNorm (g y) :=
      norm_le_matrixOperatorNorm (g y)
    refine h.trans ?_
    unfold shellWeight
    rw [zpow_zero, mul_zero, zpow_zero, one_mul, one_mul, add_assoc]
    exact le_add_of_nonneg_right
      (add_nonneg (matrixDerivativeNorm_nonneg _) (matrixSecondDerivativeNorm_nonneg _))
  unfold shellSize
  rw [Int.cast_zero, mul_zero, neg_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  exact (ENNReal.ofReal_le_ofReal h1).trans
    (le_iSup₂ (f := fun z (_ : z ∈ K) ↦ ENNReal.ofReal (shellWeight 0 g z)) y.1 y.2)

/-- Interpolation of continuous matrix functions on a compact set by finitely many point values. -/
private theorem qicm_exists_interpolation {K E : Type*} [PseudoMetricSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset K) (φ : K → C(K, ℝ)), ∀ (F : C(K, E)) (η : ℝ), 0 ≤ η →
      (∀ x y, dist x y < ε → ‖F x - F y‖ ≤ η) →
      ‖(∑ z ∈ s, φ z • ContinuousMap.const K (F z)) - F‖ ≤ η := by
  obtain ⟨t, -, ht, hcov⟩ := finite_cover_balls_of_compact (isCompact_univ (X := K)) hε
  set s := ht.toFinset with hs
  set ψ : K → C(K, ℝ) := fun z ↦ ⟨fun x ↦ max (ε - dist x z) 0, by fun_prop⟩ with hψ
  have hpos : ∀ x : K, 0 < ∑ z ∈ s, ψ z x := fun x ↦ by
    obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.1 (hcov (Set.mem_univ x))
    refine Finset.sum_pos' (fun _ _ ↦ le_max_right _ _) ⟨z, ht.mem_toFinset.2 hz, ?_⟩
    exact lt_max_of_lt_left (sub_pos.2 hxz)
  let φ : K → C(K, ℝ) := fun z ↦ ⟨fun x ↦ ψ z x / ∑ w ∈ s, ψ w x,
    (ψ z).continuous.div (continuous_finsetSum _ fun w _ ↦ (ψ w).continuous)
      fun x ↦ (hpos x).ne'⟩
  refine ⟨s, φ, fun F η hη h ↦ (ContinuousMap.norm_le _ hη).2 fun x ↦ ?_⟩
  have h1 : ∑ z ∈ s, φ z x = 1 := by
    change ∑ z ∈ s, ψ z x / _ = 1
    rw [← Finset.sum_div, div_self (hpos x).ne']
  have h0 : ∀ z, 0 ≤ φ z x := fun z ↦ div_nonneg (le_max_right _ _) (hpos x).le
  have e : ((∑ z ∈ s, φ z • ContinuousMap.const K (F z)) - F) x
      = ∑ z ∈ s, φ z x • (F z - F x) := by
    simp only [ContinuousMap.sub_apply, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.smul_apply', ContinuousMap.const_apply, smul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_smul, h1, one_smul]
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ z ∈ s, ‖φ z x • (F z - F x)‖ ≤ ∑ z ∈ s, φ z x * η := by
        refine Finset.sum_le_sum fun z _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (h0 z)]
        rcases lt_or_ge (dist x z) ε with hxz | hxz
        · rw [norm_sub_rev]
          exact mul_le_mul_of_nonneg_left (h x z hxz) (h0 z)
        · have : φ z x = 0 := by
            change max (ε - dist x z) 0 / _ = 0
            rw [max_eq_right (sub_nonpos.2 hxz), zero_div]
          rw [this, zero_mul, zero_mul]
    _ = η := by rw [← Finset.sum_mul, h1, one_mul]

/-- The functional of an interpolation of the shell values is a combination of point values. -/
private theorem qicm_interpolation_mem {μ₀ : Measure (ShellField d)} {K : Set (Vec d)}
    [CompactSpace K] (hco : ∀ t : Vec d × Fin d × Fin d, MemLp (qicm_shellCoord t) 2 μ₀)
    (L : C(K, Fin d → Fin d → ℝ) →L[ℝ] ℝ) (s : Finset K) (φ : K → C(K, ℝ))
    {Y : ShellField d → ℝ}
    (hY : ∀ g, Y g = L (∑ z ∈ s, φ z • ContinuousMap.const K (qicm_restrictShell K g z))) :
    (∃ h : MemLp Y 2 μ₀, h.toLp Y ∈ qicm_gaussianSpace qicm_shellCoord μ₀) ∧
      Measurable[⨆ y ∈ K, MeasurableSpace.comap (fun g : ShellField d ↦ g y) inferInstance] Y := by
  set e₁ : Fin d → Fin d → (Fin d → Fin d → ℝ) := fun i j ↦ Pi.single i (Pi.single j 1) with he₁
  set Λ : K × Fin d × Fin d → ℝ := fun p ↦
    L (φ p.1 • ContinuousMap.const K (e₁ p.2.1 p.2.2)) with hΛ
  have hsum : ∀ g, Y g = ∑ p ∈ s ×ˢ Finset.univ, Λ p * qicm_shellCoord (p.1.1, p.2) g := by
    intro g
    simp_rw [hY, map_sum, Finset.sum_product, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hdec : qicm_restrictShell K g z = ∑ i, ∑ j, (g z.1 i j) • e₁ i j := by
      funext a b
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, he₁]
      rw [Finset.sum_eq_single a (fun i _ hi ↦ by simp [Ne.symm hi]) (by simp),
        Finset.sum_eq_single b (fun j _ hj ↦ by simp [Ne.symm hj]) (by simp)]
      simp [qicm_restrictShell]
    have e : φ z • ContinuousMap.const K (qicm_restrictShell K g z)
        = ∑ i, ∑ j, (g z.1 i j) • (φ z • ContinuousMap.const K (e₁ i j)) := by
      ext1 x
      simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply,
        ContinuousMap.smul_apply', ContinuousMap.const_apply]
      rw [hdec]
      simp only [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _
    rw [e]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hm : MemLp Y 2 μ₀ := by
    rw [show Y = fun g ↦ ∑ p ∈ s ×ˢ Finset.univ, Λ p * qicm_shellCoord (p.1.1, p.2) g from
      funext hsum]
    exact memLp_finsetSum _ fun p _ ↦ (hco _).const_mul _
  refine ⟨⟨hm, qicm_toLp_sum_mem_gaussianSpace (s ×ˢ Finset.univ) Λ
    (fun p : K × Fin d × Fin d ↦ hco (p.1.1, p.2))
    (fun _ _ ↦ qicm_toLp_mem_gaussianSpace _) hm hsum⟩, ?_⟩
  rw [show Y = fun g ↦ ∑ p ∈ s ×ˢ Finset.univ, Λ p * qicm_shellCoord (p.1.1, p.2) g from
    funext hsum]
  refine Finset.measurable_sum _ fun p _ ↦ Measurable.const_mul ?_ _
  have h1 : Measurable fun A : Mat d ↦ A p.2.1 p.2.2 :=
    (measurable_pi_apply p.2.2).comp (measurable_pi_apply p.2.1)
  exact h1.comp ((comap_measurable fun g : ShellField d ↦ g p.1.1).mono
    (le_iSup₂ (f := fun y (_ : y ∈ K) ↦
      MeasurableSpace.comap (fun g : ShellField d ↦ g y) inferInstance) p.1.1 p.1.2) le_rfl)

/-- **A continuous linear functional of the shell values on a compact set lies in the Gaussian space
of the shell**, and depends only on the values of the shell on that set. -/
theorem qicm_functional_mem_gaussianSpace (M : ABKModel d)
    (hg : IsCentredGaussianProcess qicm_coord M.P.toMeasure) {K : Set (Vec d)} (hK : IsCompact K)
    (L : C(K, Fin d → Fin d → ℝ) →L[ℝ] ℝ) :
    ∃ hX : MemLp (fun g ↦ L (qicm_restrictShell K g)) 2 (ShellField.zeroShellLaw M.P).toMeasure,
      hX.toLp _ ∈ qicm_gaussianSpace qicm_shellCoord (ShellField.zeroShellLaw M.P).toMeasure ∧
      Measurable[⨆ y ∈ K, MeasurableSpace.comap (fun g : ShellField d ↦ g y) inferInstance]
        fun g ↦ L (qicm_restrictShell K g) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  set μ₀ := (ShellField.zeroShellLaw M.P).toMeasure with hμ₀
  have : IsProbabilityMeasure μ₀ := by rw [hμ₀]; infer_instance
  set X : ShellField d → ℝ := fun g ↦ L (qicm_restrictShell K g) with hXdef
  have hmp : MeasurePreserving (fun ω : ℤ → ShellField d ↦ ω 0) M.P.toMeasure μ₀ :=
    ⟨measurable_pi_apply 0, rfl⟩
  have hco : ∀ t : Vec d × Fin d × Fin d, MemLp (qicm_shellCoord t) 2 μ₀ := fun t ↦ by
    have hm : Measurable (qicm_shellCoord t) := ShellField.measurable_eval_entry _ _ _
    rw [← hmp.map_eq]
    refine (memLp_map_measure_iff hm.aestronglyMeasurable hmp.aemeasurable).2 ?_
    exact (hg.1.hasGaussianLaw_eval (0, t)).memLp_two
  choose s φ hφ using fun n : ℕ ↦
    qicm_exists_interpolation (K := K) (E := Fin d → Fin d → ℝ) (ε := 1 / (n + 1))
      Nat.one_div_pos_of_nat
  set G : ℕ → ShellField d → C(K, Fin d → Fin d → ℝ) := fun n g ↦
    ∑ z ∈ s n, φ n z • ContinuousMap.const K (qicm_restrictShell K g z) with hG
  have hint := fun n ↦ qicm_interpolation_mem (Y := fun g ↦ L (G n g)) hco L (s n) (φ n)
    fun _ ↦ rfl
  have hYm : ∀ n, MemLp (fun g ↦ L (G n g)) 2 μ₀ := fun n ↦ (hint n).1.1
  have hYg : ∀ n, (hYm n).toLp _ ∈ qicm_gaussianSpace qicm_shellCoord μ₀ := fun n ↦ (hint n).1.2
  -- convergence of the interpolations, dominated by the sup norm
  have hlim : ∀ g : ShellField d, Tendsto (fun n ↦ L (G n g)) atTop (𝓝 (X g)) := fun g ↦ by
    refine (L.continuous.tendsto _).comp (Metric.tendsto_atTop.2 fun η hη ↦ ?_)
    have huc : UniformContinuous (qicm_restrictShell K g) :=
      CompactSpace.uniformContinuous_of_continuous (qicm_restrictShell K g).continuous
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 huc (η / 2) (half_pos hη)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (hφ n (qicm_restrictShell K g) (η / 2) (half_pos hη).le
      fun x y hxy ↦ ?_) (half_lt_self hη)
    rw [← dist_eq_norm]
    exact (h (hxy.trans_le ((Nat.one_div_le_one_div hn).trans hN.le))).le
  have hbd : ∀ n (g : ShellField d), ‖L (G n g)‖ ≤ ‖L‖ * (3 * ‖qicm_restrictShell K g‖) := by
    intro n g
    refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have h : ‖G n g - qicm_restrictShell K g‖ ≤ 2 * ‖qicm_restrictShell K g‖ :=
      hφ n (qicm_restrictShell K g) _ (by positivity) fun x y _ ↦ by
        rw [two_mul]
        exact (norm_sub_le _ _).trans (add_le_add (ContinuousMap.norm_coe_le_norm _ _)
          (ContinuousMap.norm_coe_le_norm _ _))
    have := norm_le_norm_add_norm_sub (qicm_restrictShell K g) (G n g)
    rw [norm_sub_rev] at this
    linarith
  have hdom := ((qicm_memLp_norm_restrict M hK).const_mul 3).const_mul ‖L‖
  have hXm : AEStronglyMeasurable X μ₀ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hYm n).aestronglyMeasurable)
      (.of_forall hlim)
  have hXbd : ∀ g : ShellField d, ‖X g‖ ≤ ‖L‖ * (3 * ‖qicm_restrictShell K g‖) := fun g ↦
    le_of_tendsto' (hlim g).norm fun n ↦ hbd n g
  have hX : MemLp X 2 μ₀ := hdom.mono' hXm (.of_forall hXbd)
  refine ⟨hX, ?_, ?_⟩
  · refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (b := atTop) ?_
      (.of_forall hYg)
    have hsq : ∀ n, ‖(hYm n).toLp _ - hX.toLp X‖
        = Real.sqrt (∫ g, (L (G n g) - X g) ^ 2 ∂μ₀) := fun n ↦ by
      rw [← MemLp.toLp_sub, norm_eq_sqrt_real_inner, L2.inner_def]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [((hYm n).sub hX).coeFn_toLp] with g h
      simp [h, pow_two]
    have h : Tendsto (fun n ↦ ∫ g, (L (G n g) - X g) ^ 2 ∂μ₀) atTop (𝓝 0) := by
      have h := tendsto_integral_of_dominated_convergence (μ := μ₀)
        (F := fun n g ↦ (L (G n g) - X g) ^ 2) (f := fun _ ↦ 0)
        (fun g ↦ (2 * (‖L‖ * (3 * ‖qicm_restrictShell K g‖))) ^ 2)
        (fun n ↦ ((hYm n).aestronglyMeasurable.sub hXm).pow 2)
        (hdom.const_mul 2).integrable_sq
        (fun n ↦ .of_forall fun g ↦ by
          rw [norm_pow]
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          rw [two_mul]
          exact (norm_sub_le _ _).trans (add_le_add (hbd n g) (hXbd g)))
        (.of_forall fun g ↦ by
          simpa using ((hlim g).sub_const (X g)).pow 2)
      simpa using h
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp_rw [hsq]
    simpa using h.sqrt
  · refine @measurable_of_tendsto_metrizable (ShellField d) ℝ
      (⨆ y ∈ K, MeasurableSpace.comap (fun g : ShellField d ↦ g y) inferInstance) _ _ _ _
      (fun n g ↦ L (G n g)) X (fun n ↦ (hint n).2) (tendsto_pi_nhds.2 hlim)

end QuenchedIntermittency.Separation
