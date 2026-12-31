module

public import IntermittentField.Genealogy.Hierarchical.Ref
public import IntermittentField.Genealogy.Hierarchical.Cmp
public import IntermittentField.Genealogy.Hierarchical.Contra
import IntermittentField.Genealogy.Translated.Polar
import IntermittentField.Genealogy.Translated.Moment
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Genealogy.Split.Basic
import IntermittentField.Genealogy.Split.Main.Scales
import IntermittentField.Genealogy.Translated.Space
import MatrixChaos.Frozen.exists_isEdgeFamily
import MatrixChaos.Frozen.exists_isSlBrownian
import MatrixChaos.Frozen.exists_rootedMetricTree_of_isTreeData

/-! # Moments of the sampled cells (`06:118`)

`gnhier_aemeasurable`: `(q, ω) ↦ hierX M m n (q, ω)` is a.e. measurable for `π ⊗ P` if `π` is a sampling law
(the cells of positive probability lie in `□_{m-2}`). `gnhier_one`: for one uniform cell the `p`-th moment of the
cell matrices is bounded, by Theorem 3.6(a) with `k = 1` (existence of the objects quantified in the
statement comes from MatrixChaos). `gnhier_moment`: the `p`-th moments of the cell matrices of a sampling tree
are bounded, eventually, since the law of the cell tuple is at most `(2·3^{K₁})^{d|𝔙|}` times the reference law
(`gnhier_cmp`), under which each point is uniform after translation. -/

public section

open MeasureTheory ProbabilityTheory AnomalousScaling Homogenization Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Filter Topology
open scoped ENNReal Matrix.Norms.Elementwise NNReal BoundedContinuousFunction

namespace IntermittentField

variable {d V : ℕ}

theorem gnhier_aemeasurable_countable {ι Ω E : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace Ω] [MeasurableSpace E] [Nonempty E]
    (μ : Measure ι) (ν : Measure Ω) [SFinite μ] [SFinite ν] (f : ι → Ω → E)
    (hf : ∀ i, μ {i} ≠ 0 → AEMeasurable (f i) ν) :
    AEMeasurable (fun p : ι × Ω ↦ f p.1 p.2) (μ.prod ν) := by
  classical
  let f' : ι → Ω → E := fun i ↦ if h : AEMeasurable (f i) ν then h.mk (f i) else fun _ ↦ Classical.arbitrary E
  have hf'm : ∀ i, Measurable (f' i) := fun i ↦ by
    by_cases h : AEMeasurable (f i) ν
    · simpa only [f', h, dite_true] using h.measurable_mk
    · simpa only [f', h, dite_false] using measurable_const
  refine (measurable_from_prod_countable_right (f := fun p : ι × Ω ↦ f' p.1 p.2) hf'm).aemeasurable.congr ?_
  have h1 : ∀ᵐ ω ∂ν, ∀ i, μ {i} ≠ 0 → f i ω = f' i ω := ae_all_iff.2 fun i ↦ by
    by_cases h : μ {i} = 0
    · exact Filter.Eventually.of_forall fun _ hne ↦ absurd h hne
    · filter_upwards [(hf i h).ae_eq_mk] with ω hω _
      simpa only [f', hf i h, dite_true] using hω
  have h2 : ∀ᵐ i ∂μ, μ {i} ≠ 0 := by
    rw [ae_iff]
    have : {i | μ {i} = 0} = ⋃ i ∈ {i | μ {i} = 0}, {i} := by ext i; simp
    simp only [not_not]
    rw [this]
    exact (measure_biUnion_null_iff (Set.to_countable _)).2 fun i hi ↦ hi
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h2,
    Measure.quasiMeasurePreserving_snd.ae h1] with p hp1 hp2
  exact (hp2 p.1 hp1).symm

theorem gnhier_aemeasurable_atom [NeZero d] (M : ABKModel d) (m : ℤ) (n : Fin V → ℤ)
    (q : Fin V → Fin d → ℤ) (hsub : ∀ v, cube (latticePt (n v) (q v)) (n v) ⊆ cube 0 (m - 2)) :
    AEMeasurable (fun ω ↦ hierX M m n (q, ω)) M.P.toMeasure := by
  have hsub' : ∀ v, cube (latticePt (n v) (q v)) (n v) ⊆ cube 0 m := fun v ↦
    (hsub v).trans (gnsplit_cube_mono (by omega))
  refine aemeasurable_pi_iff.2 fun v ↦ ?_
  have h1 : AEMeasurable (fun ω ↦ cubeMatrix M.nu_pos m 0 (cube (latticePt (n v) (q v)) (n v)) ω)
      M.P.toMeasure :=
    gndesc_aemeasurable_cubeMatrix M m 0 (gnsplit_measurableSet_cube _ _) (hsub' v)
  have h2 : AEMeasurable (fun ω ↦ energyTensor M m (cube (latticePt (n v) (q v)) (n v)) ω)
      M.P.toMeasure :=
    aemeasurable_pi_iff.2 fun a ↦ aemeasurable_pi_iff.2 fun b ↦
      (gncells_measurable_energyTensor M m _ _ (hsub' v) a b).aemeasurable
  exact h1.prodMk h2

theorem gnhier_aemeasurable [NeZero d] (S : SamplingTree d V) {π : PMF (Fin V → Fin d → ℤ)}
    (hπ : S.IsSamplingLaw π) (M : ABKModel d) :
    AEMeasurable (hierX M S.outer S.scale : (Fin V → Fin d → ℤ) × (ℤ → ShellField d) →
      Fin V → Mat d × Mat d) (π.toMeasure.prod M.P.toMeasure) := by
  refine gnhier_aemeasurable_countable π.toMeasure M.P.toMeasure
    (fun q ω ↦ hierX M S.outer S.scale (q, ω)) fun q hq ↦ ?_
  have hq' : π q ≠ 0 := by rwa [PMF.toMeasure_apply_singleton π q (measurableSet_singleton q)] at hq
  exact gnhier_aemeasurable_atom M S.outer S.scale q fun v ↦ (S.gnhier_dens hπ le_rfl hq').1 v

/-- The cell matrix and the energy tensor of the cell of index `z` and scale `n`. -/
@[expose] noncomputable def cellX [NeZero d] (M : ABKModel d) (m n : ℤ) (z : Fin d → ℤ)
    (ω : ℤ → ShellField d) : Mat d × Mat d :=
  (cubeMatrix M.nu_pos m 0 (cube (latticePt n z) n) ω, energyTensor M m (cube (latticePt n z) n) ω)

theorem gnhier_one [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {R : ℝ} {γ : ℕ → ℝ} (hγ : ∀ N, 0 < γ N)
    (hγ0 : Tendsto γ atTop (𝓝 0)) {M : ℕ → ABKModel d} (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) {m n : ℕ → ℤ} (hn : ∀ N, n N ≤ m N - 2)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) {l₀ : ℝ}
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 l₀)) {p : ℝ}
    (hp : 0 < p) :
    ∃ C : ℝ, ∀ᶠ N in atTop, ∫⁻ y, (∫⁻ ω, ENNReal.ofReal (‖cellX (M N) (m N) (n N) (cellOf (n N) y) ω‖ ^ p)
      ∂(M N).P.toMeasure) ∂volume[|cube (0 : Fin d → ℝ) (m N - 2)] ≤ ENNReal.ofReal C := by
  classical
  have hμprob : ∀ N, IsProbabilityMeasure (volume[|cube (0 : Fin d → ℝ) (m N - 2)]) := fun N ↦
    cond_isProbabilityMeasure_of_finite (gnhier_volume_cube_ne.1) (gnhier_volume_cube_ne.2)
  have hlim' : ∀ i j : Fin 1, Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N)
      (pairScale (m N) (0 : Fin d → ℝ) 0 (n N) (n N))) atTop (𝓝 l₀) := fun i j ↦ by
    simpa only [gnsplit_pairScale_self _ _ (hn _)] using hlim
  have hmain := tendsto_cells_translated d hd cstar hcstar 1 le_rfl 1 R γ hγ hγ0 M hM hRot m (fun N _ ↦ n N)
    (fun N _ ↦ hn N) (fun N _ ↦ hϱ N) (fun N ↦ volume[|cube (0 : Fin d → ℝ) (m N - 2)]) hμprob
    (fun N ↦ by
      rw [one_mul, ← gnhier_inv_vol_cube]
      exact le_rfl)
    (fun N _ ↦ 0) (fun N ↦ rfl) (fun N i ↦ by
      simpa only [add_zero] using ae_cond_mem (μ := volume)
        (gnsplit_measurableSet_cube (0 : Fin d → ℝ) (m N - 2)))
    (fun _ _ ↦ l₀) hlim'
  obtain ⟨htree, hmain⟩ := hmain
  obtain ⟨Ω₀, _, P₀, G₀, hP₀, hG₀⟩ := MatrixChaos.exists_isSlBrownian (d := d) hd
    (σS2 := 1 / 2) (σΩ2 := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨T, hTh, hTb⟩ := MatrixChaos.exists_rootedMetricTree_of_isTreeData htree
  obtain ⟨Ω₁, _, P₁, Ξ, hP₁, hΞ⟩ := MatrixChaos.exists_isEdgeFamily T (MatrixChaos.brownianSL hG₀)
  have hfin := hmain Ω₀ P₀ G₀ hG₀ T hTh hTb Ω₁ P₁ Ξ hΞ
  have hgc : Continuous fun y : Fin 1 → Mat d × Mat d ↦ ‖y 0‖ ^ p :=
    ((continuous_norm.comp (continuous_apply 0)).rpow_const fun _ ↦ Or.inr hp.le)
  obtain ⟨hInt, -, hTend⟩ := hfin.2.2.1 (fun y ↦ ‖y 0‖ ^ p) hgc ⟨1, p, fun x ↦ by
    rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have := Real.rpow_le_rpow (norm_nonneg _) (norm_le_pi_norm x 0) hp.le
    linarith [Real.rpow_nonneg (norm_nonneg (x 0)) p]⟩
  obtain ⟨L, hL⟩ : ∃ L, Tendsto _ atTop (𝓝 L) := ⟨_, hTend⟩
  refine ⟨L + 1, ?_⟩
  filter_upwards [hInt, hL.eventually (gt_mem_nhds (by linarith : L < L + 1))] with N hN hlt
  have hmeas : AEMeasurable (fun x : Vec d × (ℤ → ShellField d) ↦ ENNReal.ofReal
      (‖cellX (M N) (m N) (n N) (cellOf (n N) (x.1 + 0)) x.2‖ ^ p))
      ((volume[|cube (0 : Fin d → ℝ) (m N - 2)]).prod (M N).P.toMeasure) := by
    have hgc : Continuous fun y : Fin 1 → Mat d × Mat d ↦ ‖y 0‖ ^ p :=
      ((continuous_norm.comp (continuous_apply 0)).rpow_const fun _ ↦ Or.inr hp.le)
    have h1 : Measurable fun y : Fin 1 → Mat d × Mat d ↦ ENNReal.ofReal (‖y 0‖ ^ p) :=
      ENNReal.measurable_ofReal.comp hgc.measurable
    have h2 := h1.comp_aemeasurable (hfin.1 N)
    simpa only [Function.comp_def, cellX] using h2
  calc _ = ∫⁻ x, ENNReal.ofReal (‖cellX (M N) (m N) (n N) (cellOf (n N) (x.1 + 0)) x.2‖ ^ p)
        ∂(volume[|cube (0 : Fin d → ℝ) (m N - 2)]).prod (M N).P.toMeasure := by
        rw [lintegral_prod _ hmeas]
        simp only [add_zero]
    _ = ENNReal.ofReal (∫ x, ‖cellX (M N) (m N) (n N) (cellOf (n N) (x.1 + 0)) x.2‖ ^ p
        ∂(volume[|cube (0 : Fin d → ℝ) (m N - 2)]).prod (M N).P.toMeasure) :=
        (ofReal_integral_eq_lintegral_ofReal hN (ae_of_all _ fun x ↦
          Real.rpow_nonneg (norm_nonneg _) _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hlt.le

theorem gnhier_J_vertex {m : ℤ} {n : Fin V → ℤ} (v : Fin V) (f : (Fin d → ℤ) → ℝ≥0∞)
    (r : Fin V → Fin d → ℝ) :
    gnhierJ m n (fun q ↦ f (q v)) r ≤ ∫⁻ y, f (cellOf (n v) y) ∂volume[|cube (0 : Fin d → ℝ) (m - 2)] := by
  classical
  obtain ⟨h0, htop⟩ := gnhier_volume_cube_ne (d := d) (l := m - 2)
  have hm : MeasurableSet (cube (0 : Fin d → ℝ) (m - 2)) := gnsplit_measurableSet_cube _ _
  have h1 : gnhierJ m n (fun q ↦ f (q v)) r ≤ ∫⁻ x, (cube (0 : Fin d → ℝ) (m - 2)).indicator
      (fun y ↦ f (cellOf (n v) y)) (x + r v) ∂volume[|cube (0 : Fin d → ℝ) (m - 2)] := by
    unfold gnhierJ
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : ∀ u, x + r u ∈ cube (0 : Fin d → ℝ) (m - 2)
    · simp only [hx, implies_true, ite_true, Set.indicator_of_mem (hx v), le_refl]
    · simp only [hx, ite_false]; exact zero_le
  have h2 : ∫⁻ x, (cube (0 : Fin d → ℝ) (m - 2)).indicator (fun y ↦ f (cellOf (n v) y)) (x + r v)
      ∂volume[|cube (0 : Fin d → ℝ) (m - 2)] ≤ (volume (cube (0 : Fin d → ℝ) (m - 2)))⁻¹ *
        ∫⁻ x, (cube (0 : Fin d → ℝ) (m - 2)).indicator (fun y ↦ f (cellOf (n v) y)) (x + r v) := by
    rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
    exact mul_le_mul' le_rfl (lintegral_mono' Measure.restrict_le_self le_rfl)
  have h3 : ∫⁻ x, (cube (0 : Fin d → ℝ) (m - 2)).indicator (fun y ↦ f (cellOf (n v) y)) (x + r v) =
      ∫⁻ y in cube (0 : Fin d → ℝ) (m - 2), f (cellOf (n v) y) :=
    (lintegral_add_right_eq_self (μ := volume) (fun x ↦ (cube (0 : Fin d → ℝ) (m - 2)).indicator
      (fun y ↦ f (cellOf (n v) y)) x) (r v)).trans (lintegral_indicator hm _)
  refine h1.trans (h2.trans_eq ?_)
  rw [h3, ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]

theorem gnhier_moment_vertex [NeZero d] (S : SamplingTree d V) {π : PMF (Fin V → Fin d → ℤ)}
    (hπ : S.IsSamplingLaw π) {Kb : ℕ} (hKb : S.buffer ≤ Kb) (M : ABKModel d) {p : ℝ} (v : Fin V)
    (hv : AEMeasurable (fun w : (Fin V → Fin d → ℤ) × (ℤ → ShellField d) ↦
      ENNReal.ofReal (‖hierX M S.outer S.scale w v‖ ^ p)) (π.toMeasure.prod M.P.toMeasure)) :
    ∫⁻ w, ENNReal.ofReal (‖hierX M S.outer S.scale w v‖ ^ p) ∂π.toMeasure.prod M.P.toMeasure ≤
      ENNReal.ofReal (((2 * 3 ^ Kb) ^ d) ^ V) * ∫⁻ y, (∫⁻ ω, ENNReal.ofReal
        (‖cellX M S.outer (S.scale v) (cellOf (S.scale v) y) ω‖ ^ p) ∂M.P.toMeasure)
          ∂volume[|cube (0 : Fin d → ℝ) (S.outer - 2)] := by
  classical
  set f : (Fin d → ℤ) → ℝ≥0∞ := fun z ↦ ∫⁻ ω, ENNReal.ofReal (‖cellX M S.outer (S.scale v) z ω‖ ^ p)
    ∂M.P.toMeasure with hf
  rw [lintegral_prod _ hv]
  have h1 := S.gnhier_cmp hπ hKb (fun q ↦ f (q v))
  rw [← ENNReal.ofReal_pow (by positivity)] at h1
  refine le_trans h1 (mul_le_mul' le_rfl ?_)
  calc ∫⁻ ω, gnhierJ S.outer S.scale (fun q ↦ f (q v)) (S.off ω) ∂S.ref ≤
      ∫⁻ _, ∫⁻ y, f (cellOf (S.scale v) y) ∂volume[|cube (0 : Fin d → ℝ) (S.outer - 2)] ∂S.ref :=
        lintegral_mono fun ω ↦ gnhier_J_vertex v f _
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

theorem gnhier_moment [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {R : ℝ} {Kb : ℕ} {γ : ℕ → ℝ} (hγ : ∀ N, 0 < γ N)
    (hγ0 : Tendsto γ atTop (𝓝 0)) {M : ℕ → ABKModel d} (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) {S : ℕ → SamplingTree d V}
    (hbuf : ∀ N, (S N).buffer ≤ Kb)
    (hϱ : ∀ N v, molecularRatio (M N).nu (γ N) cstar ((S N).scale v + 2) ≤ R)
    {lam : Fin V → ℝ} (hlim : ∀ v, Tendsto (fun N ↦ height (M N).nu (γ N) cstar (S N).outer
      ((S N).scale v)) atTop (𝓝 (lam v)))
    {π : ℕ → PMF (Fin V → Fin d → ℤ)} (hπ : ∀ N, (S N).IsSamplingLaw (π N)) {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, ∀ᶠ N in atTop, ∫⁻ w, ENNReal.ofReal (‖hierX (M N) (S N).outer (S N).scale w‖ ^ p)
      ∂(π N).toMeasure.prod (M N).P.toMeasure ≤ ENNReal.ofReal C := by
  classical
  have hone := fun v ↦ gnhier_one hd hcstar hγ hγ0 hM hRot (m := fun N ↦ (S N).outer)
    (n := fun N ↦ (S N).scale v) (fun N ↦ (S N).scale_le v) (fun N ↦ hϱ N v) (hlim v) hp
  choose Cv hCv using hone
  refine ⟨((2 * 3 ^ Kb) ^ d : ℝ) ^ V * ∑ v, max (Cv v) 0, ?_⟩
  filter_upwards [Filter.eventually_all.2 hCv] with N hN
  have hX := gnhier_aemeasurable (S N) (hπ N) (M N)
  have hvm : ∀ v, AEMeasurable (fun w : (Fin V → Fin d → ℤ) × (ℤ → ShellField d) ↦
      ENNReal.ofReal (‖hierX (M N) (S N).outer (S N).scale w v‖ ^ p))
      ((π N).toMeasure.prod (M N).P.toMeasure) := fun v ↦ by
    have : Measurable fun x : Fin V → Mat d × Mat d ↦ ENNReal.ofReal (‖x v‖ ^ p) :=
      ENNReal.measurable_ofReal.comp
        (((continuous_norm.comp (continuous_apply v)).rpow_const fun _ ↦ Or.inr hp.le).measurable)
    exact this.comp_aemeasurable hX
  have hterm : ∀ v, ∫⁻ w, ENNReal.ofReal (‖hierX (M N) (S N).outer (S N).scale w v‖ ^ p)
      ∂(π N).toMeasure.prod (M N).P.toMeasure ≤ ENNReal.ofReal (((2 * 3 ^ Kb) ^ d : ℝ) ^ V) *
        ENNReal.ofReal (max (Cv v) 0) := fun v ↦
    (gnhier_moment_vertex (S N) (hπ N) (hbuf N) (M N) v (hvm v)).trans
      (mul_le_mul' le_rfl ((hN v).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))))
  calc _ ≤ ∫⁻ w, ∑ v, ENNReal.ofReal (‖hierX (M N) (S N).outer (S N).scale w v‖ ^ p)
        ∂(π N).toMeasure.prod (M N).P.toMeasure := lintegral_mono fun w ↦ by
        rw [← ENNReal.ofReal_sum_of_nonneg fun v _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
        exact ENNReal.ofReal_le_ofReal (gncells_pi_rpow_le _ hp)
    _ = ∑ v, ∫⁻ w, ENNReal.ofReal (‖hierX (M N) (S N).outer (S N).scale w v‖ ^ p)
        ∂(π N).toMeasure.prod (M N).P.toMeasure := lintegral_finsetSum' _ fun v _ ↦ hvm v
    _ ≤ ∑ v, ENNReal.ofReal (((2 * 3 ^ Kb) ^ d : ℝ) ^ V) * ENNReal.ofReal (max (Cv v) 0) :=
        Finset.sum_le_sum fun v _ ↦ hterm v
    _ = _ := by
        rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun v _ ↦ le_max_right _ _,
          ← ENNReal.ofReal_mul (by positivity)]

end IntermittentField
