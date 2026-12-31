module

public import IntermittentField.Inviscid.Limit.Dict
import IntermittentField.Inviscid.Bridge.Continuity

/-!
# The limit from a vanishing oscillation (07:111, Step 6)

For `m = 0`, on the regularity event, if the oscillation `sup_{t,t' ≤ ν} ‖u^t - u^{t'}‖_{L^∞(□_0)}` tends to `0`
as `ν ↓ 0`, the continuous representatives of `u^ν` (`ivbridge_continuous_solution`) form a uniformly Cauchy family on
`□̄_0`; their limit, extended by `ℓ_ξ` outside `□_0`, is the inviscid limit.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 DivergenceFormProcess.Form
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- The oscillation of `ν ↦ u^ν_m[ξ]` over viscosities `≤ ν`, in the essential supremum norm on `□_m`. -/
@[expose] noncomputable def ivlim_osc (m : ℤ) (ξ : Vec d) (ω : ℤ → ShellField d) (ν : ℝ) : ℝ≥0∞ :=
  ⨆ (t : {v : ℝ // 0 < v}) (t' : {v : ℝ // 0 < v}) (_ : t.1 ≤ ν ∧ t'.1 ≤ ν),
    eLpNorm (fun x ↦ ivlim_sol m ξ ω t x - ivlim_sol m ξ ω t' x) ⊤ (volume.restrict (cube 0 m))

theorem ivlim_le_osc {m : ℤ} {ξ : Vec d} {ω : ℤ → ShellField d} {ν : ℝ} {t t' : {v : ℝ // 0 < v}}
    (h : t.1 ≤ ν ∧ t'.1 ≤ ν) :
    eLpNorm (fun x ↦ ivlim_sol m ξ ω t x - ivlim_sol m ξ ω t' x) ⊤ (volume.restrict (cube 0 m)) ≤
      ivlim_osc m ξ ω ν :=
  le_iSup₂_of_le t t' (le_iSup (fun _ : t.1 ≤ ν ∧ t'.1 ≤ ν ↦ eLpNorm (fun x ↦ ivlim_sol m ξ ω t x -
    ivlim_sol m ξ ω t' x) ⊤ (volume.restrict (cube 0 m))) h)

/-- On the regularity event, a vanishing oscillation gives the inviscid limit at `m = 0`. -/
theorem ivlim_exists_of_osc (hd : 2 ≤ d) (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32)
    {ω : ℤ → ShellField d} (hω : ω ∈ ivbridge_regEvent M) (ξ : Vec d)
    (hS : Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ivlim_osc 0 ξ ω ν.1) (comap Subtype.val (𝓝[>] 0)) (𝓝 0)) :
    ∃ u, IsInviscidLimit 0 ξ ω u := by
  classical
  have := ivlim_neBot
  set F : Filter {v : ℝ // 0 < v} := comap Subtype.val (𝓝[>] 0) with hF
  choose v hvc hva hvb using fun ν : {v : ℝ // 0 < v} ↦ ivbridge_continuous_solution hd M hγ hω ν ξ
  have hD := cube_isDomain (0 : Vec d) 0
  have hdiff : ∀ (ν : ℝ) (ε : ℝ), 0 ≤ ε → ivlim_osc 0 ξ ω ν ≤ ENNReal.ofReal ε →
      ∀ t t' : {v : ℝ // 0 < v}, t.1 ≤ ν → t'.1 ≤ ν → ∀ x ∈ closure (cube (0 : Vec d) 0),
      |v t x - v t' x| ≤ ε := by
    intro ν ε hε hν t t' ht ht'
    refine ivlim_abs_le_of_linf (h := fun x ↦ v t x - v t' x) ((hvc t).sub (hvc t')) hε ?_
    refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) ((ivlim_le_osc ⟨ht, ht'⟩).trans hν)
    filter_upwards [hva t, hva t'] with x h1 h2
    exact by rw [h1, h2]; rfl
  have hU : UniformCauchySeqOn v F (closure (cube (0 : Vec d) 0)) := by
    intro U hU
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.1 hU
    have h1 : ∀ᶠ ν in F, ivlim_osc 0 ξ ω ν.1 < ENNReal.ofReal (ε / 2) :=
      hS.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.2 (half_pos hε)))
    obtain ⟨ν₀, hν₀⟩ := h1.exists
    have h2 : ∀ᶠ t in F, t.1 ≤ ν₀.1 :=
      (tendsto_comap.eventually (Ioc_mem_nhdsGT ν₀.2)).mono fun t ht ↦ ht.2
    filter_upwards [h2.prod_mk h2] with p hp x hx
    refine hεU ?_
    rw [Real.dist_eq]
    exact (hdiff ν₀.1 (ε / 2) (half_pos hε).le hν₀.le p.1 p.2 hp.1 hp.2 x hx).trans_lt (half_lt_self hε)
  have hex : ∀ x ∈ closure (cube (0 : Vec d) 0), ∃ y, Tendsto (fun ν ↦ v ν x) F (𝓝 y) := fun x hx ↦
    cauchy_map_iff_exists_tendsto.1 (hU.cauchy_map hx)
  set V : Vec d → ℝ := fun x ↦ limUnder F (fun ν ↦ v ν x) with hV
  have hVt : ∀ x ∈ closure (cube (0 : Vec d) 0), Tendsto (fun ν ↦ v ν x) F (𝓝 (V x)) :=
    fun x hx ↦ tendsto_nhds_limUnder (hex x hx)
  have huni := hU.tendstoUniformlyOn_of_tendsto hVt
  have hVc : ContinuousOn V (closure (cube (0 : Vec d) 0)) :=
    huni.continuousOn (Eventually.of_forall hvc).frequently
  have hVb : ∀ x ∈ frontier (cube (0 : Vec d) 0), V x = vecDot ξ x := fun x hx ↦
    tendsto_nhds_unique (hVt x (frontier_subset_closure hx))
      (tendsto_const_nhds.congr fun ν ↦ (hvb ν x hx).symm)
  have hvd : Continuous fun x : Vec d ↦ vecDot ξ x := by unfold vecDot; fun_prop
  refine ⟨fun x ↦ if x ∈ cube (0 : Vec d) 0 then V x else vecDot ξ x,
    ivlim_isInviscidLimit_iff.2 ⟨?_, fun x hx ↦ ite_eq_right_iff.2 fun h ↦ absurd h hx, ?_⟩⟩
  · exact continuous_if (p := fun x ↦ x ∈ cube (0 : Vec d) 0) hVb hVc hvd.continuousOn
  · refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
    obtain ⟨r, hr0, hrε⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ε := by
      rcases eq_or_ne ε ⊤ with rfl | hne
      · exact ⟨1, one_pos, le_top⟩
      · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' hne, (ENNReal.ofReal_toReal hne).le⟩
    have := (Metric.tendstoUniformlyOn_iff.1 huni) r hr0
    filter_upwards [this] with ν hν
    refine le_trans ?_ hrε
    refine le_trans (le_of_eq (eLpNorm_congr_ae ?_))
      (ivlim_linf_le_of_abs_le (h := fun x ↦ v ν x - V x) ((hvc ν).sub hVc) (c := r) fun x hx ↦ ?_)
    · filter_upwards [hva ν, ae_restrict_mem hD.1.measurableSet] with x h1 h2
      simp only [h2, ↓reduceIte]
      exact congrArg (· - V x) h1.symm
    · rw [abs_sub_comm, ← Real.dist_eq]
      exact (hν x hx).le

end IntermittentField
