module

public import SpontaneousStochasticity.Ergodic.Coboundaries
public import SpontaneousStochasticity.Ergodic.LatticeApproximation
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.Topology.Sequences

/-! # The pointwise ergodic limit along finite lattice sets -/

public section

namespace SpontaneousStochasticity.Ergodic

open Filter MeasureTheory
open scoped ENNReal Topology

variable {d : ℕ} {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {τ : (Fin d → ℤ) → Ω → Ω}

private theorem ae_orbit_congr {f g : Ω → ℝ} (hτ : ∀ z, MeasurePreserving (τ z) μ μ)
    (h : f =ᵐ[μ] g) : ∀ᵐ ω ∂μ, ∀ z, f (τ z ω) = g (τ z ω) :=
  ae_all_iff.2 fun z => (hτ z).quasiMeasurePreserving.ae_eq_comp h

private theorem abs_finite_sum_sub_le {ι : Type*} [DecidableEq ι] (s t : Finset ι)
    (f : ι → ℝ) (M : ℝ) (hf : ∀ z ∈ s ∪ t, |f z| ≤ M) :
    |(∑ z ∈ s, f z) - (∑ z ∈ t, f z)| ≤ (↑(s \ t).card + ↑(t \ s).card) * M := by
  have hs : ∑ z ∈ s \ t, f z = (∑ z ∈ s, f z) - ∑ z ∈ s ∩ t, f z := by
    rw [show s \ t = s \ (s ∩ t) by ext z; simp]
    exact Finset.sum_sdiff_eq_sub (Finset.inter_subset_left)
  have ht : ∑ z ∈ t \ s, f z = (∑ z ∈ t, f z) - ∑ z ∈ s ∩ t, f z := by
    rw [show t \ s = t \ (s ∩ t) by ext z; simp]
    exact Finset.sum_sdiff_eq_sub (Finset.inter_subset_right)
  have heq : (∑ z ∈ s, f z) - (∑ z ∈ t, f z) =
      (∑ z ∈ s \ t, f z) - ∑ z ∈ t \ s, f z := by rw [hs, ht]; ring
  rw [heq, add_mul]
  apply (abs_sub _ _).trans
  apply add_le_add
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul (s \ t) (fun z => |f z|) M
      (fun z hz => hf z (Finset.mem_union_left _ (Finset.mem_sdiff.mp hz).1))
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul (t \ s) (fun z => |f z|) M
      (fun z hz => hf z (Finset.mem_union_right _ (Finset.mem_sdiff.mp hz).1))

omit [MeasurableSpace Ω] in
private theorem bounded_coboundary_limit
    (hadd : ∀ z y ω, τ (z + y) ω = τ z (τ y ω))
    {l : Filter α} {s : α → Finset (Fin d → ℤ)} {b : α → ℝ}
    (hb : ∀ᶠ i in l, 0 ≤ b i)
    (hboundary : ∀ y : Fin d → ℤ, Tendsto (fun i =>
      let t := (s i).map (Equiv.addRight y).toEmbedding
      b i * (↑((s i) \ t).card + ↑(t \ (s i)).card)) l (𝓝 0))
    {g : Ω → ℝ} {M : ℝ} {ω : Ω} (hω : ∀ z, |g (τ z ω)| ≤ M) (y : Fin d → ℤ) :
    Tendsto (fun i => b i * ∑ z ∈ s i, (g (τ z ω) - g (τ y (τ z ω)))) l (𝓝 0) := by
  classical
  have hbound : ∀ᶠ i in l, |b i * ∑ z ∈ s i, (g (τ z ω) - g (τ y (τ z ω)))| ≤
      (let t := (s i).map (Equiv.addRight y).toEmbedding
       b i * (↑((s i) \ t).card + ↑(t \ (s i)).card)) * M := by
    filter_upwards [hb] with i hi
    let t := (s i).map (Equiv.addRight y).toEmbedding
    have ht : ∑ z ∈ s i, g (τ y (τ z ω)) = ∑ z ∈ t, g (τ z ω) := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro z _
      change g (τ y (τ z ω)) = g (τ (z + y) ω)
      rw [add_comm, hadd]
    rw [Finset.sum_sub_distrib, ht, abs_mul, abs_of_nonneg hi, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_finite_sum_sub_le _ _ _ M fun z _ => hω z) hi
  apply squeeze_zero_norm' hbound
  simpa only [zero_mul] using (hboundary y).mul_const M

private theorem ae_tendsto_lattice_sum_L2 [IsProbabilityMeasure μ]
    (hτ : ∀ z, MeasurePreserving (τ z) μ μ)
    (hadd : ∀ z y ω, τ (z + y) ω = τ z (τ y ω))
    (herg : ∀ s : Set Ω, MeasurableSet s → (∀ z, (τ z) ⁻¹' s =ᵐ[μ] s) →
      EventuallyEmptyOrUniv s (ae μ))
    {l : Filter α} {s : α → Finset (Fin d → ℤ)} {b : α → ℝ} {r : α → ℕ} {C v : ℝ}
    (hgeom : ∀ᶠ i in l, s i ⊆ latticeCube 0 (r i) ∧ 0 ≤ b i ∧
        b i * (latticeCube (0 : Fin d → ℤ) (r i)).card ≤ C)
    (hvolume : Tendsto (fun i => b i * ↑(s i).card) l (𝓝 v))
    (hboundary : ∀ y : Fin d → ℤ, Tendsto (fun i =>
      let t := (s i).map (Equiv.addRight y).toEmbedding
      b i * (↑((s i) \ t).card + ↑(t \ (s i)).card)) l (𝓝 0))
    (f : Lp ℝ 2 μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun i => b i * ∑ z ∈ s i, f (τ z ω)) l (𝓝 (v * ∫ ω, f ω ∂μ)) := by
  let G (f : Ω → ℝ) := ∀ᵐ ω ∂μ,
    Tendsto (fun i => b i * ∑ z ∈ s i, f (τ z ω)) l (𝓝 (v * ∫ ω, f ω ∂μ))
  have hcongr {f g : Ω → ℝ} (h : f =ᵐ[μ] g) (hg : G g) : G f := by
    have hi := integral_congr_ae h
    filter_upwards [hg, ae_orbit_congr hτ h] with ω hw he
    rw [hi]
    simpa only [he] using hw
  have hconst (c : ℝ) : G (fun _ => c) := by
    apply ae_of_all
    intro ω
    simpa only [integral_const, probReal_univ, one_smul, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      using hvolume.mul_const c
  have hint (f : Lp ℝ 2 μ) : Integrable f μ := (Lp.memLp f).integrable (by norm_num)
  let K : Submodule ℝ (Lp ℝ 2 μ) :=
    { carrier := {f | G f}
      zero_mem' := hcongr (Lp.coeFn_zero ℝ 2 μ) (hconst 0)
      add_mem' := fun {f g} hf hg => by
        apply hcongr (Lp.coeFn_add _ _)
        filter_upwards [hf, hg] with ω hω hω'
        have ht := hω.add hω'
        rw [← mul_add, ← integral_add (hint f) (hint g)] at ht
        simpa only [Pi.add_apply, Finset.sum_add_distrib, mul_add] using ht
      smul_mem' := fun c f hf => by
        apply hcongr (Lp.coeFn_smul _ _)
        filter_upwards [hf] with ω hω
        have ht := hω.const_mul c
        convert ht using 2
        · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
          ring
        · simp only [Pi.smul_apply, integral_smul]
          simp only [smul_eq_mul]
          ring }
  have hclosed : IsClosed (K : Set (Lp ℝ 2 μ)) := by
    apply isSeqClosed_iff_isClosed.mp
    intro u f hu huf
    have he : Tendsto (fun n => eLpNorm ((f : Ω → ℝ) - (u n : Ω → ℝ)) 1 μ) atTop (𝓝 0) := by
      have hzero : Tendsto (fun n => ‖f - u n‖ₑ) atTop (𝓝 0) := by
        simpa only [sub_self, enorm_zero] using ((tendsto_const_nhds (x := f)).sub huf).enorm
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
        (fun _ => bot_le)
      intro n
      change eLpNorm ((f : Ω → ℝ) - (u n : Ω → ℝ)) 1 μ ≤ ‖f - u n‖ₑ
      rw [Lp.enorm_def, eLpNorm_congr_ae (Lp.coeFn_sub f (u n))]
      exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
    change G f
    simpa only [smul_eq_mul] using ae_tendsto_lattice_sum_of_approximation hτ hadd hgeom
      (Lp.stronglyMeasurable f) (fun n => Lp.stronglyMeasurable (u n)) (hint f) (fun n => hint (u n))
      he (fun n => by simpa only [smul_eq_mul] using (show G (u n) from hu n))
  have hK : K = ⊤ := by
    apply eq_top_of_closed_contains_coboundaries hτ herg K hclosed
    · intro c
      exact hcongr (MemLp.coeFn_toLp _) (hconst c)
    · intro y g ⟨M, hM⟩
      have hT := Lp.coeFn_compMeasurePreserving g (hτ y)
      have hTsub := (Lp.coeFn_sub g _).trans (Filter.EventuallyEq.rfl.sub hT)
      apply hcongr hTsub
      have hInt : (∫ ω, g ω - g (τ y ω) ∂μ) = 0 := by
        have hi : Integrable (fun ω => g (τ y ω)) μ := (hτ y).integrable_comp_of_integrable (hint g)
        rw [integral_sub (hint g) hi]
        rw [← integral_map (hτ y).measurable.aemeasurable
          (by rw [(hτ y).map_eq]; exact (hint g).aestronglyMeasurable), (hτ y).map_eq]
        exact sub_self _
      change ∀ᵐ ω ∂μ, Tendsto (fun i => b i * ∑ z ∈ s i, (g (τ z ω) - g (τ y (τ z ω)))) l
        (𝓝 (v * ∫ ω, g ω - g (τ y ω) ∂μ))
      rw [hInt, mul_zero]
      have hMorbit : ∀ᵐ ω ∂μ, ∀ z, |g (τ z ω)| ≤ M :=
        ae_all_iff.2 fun z => (hτ z).quasiMeasurePreserving.ae hM
      filter_upwards [hMorbit] with ω hω
      exact bounded_coboundary_limit hadd (hgeom.mono fun _ h => h.2.1) hboundary hω y
  exact show f ∈ K from hK.symm ▸ Submodule.mem_top

/-- The pointwise ergodic theorem for real (L^1) lattice observables.
The normalization and boundary hypotheses refer only to the averaging
sets. The index filter may in particular be real radii tending to infinity. -/
theorem ae_tendsto_lattice_sum [IsProbabilityMeasure μ]
    (hτ : ∀ z, MeasurePreserving (τ z) μ μ)
    (hadd : ∀ z y ω, τ (z + y) ω = τ z (τ y ω))
    (herg : ∀ s : Set Ω, MeasurableSet s → (∀ z, (τ z) ⁻¹' s =ᵐ[μ] s) →
      EventuallyEmptyOrUniv s (ae μ))
    {l : Filter α} {s : α → Finset (Fin d → ℤ)} {b : α → ℝ} {r : α → ℕ} {C v : ℝ}
    (hgeom : ∀ᶠ i in l, s i ⊆ latticeCube 0 (r i) ∧ 0 ≤ b i ∧
        b i * (latticeCube (0 : Fin d → ℤ) (r i)).card ≤ C)
    (hvolume : Tendsto (fun i => b i * ↑(s i).card) l (𝓝 v))
    (hboundary : ∀ y : Fin d → ℤ, Tendsto (fun i =>
      let t := (s i).map (Equiv.addRight y).toEmbedding
      b i * (↑((s i) \ t).card + ↑(t \ (s i)).card)) l (𝓝 0))
    {f : Ω → ℝ} (hf : Measurable f) (hfi : Integrable f μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun i => b i * ∑ z ∈ s i, f (τ z ω)) l (𝓝 (v * ∫ ω, f ω ∂μ)) := by
  let g (n : ℕ) := {ω | ‖f ω‖ ≤ (n : ℝ)}.indicator f
  have hgm (n : ℕ) : Measurable (g n) :=
    hf.indicator (measurableSet_le hf.norm measurable_const)
  have hgi (n : ℕ) : Integrable (g n) μ :=
    hfi.indicator (measurableSet_le hf.norm measurable_const)
  have hglp (n : ℕ) : MemLp (g n) 2 μ := by
    apply MemLp.mono_exponent (q := ∞) _ (by simp)
    apply memLp_top_of_bound (hgm n).aestronglyMeasurable (n : ℝ)
    apply ae_of_all
    intro ω
    by_cases h : |f ω| ≤ (n : ℝ) <;> simp [g, h]
  have hdiff : Tendsto (fun n => eLpNorm (f - g n) 1 μ) atTop (𝓝 0) := by
    simp_rw [eLpNorm_one_eq_lintegral_enorm (hfi.aestronglyMeasurable.sub (hgi _).aestronglyMeasurable)]
    rw [← lintegral_zero (μ := μ)]
    apply tendsto_lintegral_of_dominated_convergence (fun ω => ‖f ω‖ₑ)
    · exact fun n => (hf.sub (hgm n)).enorm
    · exact fun n => ae_of_all _ fun ω => by
        by_cases h : |f ω| ≤ (n : ℝ) <;> simp [g, Set.indicator, h]
    · exact hfi.hasFiniteIntegral.ne
    · apply ae_of_all
      intro ω
      apply Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ‖f ω‖] with n hn
      simp [g, Set.indicator, show |f ω| ≤ (n : ℝ) from hn]
  simp_rw [← smul_eq_mul]
  apply ae_tendsto_lattice_sum_of_approximation hτ hadd hgeom hf.stronglyMeasurable
    (fun n => (hgm n).stronglyMeasurable) hfi hgi hdiff
  intro n
  let u := (hglp n).toLp (g n)
  have he : (u : Ω → ℝ) =ᵐ[μ] g n := (hglp n).coeFn_toLp
  have hi := integral_congr_ae he
  filter_upwards [ae_tendsto_lattice_sum_L2 hτ hadd herg hgeom hvolume hboundary u,
    ae_orbit_congr hτ he] with ω hω hEq
  simpa only [hEq, hi, smul_eq_mul] using hω

end SpontaneousStochasticity.Ergodic
