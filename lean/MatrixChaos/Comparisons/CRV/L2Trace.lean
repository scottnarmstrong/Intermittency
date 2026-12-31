module

public import MatrixChaos.Frozen.Defs.TendstoInL2
import MatrixChaos.Comparisons.CRV.Trace
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Second moments of `tr(M²)` pass to `L²` limits

If symmetric random matrices `a ε` converge in `L²(P)` (entrywise, `TendstoInL2`) to `μ` along a
filter `l` with `l.NeBot`, then `∫⁻ ofReal tr((a ε)²) → ∫⁻ ofReal tr(μ²)`
(`sections/11-pf-comparisons.tex:59`, last sentence). Measurability of `a ε` is not assumed: in
`eLpNorm` it is forced by `eLpNorm (a ε - μ) < ∞`. -/

public section

open MeasureTheory Matrix Filter Topology
open scoped ENNReal

namespace MatrixChaos.Comparisons

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem lintegral_ofReal_sq_eq {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) :
    ∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂P = eLpNorm f 2 P ^ 2 := by
  have := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (μ := P) two_ne_zero hf
  simp only [NNReal.coe_ofNat, ENNReal.rpow_ofNat, Real.enorm_eq_ofReal_abs,
    ENNReal.coe_ofNat] at this
  rw [this]
  refine lintegral_congr fun ω => ?_
  rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

private theorem lintegral_ofReal_trace_sq {M : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hs : ∀ᵐ ω ∂P, (M ω)ᵀ = M ω) (hm : ∀ i j, AEStronglyMeasurable (fun ω => M ω i j) P) :
    ∫⁻ ω, ENNReal.ofReal ((M ω ^ 2).trace) ∂P =
      ∑ i, ∑ j, eLpNorm (fun ω => M ω i j) 2 P ^ 2 := by
  have hme : ∀ i j, AEMeasurable (fun ω => ENNReal.ofReal (M ω i j ^ 2)) P := fun i j =>
    ((hm i j).aemeasurable.pow_const 2).ennreal_ofReal
  calc _ = ∫⁻ ω, ∑ i, ∑ j, ENNReal.ofReal (M ω i j ^ 2) ∂P := lintegral_congr_ae (by
        filter_upwards [hs] with ω hω
        rw [trace_sq_eq_sum_of_transpose_eq hω]
        exact (ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).trans
          (Finset.sum_congr rfl fun i _ => ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _))
    _ = _ := by
      refine (lintegral_finsetSum' (f := fun i ω => ∑ j, ENNReal.ofReal (M ω i j ^ 2)) _
        fun i _ => Finset.aemeasurable_fun_sum _ fun j _ => hme i j).trans
        (Finset.sum_congr rfl fun i _ => ?_)
      refine (lintegral_finsetSum' (f := fun j ω => ENNReal.ofReal (M ω i j ^ 2)) _
        fun j _ => hme i j).trans (Finset.sum_congr rfl fun j _ => ?_)
      exact lintegral_ofReal_sq_eq (hm i j)

theorem tendsto_lintegral_trace_sq_of_tendstoInL2 {l : Filter ℝ} [l.NeBot]
    {a : ℝ → Ω → Matrix (Fin d) (Fin d) ℝ} {μ : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hsymm : ∀ᶠ ε in l, ∀ ω, (a ε ω)ᵀ = a ε ω) (hL : TendstoInL2 P a l μ) :
    Tendsto (fun ε => ∫⁻ ω, ENNReal.ofReal ((a ε ω ^ 2).trace) ∂P) l
      (𝓝 (∫⁻ ω, ENNReal.ofReal ((μ ω ^ 2).trace) ∂P)) := by
  obtain ⟨hμ, hδ⟩ := hL
  have hfun : ∀ ε i j, (fun ω => a ε ω i j) =
      (fun ω => a ε ω i j - μ ω i j) + fun ω => μ ω i j := fun ε i j => by
    ext ω; simp
  have hfun' : ∀ ε i j, (fun ω => μ ω i j) =
      (fun ω => a ε ω i j) - fun ω => a ε ω i j - μ ω i j := fun ε i j => by
    ext ω; simp
  -- the increments are eventually measurable, hence so are the entries of `a ε`
  have hmeas : ∀ᶠ ε in l, ∀ i j, AEStronglyMeasurable (fun ω => a ε ω i j) P := by
    have : ∀ i j, ∀ᶠ ε in l, AEStronglyMeasurable (fun ω => a ε ω i j) P := fun i j => by
      filter_upwards [(hδ i j).eventually (gt_mem_nhds ENNReal.zero_lt_top)] with ε hε
      have hd : AEStronglyMeasurable (fun ω => a ε ω i j - μ ω i j) P := by
        by_contra hh
        rw [eLpNorm_of_not_aestronglyMeasurable hh] at hε
        exact lt_irrefl _ hε
      rw [hfun ε i j]
      exact hd.add (hμ i j).aestronglyMeasurable
    exact (eventually_all.2 fun i => eventually_all.2 (this i))
  -- the norms of the entries converge
  have hnorm : ∀ i j, Tendsto (fun ε => eLpNorm (fun ω => a ε ω i j) 2 P) l
      (𝓝 (eLpNorm (fun ω => μ ω i j) 2 P)) := fun i j => by
    have h1 : ∀ ε, eLpNorm (fun ω => a ε ω i j) 2 P ≤
        eLpNorm (fun ω => μ ω i j) 2 P + eLpNorm (fun ω => a ε ω i j - μ ω i j) 2 P := fun ε => by
      calc _ = eLpNorm ((fun ω => a ε ω i j - μ ω i j) + fun ω => μ ω i j) 2 P :=
            congrArg (eLpNorm · 2 P) (hfun ε i j)
        _ ≤ _ := eLpNorm_add_le one_le_two
        _ = _ := add_comm _ _
    have h2 : ∀ ε, eLpNorm (fun ω => μ ω i j) 2 P ≤
        eLpNorm (fun ω => a ε ω i j) 2 P + eLpNorm (fun ω => a ε ω i j - μ ω i j) 2 P :=
      fun ε => by
        calc _ = eLpNorm ((fun ω => a ε ω i j) - fun ω => a ε ω i j - μ ω i j) 2 P :=
              congrArg (eLpNorm · 2 P) (hfun' ε i j)
          _ ≤ _ := eLpNorm_sub_le one_le_two
    have hfin : eLpNorm (fun ω => μ ω i j) 2 P ≠ ⊤ := (hμ i j).eLpNorm_ne_top
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun ε => eLpNorm (fun ω => μ ω i j) 2 P -
        eLpNorm (fun ω => a ε ω i j - μ ω i j) 2 P) (h := fun ε => eLpNorm (fun ω => μ ω i j) 2 P +
        eLpNorm (fun ω => a ε ω i j - μ ω i j) 2 P) ?_ ?_ (fun ε => tsub_le_iff_right.2 (h2 ε)) h1
    · simpa using ENNReal.Tendsto.sub tendsto_const_nhds (hδ i j) (Or.inl hfin)
    · simpa using tendsto_const_nhds.add (hδ i j)
  -- `μ` is almost surely symmetric
  have hsy : ∀ i j, (fun ω => μ ω i j) =ᵐ[P] fun ω => μ ω j i := fun i j => by
    have hub : ∀ᶠ ε in l, eLpNorm (fun ω => μ ω i j - μ ω j i) 2 P ≤
        eLpNorm (fun ω => a ε ω i j - μ ω i j) 2 P +
          eLpNorm (fun ω => a ε ω j i - μ ω j i) 2 P := by
      filter_upwards [hsymm] with ε hε
      have e : (fun ω => μ ω i j - μ ω j i) = (fun ω => a ε ω j i - μ ω j i) -
          fun ω => a ε ω i j - μ ω i j := by
        ext ω
        simp only [Pi.sub_apply, show a ε ω j i = a ε ω i j from congrFun (congrFun (hε ω) i) j]
        ring
      rw [e, add_comm]
      exact eLpNorm_sub_le one_le_two
    have h0 := ge_of_tendsto ((hδ i j).add (hδ j i)) hub
    have h1 : eLpNorm (fun ω => μ ω i j - μ ω j i) 2 P = 0 := le_antisymm (by simpa using h0) bot_le
    filter_upwards [(eLpNorm_eq_zero_iff two_ne_zero).1 h1] with ω hω
    simpa [sub_eq_zero] using hω
  have hμs : ∀ᵐ ω ∂P, (μ ω)ᵀ = μ ω := by
    filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 fun j => hsy i j] with ω hω
    ext i j
    exact hω j i
  rw [lintegral_ofReal_trace_sq hμs fun i j => (hμ i j).aestronglyMeasurable]
  refine Tendsto.congr' ?_ (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    ((ENNReal.continuous_pow 2).tendsto _).comp (hnorm i j))
  filter_upwards [hsymm, hmeas] with ε h1 h2
  exact (lintegral_ofReal_trace_sq (Eventually.of_forall h1) h2).symm

end MatrixChaos.Comparisons
