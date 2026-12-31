module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.cellOf
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import LagrangianIntermittency.Frozen.Defs.stoppedTime
public import LagrangianIntermittency.Frozen.Defs.windowOf
public import LagrangianIntermittency.Laws.Joint.Law
public import SpontaneousStochasticity.Brown.Path
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import AnomalousScaling.Prelim.Defs.Seminorms
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Genealogy.Descent.Point
import LagrangianIntermittency.Cubes.Oscillation.Measurable
import LagrangianIntermittency.Frozen.invariance_cell_scale
import LagrangianIntermittency.Invariance.Parameters.Asymptotics
import LagrangianIntermittency.PathLaw.Triple.Start
import LagrangianIntermittency.PathLaw.Triple.Window
import LagrangianIntermittency.Paths.Measurable.Kernel
import LagrangianIntermittency.Process.Martingale.Basic
import LagrangianIntermittency.Similarity.Share.Cells

/-!
# The path decouples from the cell (Theorem 3.18, Step 1, 11:59–64)

For a bounded Lipschitz test `Ψ` of the rescaled stopped path `X̃` and uniformly bounded functions
`Φ` of the shells and of the cell `Q` of `X_0`, the expectation `𝔼[Φ_Q Ψ(X̃)]` has the limit
`lim 𝔼[Φ_Q] · 𝔼[Ψ(√2 W)]`: the invariance principle (Proposition 4.6) with `s₋ = s₊ = t₀` on the
event `𝒢(y_Q)`, and the independence of the starting point from the shells.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace LagrangianIntermittency.PathLaw

variable {d : ℕ}

/-- `ℙ[𝒢(y)ᶜ] → 0` along `γ → 0`. -/
private theorem llpath1_tendsto_badProb {c : ℝ} (hc : 0 < c) {γ : ℕ → ℝ}
    (hγ : Tendsto γ atTop (𝓝[>] 0)) :
    Tendsto (fun N ↦ ENNReal.ofReal
      (Real.exp (-(c * γ N ^ (-(1 / 3 : ℝ)) / |Real.log (γ N)| ^ 6)))) atTop (𝓝 0) := by
  rw [← ENNReal.ofReal_zero]
  refine ENNReal.tendsto_ofReal (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_)
  have hpos : ∀ᶠ N in atTop, γ N ∈ Set.Ioo 0 1 := hγ.eventually (Ioo_mem_nhdsGT one_pos)
  have h0 : Tendsto (fun N ↦ γ N ^ (1 / 3 : ℝ) * |Real.log (γ N)| ^ (6 : ℝ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(Invariance.ltpar_tendsto_rpow_mul_log (by norm_num)
      (by norm_num)).comp hγ, hpos.mono fun N hN ↦ ?_⟩
    have hlog : Real.log (γ N) ≠ 0 := (Real.log_neg hN.1 hN.2).ne
    have := abs_pos.2 hlog
    have := hN.1
    exact Set.mem_Ioi.2 (by positivity)
  refine ((tendsto_inv_nhdsGT_zero.comp h0).const_mul_atTop hc).congr' (hpos.mono fun N hN ↦ ?_)
  simp only [Function.comp_apply]
  rw [Real.rpow_neg hN.1.le, show (6 : ℝ) = (6 : ℕ) by norm_num, Real.rpow_natCast, mul_inv]
  ring

/-- A bounded nonnegative integral against a probability, written with a normalized test. -/
private theorem llpath1_lintegral_normalized {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ≥0} (hf : Measurable f) {κ : ℝ≥0} (hκ : κ ≠ 0)
    (hfκ : ∀ a, f a ≤ κ) :
    ∫⁻ a, (f a : ℝ≥0∞) ∂μ = ENNReal.ofReal (κ * ∫ a, (f a : ℝ) / κ ∂μ) := by
  have hint : Integrable (fun a ↦ (f a : ℝ)) μ := by
    refine Integrable.of_bound (by fun_prop) κ (ae_of_all _ fun a ↦ ?_)
    rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    exact_mod_cast hfκ a
  rw [integral_div, mul_div_cancel₀ _ (NNReal.coe_ne_zero.2 hκ),
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun a ↦ NNReal.coe_nonneg _)]
  simp only [ENNReal.ofReal_coe_nnreal]

/-- The sup distance of two paths on a compact interval is at most the supremum of the Euclidean
distances. -/
private theorem llpath1_dist_le_iSup_vecNorm {t₀ : ℝ} (φ φ' : C(Set.Icc (0 : ℝ) t₀, Vec d)) :
    dist φ φ' ≤ ⨆ s, Book.Ch02.vecNorm (φ s - φ' s) := by
  have hc : Continuous fun s ↦ Book.Ch02.vecNorm (φ s - φ' s) :=
    ((PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).comp (φ.continuous.sub φ'.continuous)).norm
  have hbdd := (isCompact_range hc).bddAbove
  have h0 : 0 ≤ ⨆ s, Book.Ch02.vecNorm (φ s - φ' s) :=
    Real.iSup_nonneg fun s ↦ (norm_nonneg _).trans (norm_le_vecNorm _)
  refine (ContinuousMap.dist_le h0).2 fun s ↦ ?_
  rw [dist_eq_norm]
  exact (norm_le_vecNorm _).trans (le_ciSup hbdd s)

/-- **Step 1 of Theorem 3.18.** If `𝔼[Φ_Q] → j` for uniformly bounded measurable functions `Φ_N` of
the cell `Q` and of the shells, then `𝔼[Φ_Q Ψ(X̃)] → j · 𝔼[Ψ(√2 W)]` for every bounded Lipschitz
`Ψ ≥ 0` on `C([0,t₀]; ℝ^d)`. (Here `W` has the diffusivity `1` of `brownianPathLaw`, which is
`√2` times a standard Brownian motion.) -/
theorem llpath1_tendsto_decouple (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    {γ : ℕ → ℝ} (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32) (hγ0 : Tendsto γ atTop (𝓝 0))
    {M : ℕ → ABKModel d} (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) {m n : ℕ → ℤ}
    (hmn : Tendsto (fun N ↦ m N - n N) atTop atTop) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (Ψ : C(Set.Icc (0 : ℝ) t₀, Vec d) →ᵇ ℝ≥0) (hΨ : ∃ L, LipschitzWith L Ψ)
    (Φ : ℕ → (Fin d → ℤ) → (ℤ → ShellField d) → ℝ≥0∞) (hΦ : ∀ N y, Measurable (Φ N y))
    (K : ℝ≥0) (hΦK : ∀ N y ω, Φ N y ω ≤ K) {j : ℝ≥0∞}
    (hJ : Tendsto (fun N ↦ ∫⁻ p, Φ N (cellOf (n N) (p.2 0)) p.1
      ∂(Laws.lljoint_law (M N) hd (hγ N) (m N))) atTop (𝓝 j)) :
    Tendsto (fun N ↦ ∫⁻ p, Φ N (cellOf (n N) (p.2 0)) p.1 *
        Ψ (windowOf 0 t₀ (diffusiveTime (M N) (n N)) fun t ↦
          (3 : ℝ) ^ (-n N) • (p.2 (stoppedTime (cube 0 (m N)) t p.2) - p.2 0))
        ∂(Laws.lljoint_law (M N) hd (hγ N) (m N))) atTop
      (𝓝 (j * ∫⁻ w, Ψ (windowOf 0 t₀ 1 fun t ↦ w t)
        ∂(Brown.brownianPathLaw (d := d) ⟨1, one_pos⟩ 0).toMeasure)) := by
  obtain ⟨γ₂, N₂, c, hγ₂, -, hc, H⟩ := invariance_cell_scale d hd cstar hcstar t₀ ht₀
  obtain ⟨η, hη0, hη, H⟩ := H t₀ ht₀ le_rfl
  obtain ⟨L, hL⟩ := hΨ
  set CΨ : ℝ≥0 := nndist Ψ 0 with hCΨ
  set κ : ℝ≥0 := max 1 (max L CΨ) with hκdef
  have hκ : κ ≠ 0 := (zero_lt_one.trans_le (le_max_left _ _)).ne'
  have hκr : (0 : ℝ) < κ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hκ)
  have hΨC : ∀ φ, Ψ φ ≤ CΨ := fun φ ↦ BoundedContinuousFunction.NNReal.upper_bound Ψ φ
  have hΨκ : ∀ φ, Ψ φ ≤ κ := fun φ ↦ (hΨC φ).trans (le_max_of_le_right (le_max_right _ _))
  set ψ : C(Set.Icc (0 : ℝ) t₀, Vec d) → ℝ := fun φ ↦ (Ψ φ : ℝ) / κ with hψ
  have hψm : Measurable ψ := (NNReal.continuous_coe.comp Ψ.continuous).measurable.div_const _
  have hψ1 : ∀ φ, |ψ φ| ≤ 1 := fun φ ↦ by
    rw [abs_of_nonneg (by positivity), hψ]
    exact (div_le_one hκr).2 (by exact_mod_cast hΨκ φ)
  have hψL : ∀ φ φ', |ψ φ - ψ φ'| ≤ ⨆ s, Book.Ch02.vecNorm (φ s - φ' s) := by
    intro φ φ'
    refine le_trans ?_ (llpath1_dist_le_iSup_vecNorm φ φ')
    have h := hL.dist_le_mul φ φ'
    rw [NNReal.dist_eq] at h
    rw [hψ]
    dsimp only
    rw [← sub_div, abs_div, abs_of_pos hκr, div_le_iff₀ hκr, mul_comm (dist φ φ')]
    refine h.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    exact_mod_cast (le_max_of_le_right (le_max_left L CΨ) : L ≤ κ)
  set BW : Measure (ContinuousPath (Vec d)) :=
    (Brown.brownianPathLaw (d := d) ⟨1, one_pos⟩ 0).toMeasure with hBW
  have : IsProbabilityMeasure BW := (Brown.brownianPathLaw (d := d) ⟨1, one_pos⟩ 0).2
  have hW : Measurable fun w : ContinuousPath (Vec d) ↦ windowOf 0 t₀ 1 fun t ↦ w t := by
    simpa only [one_smul, sub_zero] using llpath1_measurable_window (d := d) t₀ 1 1 0
  set c0 : ℝ≥0∞ := ∫⁻ w, Ψ (windowOf 0 t₀ 1 fun t ↦ w t) ∂BW with hc0
  have hc0C : c0 ≤ CΨ := by
    refine (lintegral_mono fun w ↦ ENNReal.coe_le_coe.2 (hΨC _)).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  have hc0top : c0 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hc0C
  have hγw : Tendsto γ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hγ0, Eventually.of_forall fun N ↦ (hγ N).1⟩
  set e : ℕ → ℝ := fun N ↦ η (γ N) (m N - n N).toNat with he
  have het : Tendsto e atTop (𝓝 0) :=
    hη.comp (hγw.prodMk (tendsto_atTop.2 fun b ↦ (hmn.eventually_ge_atTop (b : ℤ)).mono
      fun N hN ↦ (Int.toNat_natCast b).symm.le.trans (Int.toNat_le_toNat hN)))
  set δ : ℕ → ℝ≥0∞ := fun N ↦ ENNReal.ofReal
    (Real.exp (-(c * γ N ^ (-(1 / 3 : ℝ)) / |Real.log (γ N)| ^ 6))) with hδ
  set ε : ℕ → ℝ≥0∞ := fun N ↦ K * (ENNReal.ofReal (3 * e N * κ) + CΨ * δ N) with hε
  have hεt : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun N ↦ ENNReal.ofReal (3 * e N * κ)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal ((het.const_mul 3).mul_const (κ : ℝ))
    have h2 : Tendsto (fun N ↦ (CΨ : ℝ≥0∞) * δ N) atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.const_mul (llpath1_tendsto_badProb hc hγw)
        (Or.inr (ENNReal.coe_ne_top (r := CΨ)))
      rw [mul_zero] at h
      exact h
    have h3 := ENNReal.Tendsto.const_mul (h1.add h2) (Or.inr (ENNReal.coe_ne_top (r := K)))
    rwa [add_zero, mul_zero] at h3
  have key : ∀ᶠ N in atTop,
      let I := ∫⁻ p, Φ N (cellOf (n N) (p.2 0)) p.1 *
        Ψ (windowOf 0 t₀ (diffusiveTime (M N) (n N)) fun t ↦
          (3 : ℝ) ^ (-n N) • (p.2 (stoppedTime (cube 0 (m N)) t p.2) - p.2 0))
        ∂(Laws.lljoint_law (M N) hd (hγ N) (m N))
      let J := ∫⁻ p, Φ N (cellOf (n N) (p.2 0)) p.1 ∂(Laws.lljoint_law (M N) hd (hγ N) (m N))
      I ≤ c0 * J + ε N ∧ c0 * J ≤ I + ε N := by
    filter_upwards [hγw.eventually (Ioc_mem_nhdsGT hγ₂),
      hγw.eventually (Ioo_mem_nhdsGT (zpow_pos (by norm_num : (0 : ℝ) < 3) (-25))),
      hmn.eventually_ge_atTop (N₂ + 12 : ℤ)] with N hγN hγ3 hmnN
    intro I J
    have hnm : n N + N₂ ≤ m N := by omega
    set τ := diffusiveTime (M N) (n N) with hτdef
    have hτ : 0 < τ := div_pos (zpow_pos (by norm_num) _) (Share.sigmaBar_pos _ _)
    set k : ℤ := min ⌈|Real.logb 3 (γ N)| / 24⌉ (⌊((m N - n N : ℤ) : ℝ) / 2⌋ - 4) with hk
    have hlog : 25 ≤ |Real.logb 3 (γ N)| := by
      have h := (Real.logb_lt_logb (by norm_num : (1 : ℝ) < 3) (hγ N).1 hγ3.2).le
      rw [← Real.rpow_intCast, Real.logb_rpow (by norm_num) (by norm_num)] at h
      push_cast at h
      exact le_abs.2 (Or.inr (by linarith))
    have hk2 : 2 ≤ k := by
      refine le_min ?_ ?_
      · refine Int.le_ceil_iff.2 ?_
        rw [show ((2 : ℤ) : ℝ) - 1 = 1 by norm_num, lt_div_iff₀ (by norm_num : (0 : ℝ) < 24)]
        linarith
      · have : (6 : ℤ) ≤ ⌊((m N - n N : ℤ) : ℝ) / 2⌋ := by
          refine Int.le_floor.2 ?_
          have : (12 : ℝ) ≤ ((m N - n N : ℤ) : ℝ) := by
            exact_mod_cast (by omega : (12 : ℤ) ≤ m N - n N)
          push_cast at this ⊢
          linarith
        omega
    have hkm : n N + k ≤ m N - 2 := by
      have h1 : k ≤ ⌊((m N - n N : ℤ) : ℝ) / 2⌋ - 4 := min_le_right _ _
      have h2 : ⌊((m N - n N : ℤ) : ℝ) / 2⌋ ≤ m N - n N := by
        refine Int.floor_le_iff.2 ?_
        have : (0 : ℝ) ≤ ((m N - n N : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ m N - n N)
        linarith
      omega
    have HG := fun z : Fin d → ℤ ↦ H (γ N) (hγ N) hγN.2 (M N) (hM N) (hRot N) (n N) (m N) hnm
      (latticePt (n N) z)
    choose G hGm hG using HG
    set B : (Fin d → ℤ) → Set (ℤ → ShellField d) :=
      fun z ↦ toMeasurable (M N).P.toMeasure (G z)ᶜ with hB
    have hBm : ∀ z, MeasurableSet (B z) := fun z ↦ measurableSet_toMeasurable _ _
    have hBP : ∀ z, (M N).P.toMeasure (B z) ≤ δ N := fun z ↦ by
      rw [hB]
      dsimp only
      rw [measure_toMeasurable]
      exact hGm z
    set ν : {v : ℝ // 0 < v} := ⟨(M N).nu, (M N).nu_pos⟩ with hν
    set Xt : ContinuousPath (Vec d) → C(Set.Icc (0 : ℝ) t₀, Vec d) := fun w ↦
      windowOf 0 t₀ τ fun t ↦
        (3 : ℝ) ^ (-n N) • (w (stoppedTime (cube 0 (m N)) t w) - w 0) with hXt
    have hXtm : Measurable Xt :=
      llpath1_measurable_stoppedWindow (cube_isDomain (0 : Vec d) (m N)).1 t₀ τ _
    set L := fun (ω : ℤ → ShellField d) (x : Vec d) ↦
      (cutoffDiffusion hd (hγ N) ν (m N) ω x).toMeasure with hLdef
    have hLP : ∀ ω x, IsProbabilityMeasure (L ω x) := fun ω x ↦
      (cutoffDiffusion hd (hγ N) ν (m N) ω x).2
    set h : (ℤ → ShellField d) × Vec d → ℝ≥0∞ := fun q ↦ ∫⁻ w, Ψ (Xt w) ∂L q.1 q.2 with hh
    have hΨm : Measurable fun w ↦ (Ψ (Xt w) : ℝ≥0∞) :=
      (Ψ.continuous.measurable.comp hXtm).coe_nnreal_ennreal
    have hhm : Measurable h :=
      Paths.measurable_lintegral_cutoffDiffusion (M N) (hM N) hcstar.1 hd (hγ N) ν (m N)
        (f := id) measurable_id
        (Φ := fun q : ((ℤ → ShellField d) × Vec d) × ContinuousPath (Vec d) ↦
          (Ψ (Xt q.2) : ℝ≥0∞)) (hΨm.comp measurable_snd)
    have hhC : ∀ q, h q ≤ CΨ := fun q ↦ by
      refine (lintegral_mono fun w ↦ ENNReal.coe_le_coe.2 (hΨC _)).trans ?_
      have := hLP q.1 q.2
      rw [lintegral_const, measure_univ, mul_one]
    set F : (ℤ → ShellField d) × Vec d → ℝ≥0∞ := fun q ↦ Φ N (cellOf (n N) q.2) q.1 with hF
    have hFm : Measurable F :=
      (measurable_from_prod_countable_right (f := fun q : (Fin d → ℤ) × (ℤ → ShellField d) ↦
        Φ N q.1 q.2) fun y ↦ hΦ N y).comp
        (((gndesc_measurable_cellOf (n N)).comp measurable_snd).prodMk measurable_fst)
    set Δ : (ℤ → ShellField d) × Vec d → ℝ≥0∞ := fun q ↦ ENNReal.ofReal (3 * e N * κ) +
      CΨ * {q : (ℤ → ShellField d) × Vec d | q.1 ∈ B (cellOf (n N) q.2)}.indicator 1 q with hΔ
    have hBq : MeasurableSet {q : (ℤ → ShellField d) × Vec d | q.1 ∈ B (cellOf (n N) q.2)} := by
      have h1 : Measurable fun q : (Fin d → ℤ) × (ℤ → ShellField d) ↦ q.2 ∈ B q.1 :=
        measurable_from_prod_countable_right fun z ↦ measurable_mem.2 (hBm z)
      exact measurableSet_setOfPred.2 (h1.comp
        (((gndesc_measurable_cellOf (n N)).comp measurable_snd).prodMk measurable_fst))
    have hind : Measurable ({q : (ℤ → ShellField d) × Vec d |
        q.1 ∈ B (cellOf (n N) q.2)}.indicator (1 : (ℤ → ShellField d) × Vec d → ℝ≥0∞)) :=
      measurable_one.indicator hBq
    have hΔm : Measurable Δ := by
      rw [hΔ]
      fun_prop
    set P := (M N).P.toMeasure with hP
    set U := llpath1_startLaw d (m N - 2) with hU
    have hcomp : ∀ᵐ ω ∂P, ∀ᵐ x ∂U, h (ω, x) ≤ c0 + Δ (ω, x) ∧ c0 ≤ h (ω, x) + Δ (ω, x) := by
      refine (llpath1_ae_omegaReg (M N) (hM N) hcstar.1).mono fun ω hω ↦ ?_
      have hmem : ∀ᵐ x ∂U, x ∈ cube (0 : Vec d) (m N - 2) :=
        Measure.ae_smul_measure
          (ae_restrict_mem (cube_isDomain (0 : Vec d) (m N - 2)).1.measurableSet) _
      refine hmem.mono fun x hx ↦ ?_
      set z := cellOf (n N) x with hz
      by_cases hbad : ω ∈ B z
      · have hΔC : (CΨ : ℝ≥0∞) ≤ Δ (ω, x) := by
          refine le_add_left (le_of_eq ?_)
          rw [Set.indicator_of_mem (s := {q : (ℤ → ShellField d) × Vec d |
            q.1 ∈ B (cellOf (n N) q.2)}) hbad, Pi.one_apply, mul_one]
        exact ⟨((hhC _).trans hΔC).trans (le_add_self), (hc0C.trans hΔC).trans le_add_self⟩
      have hgood : ω ∈ G z := by
        by_contra h'
        exact hbad (subset_toMeasurable _ _ h')
      have hzm : z ∈ cellIndex d (n N) (m N - 2) := gndesc_cellOf_mem (by omega) hx
      obtain ⟨-, hexit, hpath⟩ := hG z ω hgood ω (Set.mem_insert _ _) x
        (subset_closure (llpath1_mem_cube_cell (l := n N + k - 1) (by omega) x))
      have hΨ' := hpath ψ hψ1 hψL
      have := hLP ω x
      have hstart : ∀ᵐ w ∂L ω x, w 0 = x :=
        Process.ljmartA_ae_start hd (hγ N) ν (m N) hω x
      have hwin := llpath1_abs_integral_window_sub_le (L := L ω x) hstart
        (U := cube (latticePt (n N) z) (n N + k)) (V := cube 0 (m N))
        (cube_isDomain _ _).1 (cube_isDomain _ _).1 (liosc_cube_subset hkm hzm)
        (c := (3 : ℝ) ^ (-n N)) hτ.le ht₀.le (hη0 _ _) hexit hψm hψ1
      have htri : |∫ w, ψ (Xt w) ∂L ω x - ∫ w, ψ (windowOf 0 t₀ 1 fun t ↦ w t) ∂BW| ≤
          3 * e N :=
        (abs_sub_le _ _ _).trans ((add_le_add hwin hΨ').trans_eq (by ring))
      have h1 : h (ω, x) = ENNReal.ofReal (κ * ∫ w, ψ (Xt w) ∂L ω x) :=
        llpath1_lintegral_normalized (f := fun w ↦ Ψ (Xt w))
          (Ψ.continuous.measurable.comp hXtm) hκ fun w ↦ hΨκ _
      have h2 : c0 = ENNReal.ofReal (κ * ∫ w, ψ (windowOf 0 t₀ 1 fun t ↦ w t) ∂BW) :=
        llpath1_lintegral_normalized
          (f := fun w : ContinuousPath (Vec d) ↦ Ψ (windowOf 0 t₀ 1 fun t ↦ w t))
          (Ψ.continuous.measurable.comp hW) hκ fun w ↦ hΨκ _
      have hle : ∀ a b : ℝ, |a - b| ≤ 3 * e N →
          ENNReal.ofReal (κ * a) ≤ ENNReal.ofReal (κ * b) + Δ (ω, x) := by
        intro a b hab
        refine le_trans ?_ (add_le_add le_rfl (le_self_add :
          ENNReal.ofReal (3 * e N * κ) ≤ Δ (ω, x)))
        refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
        have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hab) hκr.le
        linarith
      rw [h1, h2]
      exact ⟨hle _ _ htri, hle _ _ (by rwa [abs_sub_comm])⟩
    have hI : I = ∫⁻ ω, ∫⁻ x, F (ω, x) * h (ω, x) ∂U ∂P := by
      have hGm' : Measurable fun p : (ℤ → ShellField d) × ContinuousPath (Vec d) ↦
          F (p.1, p.2 0) * (Ψ (Xt p.2) : ℝ≥0∞) :=
        (hFm.comp (measurable_fst.prodMk ((ContinuousMap.measurable_eval 0).comp
          measurable_snd))).mul (hΨm.comp measurable_snd)
      refine (llpath1_lintegral_joint (M N) (hM N) hcstar.1 hd (hγ N) (m N) hGm').trans
        (lintegral_congr_ae ((llpath1_ae_omegaReg (M N) (hM N) hcstar.1).mono fun ω hω ↦ ?_))
      refine lintegral_congr fun x ↦ ?_
      rw [hh]
      dsimp only
      rw [← lintegral_const_mul _ hΨm]
      refine lintegral_congr_ae ((Process.ljmartA_ae_start hd (hγ N) ν (m N) hω x).mono
        fun w hw ↦ ?_)
      dsimp only
      rw [hw]
    have hJ' : J = ∫⁻ ω, ∫⁻ x, F (ω, x) ∂U ∂P := by
      have hGm' : Measurable fun p : (ℤ → ShellField d) × ContinuousPath (Vec d) ↦
          F (p.1, p.2 0) :=
        hFm.comp (measurable_fst.prodMk ((ContinuousMap.measurable_eval 0).comp measurable_snd))
      refine (llpath1_lintegral_joint (M N) (hM N) hcstar.1 hd (hγ N) (m N) hGm').trans
        (lintegral_congr_ae ((llpath1_ae_omegaReg (M N) (hM N) hcstar.1).mono fun ω hω ↦ ?_))
      refine lintegral_congr fun x ↦ ?_
      have := hLP ω x
      rw [lintegral_congr_ae (g := fun _ ↦ F (ω, x))
        ((Process.ljmartA_ae_start hd (hγ N) ν (m N) hω x).mono fun w hw ↦ by
          dsimp only
          rw [hw]), lintegral_const, measure_univ, mul_one]
    have hΔint : ∫⁻ ω, ∫⁻ x, Δ (ω, x) ∂U ∂P ≤ ENNReal.ofReal (3 * e N * κ) + CΨ * δ N := by
      rw [lintegral_lintegral_swap (f := fun ω x ↦ Δ (ω, x)) hΔm.aemeasurable]
      refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal (3 * e N * κ) + CΨ * δ N)
        fun x ↦ ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
      have hsec : (fun ω ↦ {q : (ℤ → ShellField d) × Vec d |
          q.1 ∈ B (cellOf (n N) q.2)}.indicator (1 : (ℤ → ShellField d) × Vec d → ℝ≥0∞) (ω, x)) =
          (B (cellOf (n N) x)).indicator 1 := rfl
      have hindm : Measurable fun ω ↦ {q : (ℤ → ShellField d) × Vec d |
          q.1 ∈ B (cellOf (n N) q.2)}.indicator (1 : (ℤ → ShellField d) × Vec d → ℝ≥0∞) (ω, x) :=
        hind.comp measurable_prodMk_right
      rw [hΔ]
      dsimp only
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul _ hindm, hsec, lintegral_indicator_one (hBm _)]
      exact add_le_add le_rfl (mul_le_mul_right (hBP _) _)
    have herr : ∫⁻ ω, ∫⁻ x, F (ω, x) * Δ (ω, x) ∂U ∂P ≤ ε N := by
      refine (lintegral_mono fun ω ↦ lintegral_mono (g := fun x ↦ (K : ℝ≥0∞) * Δ (ω, x))
        fun x ↦ mul_le_mul_left (hΦK _ _ _) _).trans ?_
      simp_rw [lintegral_const_mul' _ _ (ENNReal.coe_ne_top (r := K))]
      exact mul_le_mul_right hΔint _
    have hsplit : ∀ f : (ℤ → ShellField d) × Vec d → ℝ≥0∞, Measurable f →
        ∫⁻ ω, ∫⁻ x, F (ω, x) * (f (ω, x) + Δ (ω, x)) ∂U ∂P =
          ∫⁻ ω, ∫⁻ x, F (ω, x) * f (ω, x) ∂U ∂P + ∫⁻ ω, ∫⁻ x, F (ω, x) * Δ (ω, x) ∂U ∂P := by
      intro f hf
      have h1 : Measurable fun q ↦ F q * f q := hFm.mul hf
      rw [← lintegral_add_left h1.lintegral_prod_right']
      refine lintegral_congr fun ω ↦ ?_
      have h2 : Measurable fun x ↦ F (ω, x) * f (ω, x) := h1.comp measurable_prodMk_left
      rw [← lintegral_add_left h2]
      exact lintegral_congr fun x ↦ mul_add _ _ _
    have hcJ : c0 * J = ∫⁻ ω, ∫⁻ x, F (ω, x) * c0 ∂U ∂P := by
      rw [hJ', ← lintegral_const_mul' _ _ hc0top]
      refine lintegral_congr fun ω ↦ ?_
      rw [← lintegral_const_mul' _ _ hc0top]
      exact lintegral_congr fun x ↦ mul_comm _ _
    constructor
    · rw [hI, hcJ]
      refine le_trans ?_ (add_le_add le_rfl herr)
      rw [← hsplit (fun _ ↦ c0) measurable_const]
      exact lintegral_mono_ae (hcomp.mono fun ω hω ↦ lintegral_mono_ae
        (hω.mono fun x hx ↦ mul_le_mul_right hx.1 _))
    · rw [hcJ, hI]
      refine le_trans ?_ (add_le_add le_rfl herr)
      rw [← hsplit h hhm]
      exact lintegral_mono_ae (hcomp.mono fun ω hω ↦ lintegral_mono_ae
        (hω.mono fun x hx ↦ mul_le_mul_right hx.2 _))
  have hcJt := ENNReal.Tendsto.const_mul (a := c0) hJ (Or.inr hc0top)
  rw [mul_comm j]
  have hlow := ENNReal.Tendsto.sub hcJt hεt (Or.inr ENNReal.zero_ne_top)
  have hupp := hcJt.add hεt
  rw [tsub_zero] at hlow
  rw [add_zero] at hupp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp
    (key.mono fun N h ↦ tsub_le_iff_right.2 h.2) (key.mono fun N h ↦ h.1)

end LagrangianIntermittency.PathLaw
