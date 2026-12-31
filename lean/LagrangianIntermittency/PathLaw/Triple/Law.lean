module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cellOf
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.energyTensor
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import LagrangianIntermittency.Frozen.Defs.lagExpect
public import LagrangianIntermittency.Frozen.Defs.stoppedTime
public import LagrangianIntermittency.Frozen.Defs.windowOf
public import MatrixChaos.Frozen.Defs.brownianSL
public import SpontaneousStochasticity.Brown.Path
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import IntermittentField.Frozen.tendsto_cell_uniform
import LagrangianIntermittency.Laws.Joint.Product
import LagrangianIntermittency.PathLaw.Triple.Decouple
import LagrangianIntermittency.PathLaw.Triple.Start
import LagrangianIntermittency.PathLaw.Triple.Window
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Analysis.Matrix.Normed

/-!
# The law of the triple `(𝔹_Q, 𝕐_Q, X̃)` (Theorem 3.18(a), 11:59–65)

`(𝔹_Q, 𝕐_Q, X̃) → (F_λ, e^{−λ}F_λᵗF_λ, √2 W)` in law, with `W` independent of `F_λ`: the products
of bounded Lipschitz tests of the cell and of the path factorize in the limit
(`llpath1_tendsto_decouple`), and the cell tensors converge by *The intermittent field*, Corollary
3.7(a).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal Topology Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency.PathLaw

variable {d : ℕ}

/-- The expectation of the cell average of a bounded continuous test `Φ ≥ 0`, as a lower
integral. -/
private theorem llpath1_lintegral_cellAvg {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {S : Set (Fin d → ℤ)} (hS : S.Finite) (Φ : E →ᵇ ℝ≥0) {X : (Fin d → ℤ) → Ω → E}
    (hX : ∀ y ∈ S, AEMeasurable (X y) P) :
    ∫⁻ ω, ENNReal.ofReal (cellAvg S fun y ↦ (Φ (X y ω) : ℝ)) ∂P =
      ENNReal.ofReal (∫ ω, cellAvg S (fun y ↦ (Φ (X y ω) : ℝ)) ∂P) := by
  have := hS.fintype
  have hfm : AEMeasurable (fun ω ↦ cellAvg S fun y ↦ (Φ (X y ω) : ℝ)) P := by
    simp only [cellAvg, finsum_eq_sum_of_fintype]
    refine (Finset.aemeasurable_fun_sum _ fun y _ ↦ ?_).div_const _
    exact (NNReal.continuous_coe.comp Φ.continuous).measurable.comp_aemeasurable (hX y y.2)
  have h0 : ∀ ω, 0 ≤ cellAvg S fun y ↦ (Φ (X y ω) : ℝ) := fun ω ↦
    div_nonneg (finsum_nonneg fun _ ↦ NNReal.coe_nonneg _) (Nat.cast_nonneg _)
  have hC : ∀ ω, (cellAvg S fun y ↦ (Φ (X y ω) : ℝ)) ≤ nndist Φ 0 := fun ω ↦ by
    rw [cellAvg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
    refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (NNReal.coe_nonneg _) ?_
    refine (Finset.sum_le_card_nsmul _ _ (nndist Φ 0 : ℝ) fun y _ ↦ ?_).trans_eq ?_
    · exact_mod_cast BoundedContinuousFunction.NNReal.upper_bound Φ (X y ω)
    · rw [Finset.card_univ, nsmul_eq_mul, mul_comm]
  refine (ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ h0)).symm
  refine Integrable.of_bound hfm.aestronglyMeasurable (nndist Φ 0) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (h0 ω)]
  exact hC ω

/-- **Theorem 3.18(a)** (`01-statements.tex:373`), the second conjunct of `tendsto_law_path`:
`(𝔹_Q, 𝕐_Q, X̃) → (F_λ, e^{−λ}F_λᵗF_λ, √2 W)` in law, with `W` independent of `F_λ`. -/
theorem llpath1_tendsto_law_triple (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (R : ℝ) (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ)
    (hmn : Tendsto (fun N ↦ m N - n N) atTop atTop)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (t₀ : ℝ) (ht₀ : 0 < t₀) :
    haveI : NeZero d := ⟨by omega⟩
    let E : ℕ → ((ℤ → ShellField d) → ContinuousPath (Vec d) → ℝ≥0∞) → ℝ≥0∞ := fun N G ↦
      lagExpect (M N) hd (hγ N) (m N) G
    let τ : ℕ → ℝ := fun N ↦ diffusiveTime (M N) (n N)
    let U : ℕ → Set (Vec d) := fun N ↦ cube 0 (m N)
    let Q : ℕ → ContinuousPath (Vec d) → Set (Vec d) := fun N w ↦
      cube (latticePt (n N) (cellOf (n N) (w 0))) (n N)
    let B : ℕ → (ℤ → ShellField d) → ContinuousPath (Vec d) → Mat d := fun N ω w ↦
      cubeMatrix (M N).nu_pos (m N) 0 (Q N w) ω
    let Y : ℕ → (ℤ → ShellField d) → ContinuousPath (Vec d) → Mat d := fun N ω w ↦
      energyTensor (M N) (m N) (Q N w) ω
    let Xt : ℕ → ContinuousPath (Vec d) → C(Set.Icc (0 : ℝ) t₀, Vec d) := fun N w ↦
      windowOf 0 t₀ (τ N) fun t ↦ (3 : ℝ) ^ (-n N) • (w (stoppedTime (U N) t w) - w 0)
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)),
      let F : Ω₀ → Mat d := MatrixChaos.brownianSL hG₀ lam.toNNReal
      let BW : Measure (ContinuousPath (Vec d)) :=
        (Brown.brownianPathLaw (d := d) ⟨1, one_pos⟩ 0).toMeasure
      let W : ContinuousPath (Vec d) → C(Set.Icc (0 : ℝ) t₀, Vec d) := fun w ↦
        windowOf 0 t₀ 1 fun t ↦ w t
      ∀ f : (Mat d × Mat d × C(Set.Icc (0 : ℝ) t₀, Vec d)) →ᵇ ℝ≥0,
        Tendsto (fun N ↦ E N fun ω w ↦ f (B N ω w, Y N ω w, Xt N w)) atTop
          (𝓝 (∫⁻ ω₀, ∫⁻ w, f (F ω₀, Real.exp (-lam) • ((F ω₀).transpose * F ω₀), W w) ∂BW
            ∂P₀)) := by
  have : NeZero d := ⟨by omega⟩
  have : BorelSpace (Mat d) :=
    ⟨(inferInstance : BorelSpace (Fin d → Fin d → ℝ)).measurable_eq⟩
  have : SecondCountableTopology (Mat d) :=
    (inferInstance : SecondCountableTopology (Fin d → Fin d → ℝ))
  intro E τ U Q B Y Xt Ω₀ _ P₀ _ G₀ hG₀ F BW W f
  have : IsProbabilityMeasure BW := (Brown.brownianPathLaw (d := d) ⟨1, one_pos⟩ 0).2
  -- pass to the tail of the sequence on which `n ≤ m - 2`
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hmn.eventually_ge_atTop 2)
  refine (tendsto_add_atTop_iff_nat N₀).1 ?_
  have hshift : Tendsto (fun k : ℕ ↦ k + N₀) atTop atTop := tendsto_add_atTop_nat N₀
  have hnm : ∀ k, n (k + N₀) ≤ m (k + N₀) - 2 := fun k ↦ by
    have := hN₀ (k + N₀) (by omega)
    omega
  have HC := IntermittentField.tendsto_cell_uniform d hd cstar hcstar R (fun k ↦ γ (k + N₀))
    (fun k ↦ (hγ (k + N₀)).1) (hγ0.comp hshift) (fun k ↦ M (k + N₀)) (fun k ↦ hM _)
    (fun k ↦ hRot _) (fun k ↦ m (k + N₀)) (fun k ↦ n (k + N₀)) hnm (fun k ↦ hϱ _) lam hlam
    (hlim.comp hshift) Ω₀ P₀ G₀ hG₀
  obtain ⟨hXm, hbdd, hgrow⟩ := HC
  set X : ℕ → (Fin d → ℤ) → (ℤ → ShellField d) → Mat d × Mat d := fun k y ω ↦
    (cubeMatrix (M (k + N₀)).nu_pos (m (k + N₀)) 0 (cube (latticePt (n (k + N₀)) y)
        (n (k + N₀))) ω,
      energyTensor (M (k + N₀)) (m (k + N₀)) (cube (latticePt (n (k + N₀)) y) (n (k + N₀))) ω)
    with hX
  set Yc : Ω₀ → Mat d × Mat d := fun ω₀ ↦
    (F ω₀, Real.exp (-lam) • ((F ω₀).transpose * F ω₀)) with hYc
  have hYm : AEMeasurable Yc P₀ := by
    have hco : ∀ g : Mat d × Mat d → ℝ, Continuous g → (∀ x, ‖g x‖ ≤ ‖x‖) →
        AEMeasurable (fun ω₀ ↦ g (Yc ω₀)) P₀ := fun g hg hle ↦
      (hgrow g hg ⟨1, 1, fun x ↦ by
        rw [Real.rpow_one, one_mul, ← Real.norm_eq_abs]
        exact (hle x).trans (by linarith)⟩).2.1.aemeasurable
    have h1 : AEMeasurable (fun ω₀ ↦ (Yc ω₀).1) P₀ :=
      AEMeasurable.of_eval fun i ↦ AEMeasurable.of_eval fun j ↦
        hco (fun x ↦ x.1 i j) (by fun_prop) fun x ↦
          (Matrix.norm_entry_le_entrywise_sup_norm x.1).trans (norm_fst_le x)
    have h2 : AEMeasurable (fun ω₀ ↦ (Yc ω₀).2) P₀ :=
      AEMeasurable.of_eval fun i ↦ AEMeasurable.of_eval fun j ↦
        hco (fun x ↦ x.2 i j) (by fun_prop) fun x ↦
          (Matrix.norm_entry_le_entrywise_sup_norm x.2).trans (norm_snd_le x)
    exact h1.prodMk h2
  have hW : Measurable W := by
    have h := llpath1_measurable_window (d := d) t₀ 1 1 0
    simp only [one_smul, sub_zero] at h
    exact h
  set νc : Measure (Mat d × Mat d) := P₀.map Yc with hνc
  set νw : Measure C(Set.Icc (0 : ℝ) t₀, Vec d) := BW.map W with hνw
  have : IsProbabilityMeasure νc := (Measure.isProbabilityMeasure_map_iff hYm).2 inferInstance
  have : IsProbabilityMeasure νw :=
    (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).2 inferInstance
  set μ : ℕ → Measure ((ℤ → ShellField d) × ContinuousPath (Vec d)) := fun k ↦
    Laws.lljoint_law (M (k + N₀)) hd (hγ (k + N₀)) (m (k + N₀)) with hμ
  have : ∀ k, IsProbabilityMeasure (μ k) := fun k ↦
    Laws.lljoint_isProbabilityMeasure _ (hM _) hcstar.1 hd (hγ _) _
  have hex := fun k ↦ llpath1_exists_measurable
    (finite_cellIndex d (n (k + N₀)) (m (k + N₀) - 2)).countable (hXm k)
  choose X' hX'm hX'e using hex
  have hae : ∀ k, ∀ᵐ p ∂μ k, X k (cellOf (n (k + N₀)) (p.2 0)) p.1 =
      X' k (cellOf (n (k + N₀)) (p.2 0)) p.1 := fun k ↦
    llpath1_ae_cells _ (hM _) hcstar.1 hd (hγ _) (hnm k) (hX'e k)
  have hXQ : ∀ k, AEMeasurable (fun p ↦ X k (cellOf (n (k + N₀)) (p.2 0)) p.1) (μ k) := fun k ↦
    llpath1_aemeasurable_cells _ (hM _) hcstar.1 hd (hγ _) (hnm k) (hXm k)
  have hXtm : ∀ k, Measurable fun p : (ℤ → ShellField d) × ContinuousPath (Vec d) ↦
      Xt (k + N₀) p.2 := fun k ↦
    (llpath1_measurable_stoppedWindow (cube_isDomain (0 : Vec d) (m (k + N₀))).1 t₀ _ _).comp
      measurable_snd
  have hprod : ∀ (Φ : (Mat d × Mat d) →ᵇ ℝ≥0) (Ψ : C(Set.Icc (0 : ℝ) t₀, Vec d) →ᵇ ℝ≥0),
      (∃ L, LipschitzWith L Φ) → (∃ L, LipschitzWith L Ψ) →
      Tendsto (fun k ↦ ∫⁻ p, (Φ (X k (cellOf (n (k + N₀)) (p.2 0)) p.1) : ℝ≥0∞) *
          Ψ (Xt (k + N₀) p.2) ∂μ k) atTop (𝓝 ((∫⁻ x, Φ x ∂νc) * ∫⁻ y, Ψ y ∂νw)) := by
    intro Φ Ψ _ hΨ
    have hΦm : Measurable fun x ↦ (Φ x : ℝ≥0∞) := Φ.continuous.measurable.coe_nnreal_ennreal
    have hJ : Tendsto (fun k ↦ ∫⁻ p, (Φ (X' k (cellOf (n (k + N₀)) (p.2 0)) p.1) : ℝ≥0∞) ∂μ k)
        atTop (𝓝 (∫⁻ x, Φ x ∂νc)) := by
      set g : (Mat d × Mat d) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
        (fun x ↦ (Φ x : ℝ)) (NNReal.continuous_coe.comp Φ.continuous) (nndist Φ 0) fun x ↦ by
          rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
          exact_mod_cast BoundedContinuousFunction.NNReal.upper_bound Φ x with hg
      have hlimit : ENNReal.ofReal (∫ ω₀, g (Yc ω₀) ∂P₀) = ∫⁻ x, Φ x ∂νc := by
        have hi : Integrable (fun ω₀ ↦ g (Yc ω₀)) P₀ :=
          Integrable.of_bound (g.continuous.measurable.comp_aemeasurable hYm).aestronglyMeasurable
            ‖g‖ (ae_of_all _ fun _ ↦ g.norm_coe_le_norm _)
        rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ NNReal.coe_nonneg _),
          hνc, lintegral_map' hΦm.aemeasurable hYm]
        exact lintegral_congr fun _ ↦ ENNReal.ofReal_coe_nnreal
      rw [← hlimit]
      refine (ENNReal.tendsto_ofReal (hbdd g)).congr fun k ↦ ?_
      refine (llpath1_lintegral_cellAvg (finite_cellIndex d _ _) Φ (hXm k)).symm.trans ?_
      rw [← llpath1_lintegral_cells _ (hM _) hcstar.1 hd (hγ _) (hnm k)
        (F := fun y ω ↦ (Φ (X k y ω) : ℝ))
        (fun y hy ↦ (NNReal.continuous_coe.comp Φ.continuous).measurable.comp_aemeasurable
          (hXm k y hy)) (fun _ _ ↦ NNReal.coe_nonneg _)]
      refine lintegral_congr_ae ((hae k).mono fun p hp ↦ ?_)
      dsimp only
      rw [ENNReal.ofReal_coe_nnreal, hp]
    have h := llpath1_tendsto_decouple hd hcstar (γ := fun k ↦ γ (k + N₀)) (fun k ↦ hγ _)
      (hγ0.comp hshift) (M := fun k ↦ M (k + N₀)) (fun k ↦ hM _) (fun k ↦ hRot _)
      (m := fun k ↦ m (k + N₀)) (n := fun k ↦ n (k + N₀)) (hmn.comp hshift) ht₀ Ψ hΨ
      (fun k y ω ↦ (Φ (X' k y ω) : ℝ≥0∞)) (fun k y ↦ hΦm.comp (hX'm k y)) (nndist Φ 0)
      (fun k y ω ↦ ENNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound Φ _)) hJ
    have hΨW : ∫⁻ y, Ψ y ∂νw = ∫⁻ w, Ψ (W w) ∂BW :=
      lintegral_map Ψ.continuous.measurable.coe_nnreal_ennreal hW
    rw [hΨW]
    refine h.congr fun k ↦ lintegral_congr_ae ((hae k).mono fun p hp ↦ ?_)
    dsimp only
    rw [hp]
  set h : ((Mat d × Mat d) × C(Set.Icc (0 : ℝ) t₀, Vec d)) →ᵇ ℝ≥0 :=
    f.compContinuous ⟨fun q ↦ (q.1.1, q.1.2, q.2), by fun_prop⟩ with hh
  have : @BorelSpace (Mat d × Mat d)
      (inferInstance : PseudoMetricSpace (Mat d × Mat d)).toUniformSpace.toTopologicalSpace _ :=
    ⟨(inferInstance : BorelSpace (Mat d × Mat d)).measurable_eq⟩
  have hfin := Laws.lljoint_tendsto_prod (μ := μ)
    (X := fun k p ↦ X k (cellOf (n (k + N₀)) (p.2 0)) p.1) (Y := fun k p ↦ Xt (k + N₀) p.2)
    hXQ (fun k ↦ (hXtm k).aemeasurable) hprod h
  have hlimit : ∫⁻ q, h q ∂(νc.prod νw) = ∫⁻ ω₀, ∫⁻ w,
      f (F ω₀, Real.exp (-lam) • ((F ω₀).transpose * F ω₀), W w) ∂BW ∂P₀ := by
    have hhm : Measurable fun q ↦ (h q : ℝ≥0∞) := h.continuous.measurable.coe_nnreal_ennreal
    rw [lintegral_prod _ hhm.aemeasurable, hνc,
      lintegral_map' hhm.lintegral_prod_right'.aemeasurable hYm]
    refine lintegral_congr fun ω₀ ↦ ?_
    rw [hνw, lintegral_map (f := fun y ↦ (h (Yc ω₀, y) : ℝ≥0∞))
      (hhm.comp measurable_prodMk_left) hW]
    rfl
  rw [← hlimit]
  refine hfin.congr fun k ↦ ?_
  exact (llpath1_lagExpect_eq (M (k + N₀)) (hM _) hcstar.1 hd (hγ _) (m (k + N₀))
    (G := fun ω w ↦ (f (B (k + N₀) ω w, Y (k + N₀) ω w, Xt (k + N₀) w) : ℝ≥0∞))
    (h.continuous.measurable.coe_nnreal_ennreal.comp_aemeasurable
      ((hXQ k).prodMk (hXtm k).aemeasurable))).symm

end LagrangianIntermittency.PathLaw
