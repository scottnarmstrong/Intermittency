module

public import LagrangianIntermittency.Tree.Reduction.Defs
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Frozen.cellOf_eq_of_mem
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Genealogy.Split.Basic
import IntermittentField.Genealogy.Translated.Cell
import LagrangianIntermittency.Brownian.Gauss.Project
import LagrangianIntermittency.Tree.Reduction.Compare
import LagrangianIntermittency.Tree.Reduction.Exit
import LagrangianIntermittency.Tree.Reduction.Measurable
import SpontaneousStochasticity.Viscous.Stopped.RestartIntegral

/-! # Lemma 16.2, Step 3: the bound at one scale

`sections/13-tree.tex:59-60`. At one scale, `𝔼[⨍_V |φ − ψ|]` is at most the averaged affine error,
the exit probabilities, the error of the invariance principle, the mean over the cells of a cut-off
of `|𝔹_Q ξ|` above a level `L`, and the probability of the bad event. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology MarkovProcess
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace LagrangianIntermittency.Tree

noncomputable section

variable {d : ℕ}

/-- The cut-off `0 ∨ (|Bξ| − L) ∧ 1`, a continuous bounded majorant of `1_{|Bξ| ≥ L+1}`. -/
@[expose] def treeCut (ξ : Vec d) (L : ℝ) (B : Mat d) : ℝ :=
  min 1 (max 0 (Book.Ch02.vecNorm (matVecMul B ξ) - L))

/-- `treeCut` takes values in `[0,1]`. -/
theorem lltree2_treeCut_mem (ξ : Vec d) (L : ℝ) (B : Mat d) :
    0 ≤ treeCut ξ L B ∧ treeCut ξ L B ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

/-- `treeCut` is continuous in the matrix. -/
theorem lltree2_continuous_treeCut (ξ : Vec d) (L : ℝ) : Continuous (treeCut ξ L) := by
  have hmv : Continuous fun A : Mat d ↦ matVecMul A ξ :=
    continuous_pi fun a ↦ continuous_finsetSum _ fun b _ ↦
      (continuous_id.matrix_elem a b).mul continuous_const
  exact continuous_const.min (continuous_const.max
    ((Brownian.llgauss_continuous_vecNorm.comp hmv).sub continuous_const))

private theorem lltree2_measurable_treeCut (ξ : Vec d) (L : ℝ) : Measurable (treeCut ξ L) := by
  have h : Measurable fun A : Mat d ↦ Book.Ch02.vecNorm (matVecMul A ξ) := by
    refine Brownian.llgauss_continuous_vecNorm.measurable.comp (Measurable.of_eval fun i ↦ ?_)
    unfold matVecMul
    exact Finset.measurable_sum _ fun k _ ↦
      ((measurable_pi_apply k).comp (measurable_pi_apply i)).mul_const _
  exact measurable_const.min (measurable_const.max (h.sub_const L))

/-- The mean over the cells `Q ∈ 𝒞_n(□_{m-2})` of the cut-off of `|𝔹_Q ξ|` above `L`. -/
@[expose] def treeTail [NeZero d] (M : ABKModel d) (m n : ℤ) (ξ : Vec d) (L : ℝ) : ℝ :=
  ∫ ω, cellAvg (cellIndex d n (m - 2)) (fun y ↦
      treeCut ξ L (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω)) ∂M.P.toMeasure

private theorem lltree2_add_swap (a b c d e : ℝ≥0∞) :
    a + 2 * b + 2 * c + (2 * d + e) = a + 2 * d + e + 2 * b + 2 * c := by
  ring

/-- **The bound of Step 3 at one scale** (`13:59-60`). `X y` bounds the affine error on the cube
around the cell `y`, `G` is the good event of the invariance principle (error `e`), `εK` bounds the
exit from `y + □_{n+K'}`, and `L` is the level of the cut-off of `|𝔹_Q ξ|`. -/
theorem lltree2_lintegral_phi_psi_le [NeZero d] (M : ABKModel d) (hd : 2 ≤ d) {γ : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 32) {m n : ℤ} (hn : n ≤ m - 2) (ξ : Vec d) {Φ : Mat d → ℝ → ℝ}
    (hΦm : Measurable (Function.uncurry Φ)) (hΦ1 : ∀ B a, |Φ B a| ≤ 1)
    (hΦL : ∀ B a b, |Φ B a - Φ B b| ≤ |a - b|) {K K' : ℤ} (hK' : 1 ≤ K')
    (X : (Fin d → ℤ) → (ℤ → ShellField d) → ℝ)
    (hXm : ∀ y ∈ cellIndex d n (m - 2), AEMeasurable (X y) M.P.toMeasure)
    (hX0 : ∀ y ω, 0 ≤ X y ω)
    (hX : ∀ y ∈ cellIndex d n (m - 2), ∀ ω, ∀ a ∈ cube (latticePt n y) (n + K'),
      ∀ a' ∈ cube (latticePt n y) (n + K'),
        |continuousSolution M m ξ ω a - continuousSolution M m ξ ω a' -
          vecDot (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) ξ) (a - a')| ≤
          (3 : ℝ) ^ n * X y ω)
    {e δ εK L : ℝ} (he : 0 ≤ e) (hL : 0 ≤ L)
    (hinv : ∀ y ∈ cellIndex d n (m - 2), ∃ G : Set (ℤ → ShellField d),
      M.P.toMeasure Gᶜ ≤ ENNReal.ofReal δ ∧ ∀ ω ∈ G, ∀ x ∈ cube (latticePt n y) n,
        (∀ ψ : Vec d → ℝ, (∀ v, |ψ v| ≤ 1) →
          (∀ v v', |ψ v - ψ v'| ≤ Book.Ch02.vecNorm (v - v')) →
          |∫ w, {w : ContinuousPath (Vec d) | ((diffusiveTime M n).toNNReal : ℝ≥0∞) <
                  ContinuousPath.exitTime (cube (latticePt n y) (n + K)) w}.indicator
                (fun w ↦ ψ ((3 : ℝ) ^ (-n) • (w (diffusiveTime M n).toNNReal - x))) w
              ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure -
            ∫ v, ψ (Real.sqrt 2 • v) ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)| ≤ e) ∧
        (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure
          {w | ContinuousPath.exitTime (cube (latticePt n y) (n + K)) w ≤
            ENNReal.ofReal (2 * diffusiveTime M n)} ≤ ENNReal.ofReal e)
    (hexit : ∀ y ∈ cellIndex d n (m - 2), ∀ x ∈ cube (latticePt n y) n,
      ∫⁻ ω, (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure
          {w | ContinuousPath.exitTime (cube (latticePt n y) (n + K')) w ≤
            ENNReal.ofReal (diffusiveTime M n)} ∂M.P.toMeasure ≤ ENNReal.ofReal εK) :
    ∫⁻ p, ENNReal.ofReal |treePhi M hd hγ m n ξ Φ p.1 p.2 - treePsi M m n ξ Φ p.1 p.2|
        ∂treeStart M m ≤
      (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦ X y ω) ∂M.P.toMeasure) +
      2 * (∫⁻ p, (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m p.1 p.2).toMeasure
          {w | ContinuousPath.exitTime (cube 0 (m - 2)) w ≤
            ENNReal.ofReal (diffusiveTime M n)} ∂treeStart M m) +
      (2 * ENNReal.ofReal εK + ENNReal.ofReal ((L + 3) * e)) +
      2 * ENNReal.ofReal (treeTail M m n ξ L) +
      2 * ENNReal.ofReal δ := by
  classical
  set P := M.P.toMeasure with hP
  set I := cellIndex d n (m - 2) with hI
  have : Fintype I := (finite_cellIndex d n (m - 2)).fintype
  set V := cube (0 : Vec d) (m - 2) with hV
  set μ : Measure (Vec d) := volume[|V] with hμ
  have : IsProbabilityMeasure μ := lltree2_isProbabilityMeasure_cond (d := d) (m - 2)
  have hstart : treeStart M m = P.prod μ := rfl
  set Q : (Fin d → ℤ) → Set (Vec d) := fun y ↦ cube (latticePt n y) n with hQ
  have hQm : ∀ y, MeasurableSet (Q y) := fun y ↦ measurableSet_cube _ _
  -- all cells have the same measure
  have hQV : ∀ y ∈ I, Q y ⊆ V := fun y hy ↦ gncells_cube_sub hn hy
  have hvol : ∀ x : Vec d, volume (cube x n) = volume (openCubeSet (originCube d n)) := fun x ↦ by
    rw [cube, measure_vadd]
  set c : ℝ≥0∞ := (volume V)⁻¹ * volume (openCubeSet (originCube d n)) with hc
  have hμQ : ∀ y ∈ I, μ (Q y) = c := fun y hy ↦ by
    rw [hμ, cond_apply (measurableSet_cube _ _), Set.inter_eq_self_of_subset_right (hQV y hy),
      hc, hQ, hvol]
  have hcard : c * (Fintype.card I : ℝ≥0∞) = 1 := by
    have h1 : μ (⋃ i : I, Q i) = 1 := by
      have e : (⋃ i : I, Q i) = treeCellSet d n m := by
        rw [treeCellSet_eq_biUnion, Set.iUnion_coe_set]
      have hVV : μ V = 1 := by
        have h0 : volume V ≠ 0 := fun h ↦ by
          have h2 : μ Set.univ = 0 := by
            rw [hμ, cond_eq_zero_of_meas_eq_zero h]
            rfl
          rw [measure_univ] at h2
          exact one_ne_zero h2
        exact cond_apply_self h0 (volume_cube_lt_top 0 _).ne
      rw [e, ← hVV]
      exact measure_congr (cond_absolutelyContinuous.ae_eq (treeCellSet_ae_eq hn))
    rw [measure_iUnion ?_ fun i : I ↦ hQm i, tsum_fintype,
      Finset.sum_congr rfl fun (i : I) _ ↦ hμQ i i.2, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_comm] at h1
    · exact h1
    · intro i j hij
      refine Set.disjoint_left.2 fun x hi hj ↦ hij (Subtype.ext ?_)
      rw [← cellOf_eq_of_mem hi, ← cellOf_eq_of_mem hj]
  have hcinv : c = (Fintype.card I : ℝ≥0∞)⁻¹ := ENNReal.eq_inv_of_mul_eq_one_left hcard
  -- the terms attached to a cell
  set g : (Fin d → ℤ) → (ℤ → ShellField d) → ℝ := fun y ω ↦
    treeCut ξ L (cubeMatrix M.nu_pos m 0 (Q y) ω) with hg
  have hg0 : ∀ y ω, 0 ≤ g y ω := fun y ω ↦ (lltree2_treeCut_mem ξ L _).1
  have hgm : ∀ y ∈ I, AEMeasurable (g y) P := fun y hy ↦ by
    have hsub : Q y ⊆ cube (0 : Vec d) m :=
      (hQV y hy).trans (gnsplit_cube_mono (by omega))
    exact (lltree2_measurable_treeCut ξ L).comp_aemeasurable
      (gndesc_aemeasurable_cubeMatrix M m 0 (hQm y) hsub)
  have htail : ENNReal.ofReal (treeTail M m n ξ L) =
      ∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ g y ω) ∂P := by
    refine ofReal_integral_eq_lintegral_ofReal (f := fun ω ↦ cellAvg I fun y ↦ g y ω) ?_
      (ae_of_all _ fun ω ↦ ?_)
    · simp only [cellAvg, finsum_eq_sum_of_fintype]
      refine (integrable_finsetSum _ fun y _ ↦ ?_).div_const _
      refine Integrable.of_bound (hgm y y.2).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (hg0 _ _)]
      exact (lltree2_treeCut_mem ξ L _).2
    · simp only [cellAvg, finsum_eq_sum_of_fintype]
      exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ hg0 _ _) (Nat.cast_nonneg _)
  choose! G hGP hG using hinv
  set T : (Fin d → ℤ) → Set (ℤ → ShellField d) := fun y ↦ toMeasurable P (G y)ᶜ with hT
  set PV : (ℤ → ShellField d) → Vec d → ℝ≥0∞ := fun ω x ↦
    (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure
      {w | ContinuousPath.exitTime V w ≤ ENNReal.ofReal (diffusiveTime M n)} with hPV
  have hexm : ∀ O : Set (Vec d), IsOpen O → Measurable fun p : (ℤ → ShellField d) × Vec d ↦
      (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m p.1 p.2).toMeasure
        {w | ContinuousPath.exitTime O w ≤ ENNReal.ofReal (diffusiveTime M n)} := fun O hO ↦
    lltree2_measurable_law_apply hd hγ _ _
      (measurableSet_le (ContinuousPath.measurable_exitTime _ hO) measurable_const)
  have hPVm : Measurable (Function.uncurry PV) := hexm V (cube_isDomain (0 : Vec d) _).1
  set F : (Fin d → ℤ) → ℝ≥0∞ := fun y ↦
    (∫⁻ ω, ENNReal.ofReal (X y ω) ∂P) + 2 * (∫⁻ ω, ENNReal.ofReal (g y ω) ∂P) + 2 * P (T y)
    with hF
  set R : Vec d → ℝ≥0∞ := fun x ↦
    2 * (∫⁻ ω, PV ω x ∂P) + (2 * ENNReal.ofReal εK + ENNReal.ofReal ((L + 3) * e)) with hR
  have hae : ∀ᵐ x ∂μ,
      ∫⁻ ω, ENNReal.ofReal |treePhi M hd hγ m n ξ Φ ω x - treePsi M m n ξ Φ ω x| ∂P ≤
        (∑ i : I, (Q i).indicator (fun _ ↦ F i) x) + R x := by
    have h : ∀ᵐ x ∂μ, x ∈ treeCellSet d n m := by
      have e : treeCellSet d n m =ᵐ[μ] V :=
        cond_absolutelyContinuous.ae_eq (treeCellSet_ae_eq hn)
      filter_upwards [ae_cond_mem (measurableSet_cube (0 : Vec d) (m - 2)), e.mem_iff]
        with x hx h
      exact h.2 hx
    filter_upwards [h] with x hx
    rw [treeCellSet_eq_biUnion] at hx
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 hx
    have hFy : F y ≤ ∑ i : I, (Q i).indicator (fun _ ↦ F i) x := by
      refine le_trans ?_ (Finset.single_le_sum_of_canonicallyOrdered
        (f := fun i : I ↦ (Q i).indicator (fun _ ↦ F i) x)
        (Finset.mem_univ (⟨y, hy⟩ : I)))
      rw [Set.indicator_of_mem (show x ∈ Q y from hxy)]
    refine le_trans ?_ (add_le_add hFy le_rfl)
    set W := cube (latticePt n y) (n + K') with hW
    set PW : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦
      (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure
        {w | ContinuousPath.exitTime W w ≤ ENNReal.ofReal (diffusiveTime M n)} with hPW
    have hpt : ∀ ω, ENNReal.ofReal |treePhi M hd hγ m n ξ Φ ω x - treePsi M m n ξ Φ ω x| ≤
        ENNReal.ofReal (X y ω) + 2 * PV ω x + 2 * PW ω + ENNReal.ofReal ((L + 3) * e) +
          2 * ENNReal.ofReal (g y ω) + 2 * (T y).indicator 1 ω := by
      intro ω
      by_cases hω : ω ∈ T y
      · refine le_trans ?_ le_add_self
        rw [Set.indicator_of_mem hω, Pi.one_apply, mul_one, ← ENNReal.ofReal_ofNat 2]
        refine ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans ?_)
        have h1 := lltree2_abs_treePhi_le M hd hγ m n ξ hΦ1 ω x
        have h2 := lltree2_abs_treePsi_le M m n ξ hΦ1 ω x
        linarith
      have hωG : ω ∈ G y := by
        by_contra h
        exact hω (subset_toMeasurable P _ h)
      have hB := lltree2_treeB_of_mem M ω hy hxy
      have hbound := lltree2_abs_phi_sub_psi_le M hd hγ ξ hΦm hΦ1 hΦL ω hy hn hxy (K := K)
        hK' (X := X y ω) (e := e) (L := L) (hB ▸ hX y hy ω) he hL (hG y hy ω hωG x hxy).1
        (hG y hy ω hωG x hxy).2
      rw [hB] at hbound
      refine (ENNReal.ofReal_le_ofReal hbound).trans (le_trans ?_ le_self_add)
      have hreal : ∀ O : Set (Vec d), ENNReal.ofReal
          (2 * (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure.real
            {w | ContinuousPath.exitTime O w ≤ ENNReal.ofReal (diffusiveTime M n)}) =
          2 * (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure
            {w | ContinuousPath.exitTime O w ≤ ENNReal.ofReal (diffusiveTime M n)} := fun O ↦ by
        have := (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).2
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ofReal_measureReal]
      refine ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_add_le.trans
        (add_le_add (ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_add_le.trans
          (add_le_add le_rfl (hreal V).le)) (hreal W).le)) le_rfl)) ?_)
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
      exact le_rfl
    have hm1 : AEMeasurable (fun ω ↦ ENNReal.ofReal (X y ω)) P := (hXm y hy).ennreal_ofReal
    have hm2 : Measurable fun ω ↦ 2 * PV ω x :=
      (hPVm.comp (measurable_prodMk_right (y := x))).const_mul _
    have hm3 : Measurable fun ω ↦ 2 * PW ω :=
      ((hexm W (cube_isDomain (latticePt n y) _).1).comp
        (measurable_prodMk_right (y := x))).const_mul _
    have hm5 : AEMeasurable (fun ω ↦ 2 * ENNReal.ofReal (g y ω)) P :=
      (hgm y hy).ennreal_ofReal.const_mul _
    have hm6 : Measurable fun ω ↦ 2 * (T y).indicator (1 : (ℤ → ShellField d) → ℝ≥0∞) ω :=
      (measurable_one.indicator (measurableSet_toMeasurable _ _)).const_mul _
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_right' _ hm6.aemeasurable, lintegral_add_right' _ hm5,
      lintegral_add_right' _ aemeasurable_const, lintegral_add_right' _ hm3.aemeasurable,
      lintegral_add_right' _ hm2.aemeasurable, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
      lintegral_indicator_one (measurableSet_toMeasurable _ _)]
    have h3 : 2 * (∫⁻ ω, PW ω ∂P) ≤ 2 * ENNReal.ofReal εK :=
      mul_le_mul_right (hexit y hy x hxy) 2
    refine le_trans (add_le_add (add_le_add (add_le_add (add_le_add le_rfl h3) le_rfl) le_rfl)
      le_rfl) (le_of_eq ?_)
    simp only [hF, hR, hT]
    ring
  -- integrate over the point
  obtain ⟨Fφ, hFφ, hφe⟩ := lltree2_exists_measurable_treePhi M hd hγ hn ξ hΦm
  obtain ⟨Fψ, hFψ, hψe⟩ := lltree2_exists_measurable_treePsi M hn ξ hΦm
  have hjoint : AEMeasurable (fun p : (ℤ → ShellField d) × Vec d ↦
      ENNReal.ofReal |treePhi M hd hγ m n ξ Φ p.1 p.2 - treePsi M m n ξ Φ p.1 p.2|)
      (P.prod μ) := by
    refine ⟨fun p ↦ ENNReal.ofReal |Fφ p - Fψ p|, ?_, ?_⟩
    · exact ((hFφ.sub hFψ).norm).ennreal_ofReal
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hφe,
        Measure.quasiMeasurePreserving_fst.ae hψe] with p h1 h2
      rw [h1, h2]
  have hsm : Measurable fun x ↦ ∑ i : I, (Q i).indicator (fun _ ↦ F i) x :=
    Finset.measurable_sum _ fun i _ ↦ measurable_const.indicator (hQm i)
  have hPVx : Measurable fun x ↦ ∫⁻ ω, PV ω x ∂P := hPVm.lintegral_prod_left'
  rw [hstart, lintegral_prod_symm _ hjoint]
  refine (lintegral_mono_ae hae).trans ?_
  rw [lintegral_add_left hsm,
    lintegral_finsetSum _ fun (i : I) _ ↦ measurable_const.indicator (hQm i),
    Finset.sum_congr rfl fun (i : I) _ ↦ by rw [lintegral_indicator_const (hQm i), hμQ i i.2],
    ← Finset.sum_mul, mul_comm, hcinv]
  have hRint : ∫⁻ x, R x ∂μ =
      2 * (∫⁻ p, PV p.1 p.2 ∂P.prod μ) +
        (2 * ENNReal.ofReal εK + ENNReal.ofReal ((L + 3) * e)) := by
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
      lintegral_prod_symm (fun p ↦ PV p.1 p.2) hPVm.aemeasurable]
  have hsum : (Fintype.card I : ℝ≥0∞)⁻¹ * ∑ i : I, F i ≤
      (∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ X y ω) ∂P) +
        2 * (∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ g y ω) ∂P) + 2 * ENNReal.ofReal δ := by
    have havg : ∀ f : I → (ℤ → ShellField d) → ℝ, (∀ i, AEMeasurable (f i) P) →
        (∀ i ω, 0 ≤ f i ω) → ∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ f y ω) ∂P =
          (Fintype.card I : ℝ≥0∞)⁻¹ * ∑ i, ∫⁻ ω, ENNReal.ofReal (f i ω) ∂P := fun f hf hf0 ↦ by
      simp only [cellAvg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
      exact gndesc_lintegral_avg f hf hf0
    rw [havg (fun i ω ↦ X i ω) (fun i ↦ hXm i i.2) (fun i ω ↦ hX0 _ _),
      havg (fun i ω ↦ g i ω) (fun i ↦ hgm i i.2) (fun i ω ↦ hg0 _ _)]
    simp only [hF, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
    rw [mul_left_comm (Fintype.card I : ℝ≥0∞)⁻¹ 2,
      mul_left_comm (Fintype.card I : ℝ≥0∞)⁻¹ 2 (∑ i : I, P (T i))]
    refine add_le_add le_rfl (mul_le_mul_right ?_ 2)
    have h : ∑ i : I, P (T i) ≤ (Fintype.card I : ℝ≥0∞) * ENNReal.ofReal δ := by
      refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal δ) fun (i : I) _ ↦ ?_).trans_eq
        (by rw [Finset.card_univ, nsmul_eq_mul])
      simp only [hT, measure_toMeasurable]
      exact hGP i i.2
    refine (mul_le_mul_right h _).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left' (ENNReal.inv_mul_le_one _)
  rw [hRint, htail]
  exact (add_le_add hsum le_rfl).trans (lltree2_add_swap _ _ _ _ _).le

end

end LagrangianIntermittency.Tree
