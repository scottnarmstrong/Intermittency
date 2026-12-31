module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.pairScale
public import IntermittentField.Frozen.Defs.height
public import MatrixChaos.Frozen.Defs.IsEdgeFamily
public import MatrixChaos.Frozen.Defs.IsTreeData
public import MatrixChaos.Frozen.Defs.RootedMetricTree_branchHeight
public import MatrixChaos.Frozen.Defs.RootedMetricTree_edgeProduct
public import MatrixChaos.Frozen.Defs.RootedMetricTree_height
public import MatrixChaos.Frozen.Defs.brownianSL
public import LagrangianIntermittency.Tree.Gauss.Cells
public import LagrangianIntermittency.Tree.Gauss.Coef
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.Defs.Box
import IntermittentField.Frozen.tendsto_cells_translated
import IntermittentField.Genealogy.Descent.Point
import IntermittentField.Genealogy.Descent.Strip
import LagrangianIntermittency.Tree.Gauss.Null
import Mathlib.Topology.Metrizable.Uniformity

/-! # Lemma 16.1: cells at Gaussian displacements (`e.tree.gauss`)

`sections/13-tree.tex:3-20`. `x₁` uniform in `□_{m-2}`, `N_l` standard Gaussian vectors, `Z_j` standard
Gaussians, all independent of each other and of the shells, `x_j = x₁ + r_j` with
`r_j = ∑_{l<j} √(2α_l) 3^{s_l} N_l` (`treeShift`). The expectation over `(ω, x₁, (N_l), (Z_j))` is the
integral against `treeMeasure`, and the integrand is `treeTest`. Given `(N_l)`, the point `x₁` is essentially
uniform in the set of `x` with every `x + r_j ∈ □_{m-2}`, and *The intermittent field*, Theorem 3.6(a)
(`IntermittentField.tendsto_cells_translated`) applies along a subsequence on which the coefficients of the
displacements converge. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency.Tree

noncomputable section

variable {d r : ℕ}

/-- The law of `(ω, x₁, (N_l)_{l<r}, (Z_j)_{j≤r})` in `e.tree.gauss`. -/
@[expose] def treeMeasure (M : ABKModel d) (m : ℤ) (r : ℕ) :
    Measure ((ℤ → ShellField d) × Vec d × (Fin (r - 1) → Vec d) × (Fin r → ℝ)) :=
  M.P.toMeasure.prod ((volume[|cube (0 : Vec d) (m - 2)]).prod
    ((Measure.pi fun _ : Fin (r - 1) ↦ Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin r ↦ gaussianReal 0 1)))

/-- Moves the second factor of a triple product to the front. -/
private theorem tree_leftComm {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μa : Measure α) (μb : Measure β) (μc : Measure γ) [SFinite μa] [SFinite μb]
    [SFinite μc] :
    MeasurePreserving (fun p : α × β × γ ↦ (p.2.1, p.1, p.2.2)) (μa.prod (μb.prod μc))
      (μb.prod (μa.prod μc)) :=
  (measurePreserving_prodAssoc μb μa μc).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id μc)).comp
      ((measurePreserving_prodAssoc μa μb μc).symm _))

/-- The volume fraction of the starting points all of whose translates stay in the cube tends to one. -/
private theorem tree_tendsto_ratio (k : ℕ → ℤ) (ρ : ℕ → Fin r → Vec d)
    (hρ : Tendsto (fun N ↦ (∑ j, ‖ρ N j‖) / (3 : ℝ) ^ k N) atTop (𝓝 0)) :
    Tendsto (fun N ↦ volume.real {x : Vec d | x ∈ cube (0 : Vec d) (k N) ∧
      ∀ j, x + ρ N j ∈ cube (0 : Vec d) (k N)} / ((3 : ℝ) ^ k N) ^ d) atTop (𝓝 1) := by
  have h3 : ∀ N, (0 : ℝ) < 3 ^ k N := fun N ↦ zpow_pos (by norm_num) _
  set δ : ℕ → ℝ := fun N ↦ ∑ j, ‖ρ N j‖ with hδ
  have hlow : Tendsto (fun N ↦ (1 - 2 * (δ N / (3 : ℝ) ^ k N)) ^ d) atTop (𝓝 1) := by
    simpa using ((hρ.const_mul 2).const_sub 1).pow d
  have hsmall : ∀ᶠ N in atTop, δ N / (3 : ℝ) ^ k N ≤ 1 / 2 :=
    hρ.eventually_le_const (by norm_num)
  have hV : ∀ N, volume.real (cube (0 : Vec d) (k N)) = ((3 : ℝ) ^ k N) ^ d := fun N ↦
    TwoLevel.chain_volume_cube 0 (k N)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Eventually.of_forall fun N ↦ ?_)
  · filter_upwards [hsmall] with N hN
    have hL := h3 N
    have hδ0 : 0 ≤ δ N := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hδL : δ N ≤ (3 : ℝ) ^ k N / 2 := by
      rw [div_le_iff₀ hL] at hN; linarith
    set B : Set (Vec d) := Set.univ.pi fun _ ↦
      Set.Ioo (-((3 : ℝ) ^ k N / 2 - δ N)) ((3 : ℝ) ^ k N / 2 - δ N) with hB
    have hBA : B ⊆ {x : Vec d | x ∈ cube (0 : Vec d) (k N) ∧
        ∀ j, x + ρ N j ∈ cube (0 : Vec d) (k N)} := by
      intro x hx
      have hx' : ∀ i, |x i| < (3 : ℝ) ^ k N / 2 - δ N := fun i ↦ abs_lt.2 (hx i (Set.mem_univ i))
      simp only [Set.mem_ofPred_eq, gndesc_strip_cube, Set.mem_univ_pi, Set.mem_Ioo, ← abs_lt,
        Pi.add_apply]
      refine ⟨fun i ↦ (hx' i).trans_le (by linarith), fun j i ↦ ?_⟩
      have h1 : |ρ N j i| ≤ δ N := by
        rw [← Real.norm_eq_abs]
        exact (norm_le_pi_norm (ρ N j) i).trans
          (Finset.single_le_sum (fun j _ ↦ norm_nonneg (ρ N j)) (Finset.mem_univ j))
      exact (abs_add_le _ _).trans_lt (by linarith [hx' i])
    have hBvol : volume.real B = (2 * ((3 : ℝ) ^ k N / 2 - δ N)) ^ d := by
      rw [measureReal_def, hB, volume_pi_pi]
      simp only [Real.volume_Ioo, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ENNReal.toReal_pow]
      rw [ENNReal.toReal_ofReal (by linarith)]
      ring
    have hmono := measureReal_mono hBA (μ := volume)
      (measure_ne_top_of_subset (fun x hx ↦ hx.1) (volume_cube_lt_top _ _).ne)
    rw [le_div_iff₀ (pow_pos hL d), ← mul_pow]
    refine le_of_eq_of_le ?_ hmono
    rw [hBvol]
    congr 1
    field_simp
  · rw [div_le_one (pow_pos (h3 N) d), ← hV N]
    exact measureReal_mono (fun x hx ↦ hx.1) (volume_cube_lt_top _ _).ne

/-- The displacements are `o(3^{m})`. -/
private theorem tree_tendsto_shift_div (m : ℕ → ℤ) (s : ℕ → Fin (r - 1) → ℤ)
    (α : ℕ → Fin (r - 1) → ℝ) {αm αp : ℝ} (hα : ∀ N l, α N l ∈ Set.Icc αm αp)
    (hms : ∀ l, Tendsto (fun N ↦ m N - s N l) atTop atTop) (ν : Fin (r - 1) → Vec d) :
    Tendsto (fun N ↦ (∑ j, ‖treeShift (α N) (s N) ν j‖) / (3 : ℝ) ^ (m N - 2)) atTop (𝓝 0) := by
  have h3 : ∀ l, Tendsto (fun N ↦ (3 : ℝ) ^ (s N l - (m N - 2))) atTop (𝓝 0) := by
    intro l
    have h : Tendsto (fun N ↦ s N l - (m N - 2)) atTop atBot := by
      refine tendsto_atBot.2 fun b ↦ ?_
      filter_upwards [tendsto_atTop.1 (hms l) (2 - b)] with N hN
      omega
    simp_rw [← Real.rpow_intCast]
    exact (tendsto_rpow_atBot_of_base_gt_one 3 (by norm_num)).comp (tendsto_intCast_atBot_iff.2 h)
  set b : ℕ → ℝ := fun N ↦ ∑ l, Real.sqrt (2 * αp) * (3 : ℝ) ^ (s N l - (m N - 2)) * ‖ν l‖ with hb
  have hb0 : Tendsto b atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin (r - 1)))
      fun l _ ↦ ((h3 l).const_mul (Real.sqrt (2 * αp))).mul_const ‖ν l‖
    simp only [mul_zero, zero_mul, Finset.sum_const_zero] at this
    exact this
  have hle : ∀ N (j : Fin r), ‖treeShift (α N) (s N) ν j‖ / (3 : ℝ) ^ (m N - 2) ≤ b N := by
    intro N j
    rw [div_le_iff₀ (zpow_pos (by norm_num) _), hb, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
    have e : Real.sqrt (2 * αp) * (3 : ℝ) ^ (s N l - (m N - 2)) * ‖ν l‖ * (3 : ℝ) ^ (m N - 2) =
        Real.sqrt (2 * αp) * (3 : ℝ) ^ s N l * ‖ν l‖ := by
      rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)]
      field_simp
    rw [e]
    split_ifs
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      gcongr
      exact (hα N l).2
    · rw [norm_zero]; positivity
  have hsum : Tendsto (fun N ↦ (r : ℝ) * b N) atTop (𝓝 0) := by simpa using hb0.const_mul (r : ℝ)
  refine squeeze_zero (fun N ↦ ?_) (fun N ↦ ?_) hsum
  · exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (zpow_nonneg (by norm_num) _)
  · rw [Finset.sum_div]
    refine (Finset.sum_le_sum fun j _ ↦ hle N j).trans_eq ?_
    simp

/-- The conditional expectation given the Gaussian vectors, rewritten with the starting point uniform
in the set `A` of admissible points and independent of the shells. -/
private theorem tree_inner_eq [NeZero d] (M : ABKModel d) {m n : ℤ} (hn : n ≤ m - 2) (ξ : Vec d)
    (g : (Fin r → Mat d × Mat d × ℝ) →ᵇ ℝ) (ρ : Fin r → Vec d) (A : Set (Vec d))
    (hA : A = {x : Vec d | x ∈ cube (0 : Vec d) (m - 2) ∧ ∀ j, x + ρ j ∈ cube (0 : Vec d) (m - 2)})
    (hA0 : volume A ≠ 0) :
    ∫ q, treeTest M m n ξ g (fun j ↦ q.2.1 + ρ j) q.1 q.2.2
        ∂M.P.toMeasure.prod ((volume[|cube (0 : Vec d) (m - 2)]).prod
          (Measure.pi fun _ : Fin r ↦ gaussianReal 0 1)) =
      volume.real A / ((3 : ℝ) ^ (m - 2)) ^ d *
        ∫ p, ∫ z, g (treeMark ξ (fun i ↦
            (cubeMatrix M.nu_pos m 0 (cube (latticePt n (cellOf n (p.1 + ρ i))) n) p.2,
              energyTensor M m (cube (latticePt n (cellOf n (p.1 + ρ i))) n) p.2)) z)
          ∂(Measure.pi fun _ : Fin r ↦ gaussianReal 0 1) ∂(volume[|A]).prod M.P.toMeasure := by
  set V : Set (Vec d) := cube (0 : Vec d) (m - 2) with hV
  set Z := Measure.pi fun _ : Fin r ↦ gaussianReal 0 1 with hZ
  have hAV : A ⊆ V := by rw [hA]; exact fun x hx ↦ hx.1
  have hVtop : volume V ≠ ⊤ := (volume_cube_lt_top _ _).ne
  have hAtop : volume A ≠ ⊤ := measure_ne_top_of_subset hAV hVtop
  have hAm : MeasurableSet A := by
    rw [hA, Set.ofPred_and, Set.ofPred_forall]
    exact (measurableSet_cube _ _).inter (MeasurableSet.iInter fun j ↦
      (measurable_add_const (ρ j)) (measurableSet_cube _ _))
  have : IsProbabilityMeasure (volume[|A]) := cond_isProbabilityMeasure_of_finite hA0 hAtop
  -- a.e. starting point of the cube: in the cells iff admissible
  have haeV : ∀ᵐ x ∂volume[|V], x ∈ V := ae_cond_mem (measurableSet_cube _ _)
  have haecell : ∀ᵐ x ∂volume[|V], ∀ j, (x + ρ j ∈ treeCellSet d n m ↔ x + ρ j ∈ V) := by
    refine cond_absolutelyContinuous.ae_le (ae_all_iff.2 fun j ↦ ?_)
    exact (measurePreserving_add_right volume (ρ j)).quasiMeasurePreserving.ae
      ((treeCellSet_ae_eq hn).mono fun _ h ↦ iff_of_eq h)
  set G : (ℤ → ShellField d) × Vec d × (Fin r → ℝ) → ℝ := fun q ↦
    g (treeMark ξ (fun j ↦ treeCellData M m n (q.2.1 + ρ j) q.1) q.2.2) with hG
  have hstep1 : (fun q : (ℤ → ShellField d) × Vec d × (Fin r → ℝ) ↦
        treeTest M m n ξ g (fun j ↦ q.2.1 + ρ j) q.1 q.2.2)
      =ᵐ[M.P.toMeasure.prod ((volume[|V]).prod Z)] {q | q.2.1 ∈ A}.indicator G := by
    have h : ∀ᵐ x ∂volume[|V], (∀ j, x + ρ j ∈ treeCellSet d n m) ↔ x ∈ A := by
      filter_upwards [haeV, haecell] with x hx hx'
      rw [hA]
      simp only [Set.mem_ofPred_eq, hx, true_and]
      exact forall_congr' hx'
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae h)] with q hq
    by_cases hqA : q.2.1 ∈ A
    · rw [Set.indicator_of_mem (show q ∈ {q : _ × Vec d × _ | q.2.1 ∈ A} from hqA)]
      exact Set.indicator_of_mem (show (fun j ↦ q.2.1 + ρ j) ∈
        {X : Fin r → Vec d | ∀ j, X j ∈ treeCellSet d n m} from hq.2 hqA) _
    · rw [Set.indicator_of_notMem (show q ∉ {q : _ × Vec d × _ | q.2.1 ∈ A} from hqA)]
      exact Set.indicator_of_notMem (show (fun j ↦ q.2.1 + ρ j) ∉
        {X : Fin r → Vec d | ∀ j, X j ∈ treeCellSet d n m} from fun h' ↦ hqA (hq.1 h')) _
  -- restriction of the uniform law on `V` to `A`
  have hres : (volume[|V]).restrict A = ((volume V)⁻¹ * volume A) • volume[|A] := by
    rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.restrict_smul,
      Measure.restrict_restrict hAm, Set.inter_eq_left.2 hAV, smul_smul, mul_assoc,
      ENNReal.mul_inv_cancel hA0 hAtop, mul_one]
  have hprod : (M.P.toMeasure.prod ((volume[|V]).prod Z)).restrict {q | q.2.1 ∈ A} =
      ((volume V)⁻¹ * volume A) • M.P.toMeasure.prod ((volume[|A]).prod Z) := by
    have : {q : (ℤ → ShellField d) × Vec d × (Fin r → ℝ) | q.2.1 ∈ A} =
        Set.univ ×ˢ (A ×ˢ Set.univ) := by ext; simp
    rw [this, ← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ,
      Measure.restrict_univ, hres, Measure.prod_smul_left, Measure.prod_smul_right]
  have hSm : MeasurableSet {q : (ℤ → ShellField d) × Vec d × (Fin r → ℝ) | q.2.1 ∈ A} :=
    (measurable_fst.comp measurable_snd) hAm
  rw [integral_congr_ae hstep1, integral_indicator hSm, hprod, integral_smul_measure, smul_eq_mul]
  congr 1
  · rw [ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul, measureReal_def,
      TwoLevel.chain_volume_cube]
  -- Fubini: the Gaussian numbers innermost
  have hmp := (tree_leftComm (volume[|A]) M.P.toMeasure Z).comp
    (measurePreserving_prodAssoc (volume[|A]) M.P.toMeasure Z)
  have hGm : AEStronglyMeasurable G (M.P.toMeasure.prod ((volume[|A]).prod Z)) := by
    have : SecondCountableTopology (Mat d) :=
      inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
    have hc : AEMeasurable (fun q : (ℤ → ShellField d) × Vec d × (Fin r → ℝ) ↦
        fun j ↦ treeCellData M m n (q.2.1 + ρ j) q.1) (M.P.toMeasure.prod ((volume[|A]).prod Z)) :=
      AEMeasurable.of_eval fun j ↦ aemeasurable_treeCellData M hn ((volume[|A]).prod Z)
        (f := fun a ↦ a.1 + ρ j) (measurable_fst.add_const _)
    exact (g.continuous.comp (continuous_treeMark ξ)).comp_aestronglyMeasurable
      (hc.aestronglyMeasurable.prodMk
        (measurable_snd.comp measurable_snd).aestronglyMeasurable)
  have hGi : Integrable G (M.P.toMeasure.prod ((volume[|A]).prod Z)) :=
    Integrable.of_bound hGm ‖g‖ (ae_of_all _ fun _ ↦ g.norm_coe_le_norm _)
  have hGi' := hmp.integrable_comp_of_integrable hGi
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hGm),
    show (fun x ↦ G (((fun p : Vec d × (ℤ → ShellField d) × (Fin r → ℝ) ↦ (p.2.1, p.1, p.2.2)) ∘
      MeasurableEquiv.prodAssoc) x)) = G ∘ ((fun p : Vec d × (ℤ → ShellField d) × (Fin r → ℝ) ↦
      (p.2.1, p.1, p.2.2)) ∘ MeasurableEquiv.prodAssoc) from rfl, integral_prod _ hGi']
  refine integral_congr_ae ?_
  have haeA : ∀ᵐ p ∂(volume[|A]).prod M.P.toMeasure, p.1 ∈ A :=
    Measure.quasiMeasurePreserving_fst.ae (ae_cond_mem hAm)
  filter_upwards [haeA] with p hp
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  have hcell : ∀ j, treeCellData M m n (p.1 + ρ j) p.2 =
      (cubeMatrix M.nu_pos m 0 (cube (latticePt n (cellOf n (p.1 + ρ j))) n) p.2,
        energyTensor M m (cube (latticePt n (cellOf n (p.1 + ρ j))) n) p.2) := fun j ↦ by
    rw [hA] at hp
    exact ite_eq_left (gndesc_cellOf_mem hn (hp.2 j))
  show g (treeMark ξ (fun j ↦ treeCellData M m n (p.1 + ρ j) p.2) z) = _
  simp only [hcell]

/-- The conditional expectation given the Gaussian vectors converges, when the coefficient vectors of
the displacements converge and the limit differences of the points do not vanish. -/
private theorem tree_tendsto_inner (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ) (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N)
    (hγ0 : Tendsto γ atTop (𝓝 0)) (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hnm : ∀ N, n N ≤ m N - 2)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (ξ : Vec d) (hr : 1 ≤ r) (αm αp : ℝ) (s : ℕ → Fin (r - 1) → ℤ)
    (α : ℕ → Fin (r - 1) → ℝ) (hα : ∀ N l, α N l ∈ Set.Icc αm αp)
    (hsn : ∀ l, Tendsto (fun N ↦ s N l - n N) atTop atTop)
    (hms : ∀ l, Tendsto (fun N ↦ m N - s N l) atTop atTop) (θ : Fin (r - 1) → ℝ)
    (hθ : ∀ l, Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (s N l)) atTop (𝓝 (θ l)))
    (a : Fin r → Fin r → Fin (r - 1) → ℝ)
    (ha : ∀ i j : Fin r, i < j → Tendsto (fun N ↦ shiftCoef (α N) (s N) i j) atTop (𝓝 (a i j)))
    (ν : Fin (r - 1) → Vec d) (hν : ∀ i j : Fin r, i < j → ∑ l, a i j l • ν l ≠ 0) :
    haveI : NeZero d := ⟨by omega⟩
    MatrixChaos.IsTreeData (fun _ ↦ lam) (treeLam (r := r) lam θ) ∧
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
      (T : MatrixChaos.RootedMetricTree r), T.height = (fun _ ↦ lam) →
      T.branchHeight = treeLam lam θ →
    ∀ (Ω₁ : Type) [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
      (Ξ : Sym2 T.V → Ω₁ → Mat d),
      MatrixChaos.IsEdgeFamily T P₁ Ξ P₀ (MatrixChaos.brownianSL hG₀) →
      let F : Ω₁ → Fin r → Mat d := fun ω₁ j ↦ T.edgeProduct (fun e ↦ Ξ e ω₁) (T.mark j)
      ∀ g : (Fin r → Mat d × Mat d × ℝ) →ᵇ ℝ,
        Integrable (fun ω₁ ↦ ∫ z, g (treeMark ξ
            (fun j ↦ (F ω₁ j, Real.exp (-lam) • ((F ω₁ j).transpose * F ω₁ j))) z)
          ∂(Measure.pi fun _ : Fin r ↦ gaussianReal 0 1)) P₁ ∧
        Tendsto (fun N ↦
            ∫ q, treeTest (M N) (m N) (n N) ξ g (fun j ↦ q.2.1 + treeShift (α N) (s N) ν j) q.1 q.2.2
              ∂(M N).P.toMeasure.prod ((volume[|cube (0 : Vec d) (m N - 2)]).prod
                (Measure.pi fun _ : Fin r ↦ gaussianReal 0 1))) atTop
          (𝓝 (∫ ω₁, ∫ z, g (treeMark ξ
              (fun j ↦ (F ω₁ j, Real.exp (-lam) • ((F ω₁ j).transpose * F ω₁ j))) z)
            ∂(Measure.pi fun _ : Fin r ↦ gaussianReal 0 1) ∂P₁)) := by
  have : NeZero d := ⟨by omega⟩
  set Z := Measure.pi fun _ : Fin r ↦ gaussianReal 0 1 with hZ
  set ρ : ℕ → Fin r → Vec d := fun N j ↦ treeShift (α N) (s N) ν j with hρ
  set A : ℕ → Set (Vec d) := fun N ↦ {x : Vec d | x ∈ cube (0 : Vec d) (m N - 2) ∧
    ∀ j, x + ρ N j ∈ cube (0 : Vec d) (m N - 2)} with hA
  set c : ℕ → ℝ := fun N ↦ volume.real (A N) / ((3 : ℝ) ^ (m N - 2)) ^ d with hc
  have hc1 : Tendsto c atTop (𝓝 1) :=
    tree_tendsto_ratio (fun N ↦ m N - 2) ρ (tree_tendsto_shift_div m s α hα hms ν)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hc1.eventually_const_le (by norm_num : (1 / 2 : ℝ) < 1))
  have h3 : ∀ N, (0 : ℝ) < ((3 : ℝ) ^ (m N - 2)) ^ d := fun N ↦
    pow_pos (zpow_pos (by norm_num) _) _
  have hAhalf : ∀ N, ((3 : ℝ) ^ (m (N + N₀) - 2)) ^ d / 2 ≤ volume.real (A (N + N₀)) := fun N ↦ by
    have := hN₀ (N + N₀) (Nat.le_add_left _ _)
    rw [hc, le_div_iff₀ (h3 _)] at this
    linarith
  have hAtop : ∀ N, volume (A N) ≠ ⊤ := fun N ↦
    measure_ne_top_of_subset (fun x hx ↦ hx.1) (volume_cube_lt_top _ _).ne
  have hA0 : ∀ N, volume (A (N + N₀)) ≠ 0 := fun N h ↦ by
    have := hAhalf N
    rw [measureReal_def, h, ENNReal.toReal_zero] at this
    linarith [h3 (N + N₀)]
  have hAm : ∀ N, MeasurableSet (A N) := fun N ↦ by
    show MeasurableSet {x : Vec d | x ∈ cube (0 : Vec d) (m N - 2) ∧
      ∀ j, x + ρ N j ∈ cube (0 : Vec d) (m N - 2)}
    rw [Set.ofPred_and, Set.ofPred_forall]
    exact (measurableSet_cube _ _).inter (MeasurableSet.iInter fun j ↦
      (measurable_add_const (ρ N j)) (measurableSet_cube _ _))
  have hprob : ∀ N, IsProbabilityMeasure (volume[|A (N + N₀)]) := fun N ↦
    cond_isProbabilityMeasure_of_finite (hA0 N) (hAtop _)
  have hdens : ∀ N, volume[|A (N + N₀)] ≤
      ENNReal.ofReal (2 * (3 : ℝ) ^ (-((d : ℤ) * (m (N + N₀) - 2)))) •
        volume.restrict (cube (0 : Vec d) (m (N + N₀) - 2)) := fun N ↦ by
    have e : (3 : ℝ) ^ (-((d : ℤ) * (m (N + N₀) - 2))) = (((3 : ℝ) ^ (m (N + N₀) - 2)) ^ d)⁻¹ := by
      rw [zpow_neg, mul_comm, zpow_mul, zpow_natCast]
    have hinv : (volume (A (N + N₀)))⁻¹ ≤
        ENNReal.ofReal (2 * (3 : ℝ) ^ (-((d : ℤ) * (m (N + N₀) - 2)))) := by
      rw [← ofReal_measureReal (hAtop _),
        ← ENNReal.ofReal_inv_of_pos (lt_of_lt_of_le (half_pos (h3 _)) (hAhalf N)), e]
      refine ENNReal.ofReal_le_ofReal ?_
      refine (inv_anti₀ (half_pos (h3 _)) (hAhalf N)).trans_eq ?_
      rw [inv_div, div_eq_mul_inv]
    refine Measure.le_iff.2 fun S _ ↦ ?_
    simp only [ProbabilityTheory.cond, Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul' hinv (Measure.restrict_mono_set _ (fun x hx ↦ hx.1) S)
  have hIF := IntermittentField.tendsto_cells_translated d hd cstar hcstar r hr 2 R
    (fun N ↦ γ (N + N₀)) (fun N ↦ hγ _) (hγ0.comp (tendsto_add_atTop_nat N₀))
    (fun N ↦ M (N + N₀)) (fun N ↦ hM _) (fun N ↦ hRot _) (fun N ↦ m (N + N₀))
    (fun N _ ↦ n (N + N₀)) (fun N _ ↦ hnm _) (fun N _ ↦ hϱ _) (fun N ↦ volume[|A (N + N₀)]) hprob
    hdens (fun N ↦ ρ (N + N₀)) (fun N ↦ treeShift_zero _ _ _ _ rfl)
    (fun N j ↦ (ae_cond_mem (hAm _)).mono fun _ h ↦ h.2 j)
    (treeLam lam θ) (fun i j ↦ (tendsto_height_pair_all (fun N ↦ (M N).nu) γ hγ hγ0 hcstar.1 m n
      hnm lam hlim s α hsn hms θ hθ ν a ha hν i j).comp (tendsto_add_atTop_nat N₀))
  obtain ⟨htree, hIF⟩ := hIF
  have hdiag : ∀ i : Fin r, treeLam lam θ i i = lam := fun i ↦ ite_eq_left rfl
  simp only [hdiag] at htree
  refine ⟨htree, fun Ω₀ _ P₀ _ G₀ hG₀ T hT hTb Ω₁ _ P₁ _ Ξ hΞ ↦ ?_⟩
  intro F g
  obtain ⟨-, -, hlimY, -⟩ := hIF Ω₀ P₀ G₀ hG₀ T (hT.trans (funext fun i ↦ (hdiag i).symm)) hTb
    Ω₁ P₁ Ξ hΞ
  have : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have hcont : Continuous fun X : Fin r → Mat d × Mat d ↦ ∫ z, g (treeMark ξ X z) ∂Z := by
    have hgm : Continuous fun p : (Fin r → Mat d × Mat d) × (Fin r → ℝ) ↦
        g (treeMark ξ p.1 p.2) := g.continuous.comp (continuous_treeMark ξ)
    refine continuous_of_dominated (bound := fun _ ↦ ‖g‖) (fun X ↦ ?_)
      (fun X ↦ ae_of_all _ fun _ ↦ g.norm_coe_le_norm _) (integrable_const _)
      (ae_of_all _ fun z ↦ hgm.comp (continuous_id.prodMk continuous_const))
    exact (hgm.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hbound : ∀ X : Fin r → Mat d × Mat d, ‖∫ z, g (treeMark ξ X z) ∂Z‖ ≤ ‖g‖ := fun X ↦
    (norm_integral_le_of_norm_le_const (ae_of_all _ fun _ ↦ g.norm_coe_le_norm _)).trans_eq (by simp)
  obtain ⟨-, hint, htend⟩ := hlimY (fun X ↦ ∫ z, g (treeMark ξ X z) ∂Z) hcont
    ⟨‖g‖, 0, fun X ↦ by
      rw [← Real.norm_eq_abs, Real.rpow_zero]
      exact (hbound X).trans (by linarith [norm_nonneg g])⟩
  simp only [hdiag] at hint htend
  refine ⟨hint, (tendsto_add_atTop_iff_nat N₀).1 ?_⟩
  have := (hc1.comp (tendsto_add_atTop_nat N₀)).mul htend
  rw [one_mul] at this
  refine this.congr fun N ↦ ?_
  exact (tree_inner_eq (M (N + N₀)) (hnm _) ξ g (ρ (N + N₀)) (A (N + N₀)) rfl (hA0 N)).symm

/-- Lemma 16.1 (`13-tree.tex:8-11`, `e.tree.gauss`): cells at Gaussian displacements. `x_j = x₁ + r_j` with
`r_j` as in `treeShift`, `x₁` uniform in `□_{m-2}`, and `G_in` the event that every `x_j` lies in a cell of
`𝒞_n(□_{m-2})`. For every bounded continuous `g`,
`E[1_{G_in} g((𝔹_{Q_j}, 𝕐_{Q_j}, √2 |𝔹_{Q_j} ξ| Z_j)_j)] → E[g((F_j, e^{-λ} F_jᵗ F_j, √2 |F_j ξ| Z_j)_j)]`,
where `F_j` is the product along the tree with heights `treeLam λ θ` to the mark `j`. The integrand is
integrable against `treeMeasure`. -/
theorem tendsto_tree_gauss (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ) (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N)
    (hγ0 : Tendsto γ atTop (𝓝 0)) (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hnm : ∀ N, n N ≤ m N - 2)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (ξ : Vec d) (r : ℕ) (hr : 1 ≤ r) (αm αp : ℝ) (hαm : 0 < αm) (s : ℕ → Fin (r - 1) → ℤ)
    (α : ℕ → Fin (r - 1) → ℝ) (hα : ∀ N l, α N l ∈ Set.Icc αm αp)
    (hsn : ∀ l, Tendsto (fun N ↦ s N l - n N) atTop atTop)
    (hms : ∀ l, Tendsto (fun N ↦ m N - s N l) atTop atTop) (θ : Fin (r - 1) → ℝ)
    (hθ : ∀ l, Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (s N l)) atTop (𝓝 (θ l))) :
    haveI : NeZero d := ⟨by omega⟩
    MatrixChaos.IsTreeData (fun _ ↦ lam) (treeLam (r := r) lam θ) ∧
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
      (T : MatrixChaos.RootedMetricTree r), T.height = (fun _ ↦ lam) →
      T.branchHeight = treeLam lam θ →
    ∀ (Ω₁ : Type) [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
      (Ξ : Sym2 T.V → Ω₁ → Mat d),
      MatrixChaos.IsEdgeFamily T P₁ Ξ P₀ (MatrixChaos.brownianSL hG₀) →
      let F : Ω₁ → Fin r → Mat d := fun ω₁ j ↦ T.edgeProduct (fun e ↦ Ξ e ω₁) (T.mark j)
      ∀ g : (Fin r → Mat d × Mat d × ℝ) →ᵇ ℝ,
        (∀ N, Integrable (fun p ↦ treeTest (M N) (m N) (n N) ξ g
            (fun j ↦ p.2.1 + treeShift (α N) (s N) p.2.2.1 j) p.1 p.2.2.2) (treeMeasure (M N) (m N) r)) ∧
        Integrable (fun ω₁ ↦ ∫ z, g (treeMark ξ
            (fun j ↦ (F ω₁ j, Real.exp (-lam) • ((F ω₁ j).transpose * F ω₁ j))) z)
          ∂(Measure.pi fun _ : Fin r ↦ gaussianReal 0 1)) P₁ ∧
        Tendsto (fun N ↦ ∫ p, treeTest (M N) (m N) (n N) ξ g
            (fun j ↦ p.2.1 + treeShift (α N) (s N) p.2.2.1 j) p.1 p.2.2.2 ∂treeMeasure (M N) (m N) r)
          atTop
          (𝓝 (∫ ω₁, ∫ z, g (treeMark ξ
              (fun j ↦ (F ω₁ j, Real.exp (-lam) • ((F ω₁ j).transpose * F ω₁ j))) z)
            ∂(Measure.pi fun _ : Fin r ↦ gaussianReal 0 1) ∂P₁)) := by
  have : NeZero d := ⟨by omega⟩
  set Γ := Measure.pi fun _ : Fin (r - 1) ↦ Measure.pi fun _ : Fin d ↦ gaussianReal 0 1 with hΓ
  have key := fun (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
      (a : Fin r → Fin r → Fin (r - 1) → ℝ)
      (ha : ∀ i j : Fin r, i < j → a i j ≠ 0 ∧
        Tendsto (fun N ↦ shiftCoef (α (φ N)) (s (φ N)) i j) atTop (𝓝 (a i j)))
      (ν : Fin (r - 1) → Vec d) (hν : ∀ i j : Fin r, i < j → ∑ l, a i j l • ν l ≠ 0) ↦
    tree_tendsto_inner d hd cstar hcstar R (fun N ↦ γ (φ N)) (fun N ↦ hγ _) (hγ0.comp hφ)
      (fun N ↦ M (φ N)) (fun N ↦ hM _) (fun N ↦ hRot _) (fun N ↦ m (φ N)) (fun N ↦ n (φ N))
      (fun N ↦ hnm _) (fun N ↦ hϱ _) lam (hlim.comp hφ) ξ hr αm αp (fun N ↦ s (φ N))
      (fun N ↦ α (φ N)) (fun N ↦ hα _) (fun l ↦ (hsn l).comp hφ) (fun l ↦ (hms l).comp hφ) θ
      (fun l ↦ (hθ l).comp hφ) a (fun i j hij ↦ (ha i j hij).2) ν hν
  have haeν : ∀ a : Fin r → Fin r → Fin (r - 1) → ℝ, (∀ i j : Fin r, i < j → a i j ≠ 0) →
      ∀ᵐ ν ∂Γ, ∀ i j : Fin r, i < j → ∑ l, a i j l • ν l ≠ 0 := fun a ha ↦
    ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ by
      by_cases hij : i < j
      · exact (ae_sum_smul_ne_zero (by omega : 0 < d) (a i j) (ha i j hij)).mono fun _ h _ ↦ h
      · exact ae_of_all _ fun _ h ↦ absurd h hij
  -- the tree data
  obtain ⟨a₀, φ₀, hφ₀, ha₀⟩ := exists_subseq_shiftCoef hαm α hα s
  obtain ⟨ν₀, hν₀⟩ := (haeν a₀ fun i j hij ↦ (ha₀ i j hij).1).exists
  refine ⟨(key φ₀ hφ₀.tendsto_atTop a₀ ha₀ ν₀ hν₀).1,
    fun Ω₀ _ P₀ _ G₀ hG₀ T hT hTb Ω₁ _ P₁ _ Ξ hΞ ↦ ?_⟩
  intro F g
  -- measurability and integrability
  have hmeasX : ∀ N, Measurable fun y : Vec d × (Fin (r - 1) → Vec d) × (Fin r → ℝ) ↦
      fun j ↦ y.1 + treeShift (α N) (s N) y.2.1 j := fun N ↦ by
    refine Measurable.of_eval fun j ↦ measurable_fst.add ?_
    refine Finset.measurable_sum _ fun l _ ↦ ?_
    split_ifs
    all_goals fun_prop
  have : ∀ N, IsProbabilityMeasure (volume[|cube (0 : Vec d) (m N - 2)]) := fun N ↦
    cond_isProbabilityMeasure_of_finite (volume_cube_pos _ _).ne' (volume_cube_lt_top _ _).ne
  have hint : ∀ N, Integrable (fun p ↦ treeTest (M N) (m N) (n N) ξ g
      (fun j ↦ p.2.1 + treeShift (α N) (s N) p.2.2.1 j) p.1 p.2.2.2) (treeMeasure (M N) (m N) r) :=
    fun N ↦ Integrable.of_bound (aestronglyMeasurable_treeTest (M N) (hnm N) ξ g _ (hmeasX N)
      (z := fun y ↦ y.2.2) (measurable_snd.comp measurable_snd)) ‖g‖
      (ae_of_all _ fun _ ↦ norm_treeTest_le _ _ _ _ _ _ _ _) |>.mono_measure le_rfl
  -- the conditional expectation given the Gaussian vectors
  set h : ℕ → (Fin (r - 1) → Vec d) → ℝ := fun N ν ↦
    ∫ q, treeTest (M N) (m N) (n N) ξ g (fun j ↦ q.2.1 + treeShift (α N) (s N) ν j) q.1 q.2.2
      ∂(M N).P.toMeasure.prod ((volume[|cube (0 : Vec d) (m N - 2)]).prod
        (Measure.pi fun _ : Fin r ↦ gaussianReal 0 1)) with hh
  have hsplit : ∀ N, AEStronglyMeasurable (h N) Γ ∧
      ∫ p, treeTest (M N) (m N) (n N) ξ g (fun j ↦ p.2.1 + treeShift (α N) (s N) p.2.2.1 j) p.1 p.2.2.2
        ∂treeMeasure (M N) (m N) r = ∫ ν, h N ν ∂Γ := by
    intro N
    set U := volume[|cube (0 : Vec d) (m N - 2)] with hU
    set Z := Measure.pi fun _ : Fin r ↦ gaussianReal 0 1 with hZ
    set F' := fun p : (ℤ → ShellField d) × Vec d × (Fin (r - 1) → Vec d) × (Fin r → ℝ) ↦
      treeTest (M N) (m N) (n N) ξ g (fun j ↦ p.2.1 + treeShift (α N) (s N) p.2.2.1 j) p.1 p.2.2.2
      with hF'
    have hmp : MeasurePreserving
        (fun q : (Fin (r - 1) → Vec d) × (ℤ → ShellField d) × Vec d × (Fin r → ℝ) ↦
          (q.2.1, q.2.2.1, q.1, q.2.2.2))
        (Γ.prod ((M N).P.toMeasure.prod (U.prod Z))) (treeMeasure (M N) (m N) r) :=
      ((MeasurePreserving.id (M N).P.toMeasure).prod (tree_leftComm Γ U Z)).comp
        (tree_leftComm Γ (M N).P.toMeasure (U.prod Z))
    have hF'i : Integrable F' (treeMeasure (M N) (m N) r) := hint N
    have hF'c := hmp.integrable_comp_of_integrable hF'i
    refine ⟨hF'c.integral_prod_left.aestronglyMeasurable, ?_⟩
    have e : ∫ p, F' p ∂treeMeasure (M N) (m N) r =
        ∫ q, (F' ∘ fun q : (Fin (r - 1) → Vec d) × (ℤ → ShellField d) × Vec d × (Fin r → ℝ) ↦
          (q.2.1, q.2.2.1, q.1, q.2.2.2)) q ∂Γ.prod ((M N).P.toMeasure.prod (U.prod Z)) := by
      rw [← hmp.map_eq]
      exact integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hF'i.aestronglyMeasurable)
    rw [e, integral_prod _ hF'c]
    rfl
  refine ⟨hint, (key φ₀ hφ₀.tendsto_atTop a₀ ha₀ ν₀ hν₀ |>.2 Ω₀ P₀ G₀ hG₀ T hT hTb Ω₁ P₁ Ξ hΞ g).1,
    tendsto_of_subseq_tendsto fun ns hns ↦ ?_⟩
  obtain ⟨a, φ, hφ, ha⟩ := exists_subseq_shiftCoef hαm (fun N ↦ α (ns N)) (fun N ↦ hα _)
    (fun N ↦ s (ns N))
  refine ⟨φ, ?_⟩
  have hψ : Tendsto (fun N ↦ ns (φ N)) atTop atTop := hns.comp hφ.tendsto_atTop
  simp only [fun N ↦ (hsplit (ns (φ N))).2]
  set L := ∫ ω₁, ∫ z, g (treeMark ξ
      (fun j ↦ (F ω₁ j, Real.exp (-lam) • ((F ω₁ j).transpose * F ω₁ j))) z)
    ∂(Measure.pi fun _ : Fin r ↦ gaussianReal 0 1) ∂P₁ with hL
  have hLc : ∫ _ : Fin (r - 1) → Vec d, L ∂Γ = L := by simp
  rw [← hLc]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖g‖) (fun N ↦ (hsplit _).1)
    (integrable_const _) (fun N ↦ ae_of_all _ fun ν ↦ ?_) ?_
  · have : IsProbabilityMeasure (volume[|cube (0 : Vec d) (m (ns (φ N)) - 2)]) := this _
    exact (norm_integral_le_of_norm_le_const
      (ae_of_all _ fun _ ↦ norm_treeTest_le _ _ _ _ _ _ _ _)).trans_eq (by simp)
  · filter_upwards [haeν a fun i j hij ↦ (ha i j hij).1] with ν hν
    exact (key (fun N ↦ ns (φ N)) hψ a ha ν hν |>.2 Ω₀ P₀ G₀ hG₀ T hT hTb Ω₁ P₁ Ξ hΞ g).2

end

end LagrangianIntermittency.Tree
