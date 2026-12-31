module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Tree.Reduction.Defs
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import IntermittentField.Frozen.tendsto_cell_uniform
import LagrangianIntermittency.Frozen.affine_approximation_cell
import LagrangianIntermittency.Frozen.invariance_cell_scale
import LagrangianIntermittency.Invariance.Parameters.Asymptotics
import LagrangianIntermittency.Tree.Reduction.Exit
import LagrangianIntermittency.Tree.Reduction.Scale
import MatrixChaos.Frozen.exists_isSlBrownian

/-! # Lemma 16.2, Step 3: `𝔼[⨍_V |φ_j − ψ_j|] → 0`

`sections/13-tree.tex:59-60`. The bound at one scale (`lltree2_lintegral_phi_psi_le`) is applied
with the affine approximation around a cell (Proposition 4.7, `q = 1`), the invariance principle at
the scale of the cells (Proposition 4.6(a) at time `τ_n`) and the exit estimates. The convergence of
the cell matrix (`tendsto_cell_uniform`) gives the tightness of `|𝔹_Q ξ|`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology MarkovProcess
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace LagrangianIntermittency.Tree

noncomputable section

variable {d : ℕ}

/-- The cut-off of a random matrix has mean tending to zero as the level tends to infinity. -/
private theorem lltree2_tendsto_integral_cut {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (ξ : Vec d) {Z : Ω → Mat d}
    (hZ : ∀ L : ℕ, AEStronglyMeasurable (fun ω ↦ treeCut ξ L (Z ω)) μ) :
    Tendsto (fun L : ℕ ↦ ∫ ω, treeCut ξ L (Z ω) ∂μ) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun (L : ℕ) ω ↦ treeCut ξ L (Z ω)) (f := fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) hZ
    (integrable_const _)
    (fun L ↦ ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (lltree2_treeCut_mem ξ _ _).1]
      exact (lltree2_treeCut_mem ξ _ _).2)
    (ae_of_all _ fun ω ↦ by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
        (Book.Ch02.vecNorm (matVecMul (Z ω) ξ))] with L hL
      unfold treeCut
      rw [max_eq_left (by linarith), min_eq_right zero_le_one])
  simpa using h

/-- **Tightness of `|𝔹_Q ξ|`**: along the sequence, the cell means of the cut-offs above level `L`
converge to numbers `a_L → 0`. -/
private theorem lltree2_tight [NeZero d] (d_two : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ) (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N)
    (hγ0 : Tendsto γ atTop (𝓝 0)) (M : ℕ → ABKModel d)
    (hM : ∀ N, IsShellModel (M N) (γ N) cstar) (hRot : ∀ N, IsRotationInvariant (M N))
    (m n : ℕ → ℤ) (hmn : Tendsto (fun N ↦ m N - n N) atTop atTop)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (ξ : Vec d) :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧
      ∀ L : ℕ, Tendsto (fun N ↦ treeTail (M N) (m N) (n N) ξ L) atTop (𝓝 (a L)) := by
  obtain ⟨Ω₀, _, P₀, G₀, hP₀, hG₀⟩ := MatrixChaos.exists_isSlBrownian (d := d) d_two
    (σS2 := 1 / 2) (σΩ2 := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hmn.eventually_ge_atTop 2)
  have hshift := tendsto_add_atTop_nat N₀
  have hcell := IntermittentField.tendsto_cell_uniform d d_two cstar hcstar R (fun N ↦ γ (N + N₀))
    (fun N ↦ hγ _) (hγ0.comp hshift) (fun N ↦ M (N + N₀)) (fun N ↦ hM _) (fun N ↦ hRot _)
    (fun N ↦ m (N + N₀)) (fun N ↦ n (N + N₀))
    (fun N ↦ by have := hN₀ (N + N₀) (by omega); omega) (fun N ↦ hϱ _) lam hlam
    (hlim.comp hshift) Ω₀ P₀ G₀ hG₀
  obtain ⟨-, -, hcell⟩ := hcell
  have hcellL := fun L : ℕ ↦ hcell (fun q ↦ treeCut ξ L q.1)
    ((lltree2_continuous_treeCut ξ L).comp continuous_fst) ⟨1, 0, fun q ↦ by
      rw [Real.rpow_zero, abs_of_nonneg (lltree2_treeCut_mem ξ _ _).1]
      linarith [(lltree2_treeCut_mem ξ L q.1).2]⟩
  refine ⟨fun L ↦ ∫ ω, treeCut ξ L (MatrixChaos.brownianSL hG₀ lam.toNNReal ω) ∂P₀,
    lltree2_tendsto_integral_cut P₀ ξ fun L ↦ (hcellL L).2.1.aestronglyMeasurable, fun L ↦ ?_⟩
  have h : Tendsto (fun N ↦ treeTail (M (N + N₀)) (m (N + N₀)) (n (N + N₀)) ξ L) atTop
      (𝓝 (∫ ω, treeCut ξ L (MatrixChaos.brownianSL hG₀ lam.toNNReal ω) ∂P₀)) := (hcellL L).2.2
  exact (tendsto_add_atTop_iff_nat (f := fun N ↦ treeTail (M N) (m N) (n N) ξ L) N₀).1 h

/-- The two scales `K'` (affine approximation) and `K` (invariance principle) are eventually
large. -/
private theorem lltree2_scales (d : ℕ) (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32)
    (hγ0 : Tendsto γ atTop (𝓝 0)) (D : ℕ → ℤ) (hD : Tendsto D atTop atTop) :
    Tendsto (fun N ↦ min ⌊|Real.logb 3 (γ N)| / (16 * (d + 1))⌋ (⌊(D N : ℝ) / 4⌋ - 4)) atTop
        atTop ∧
      ∀ᶠ N in atTop, 1 ≤ min ⌈|Real.logb 3 (γ N)| / 24⌉ (⌊(D N : ℝ) / 2⌋ - 4) := by
  have hγpos : Tendsto γ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hγ0, Eventually.of_forall fun N ↦ (hγ N).1⟩
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog : Tendsto (fun N ↦ |Real.logb 3 (γ N)|) atTop atTop := by
    have h := (tendsto_abs_atBot_atTop.comp
      (Real.tendsto_log_nhdsGT_zero.comp hγpos)).atTop_div_const h3
    refine h.congr fun N ↦ ?_
    rw [Real.logb, abs_div, abs_of_pos h3]
    rfl
  refine ⟨tendsto_atTop.2 fun b ↦ ?_, ?_⟩
  · filter_upwards [(hlog.atTop_div_const
      (by positivity : (0 : ℝ) < 16 * (d + 1))).eventually_ge_atTop (b : ℝ),
      hD.eventually_ge_atTop (4 * (b + 4))] with N h1 h2
    refine le_min (Int.le_floor.2 h1) ?_
    have h4 : b + 4 ≤ ⌊(D N : ℝ) / 4⌋ := by
      refine Int.le_floor.2 ((le_div_iff₀ (by norm_num)).2 ?_)
      exact_mod_cast (show (b + 4) * 4 ≤ D N by omega)
    omega
  · filter_upwards [hlog.eventually_gt_atTop 0, hD.eventually_ge_atTop 10] with N h1 h2
    refine le_min (Int.one_le_ceil_iff.2 (div_pos h1 (by norm_num))) ?_
    have h4 : (5 : ℤ) ≤ ⌊(D N : ℝ) / 2⌋ := by
      refine Int.le_floor.2 ((le_div_iff₀ (by norm_num)).2 ?_)
      exact_mod_cast (show (5 : ℤ) * 2 ≤ D N by omega)
    omega

/-- The probability `exp(−c γ^{−1/3} |log γ|^{−6})` of the bad event tends to zero. -/
theorem lltree2_bad_event (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32)
    (hγ0 : Tendsto γ atTop (𝓝 0)) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N ↦ Real.exp (-(c * γ N ^ (-(1 / 3 : ℝ)) / |Real.log (γ N)| ^ 6))) atTop
      (𝓝 0) := by
  have hγpos : Tendsto γ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hγ0, Eventually.of_forall fun N ↦ (hγ N).1⟩
  have h0 := (Invariance.ltpar_tendsto_rpow_mul_log (a := 1 / 3) (b := 6) (by norm_num)
    (by norm_num)).comp hγpos
  have h1 : Tendsto (fun N ↦ γ N ^ (1 / 3 : ℝ) * |Real.log (γ N)| ^ (6 : ℝ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨h0, Eventually.of_forall fun N ↦ ?_⟩
    have hl : 0 < |Real.log (γ N)| :=
      abs_pos.2 (Real.log_neg (hγ N).1 ((hγ N).2.trans_lt (by norm_num))).ne
    exact mul_pos (Real.rpow_pos_of_pos (hγ N).1 _) (Real.rpow_pos_of_pos hl _)
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_inv_nhdsGT_zero.comp h1).const_mul_atTop hc)).congr fun N ↦ ?_
  simp only [Function.comp_apply]
  rw [Real.rpow_neg (hγ N).1.le, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    mul_inv, mul_div_assoc, div_eq_mul_inv (_⁻¹)]

/-- **Step 3 of Lemma 16.2** (`13:59-60`): `𝔼[⨍_V |φ_j − ψ_j|] → 0`, where
`φ(x) = 𝔼^x_ω[1_{τ_n < T°} Φ(𝔹(x), D_0)]` and `ψ` is its Gaussian counterpart (`e.tree.psi`), for a
unit vector `ξ` and a measurable `Φ : Mat × ℝ → [-1,1]` which is `1`-Lipschitz in its second
variable. -/
theorem lltree2_tendsto_phi_psi (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ)
    (hmn : Tendsto (fun N ↦ m N - n N) atTop atTop)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1) (Φ : Mat d → ℝ → ℝ)
    (hΦm : Measurable (Function.uncurry Φ)) (hΦ1 : ∀ B a, |Φ B a| ≤ 1)
    (hΦL : ∀ B a b, |Φ B a - Φ B b| ≤ |a - b|) :
    haveI : NeZero d := ⟨by omega⟩
    Tendsto (fun N ↦ ∫⁻ p, ENNReal.ofReal
        |treePhi (M N) hd (hγ N) (m N) (n N) ξ Φ p.1 p.2 -
          treePsi (M N) (m N) (n N) ξ Φ p.1 p.2| ∂treeStart (M N) (m N)) atTop (𝓝 0) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₃, C, hγ₃, haff⟩ :=
    LagrangianIntermittency.affine_approximation_cell d hd cstar hcstar 1 le_rfl
  obtain ⟨γ₂, N₂, c, hγ₂, -, hc, hinv⟩ :=
    LagrangianIntermittency.invariance_cell_scale d hd cstar hcstar 1 one_pos
  obtain ⟨η, hη0, hη, hinv⟩ := hinv 1 one_pos le_rfl
  obtain ⟨γe, hγe, -, ke, ε, hε, hex⟩ := lltree2_exit d hd cstar hcstar
  have hsurv := lltree2_survival d hd cstar hcstar γ hγ hγ0 M hM hRot m n hmn 1 le_rfl 0 le_rfl
    (fun _ i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) (fun _ i ↦ Fin.elim0 i)
    (fun _ i ↦ Fin.elim0 i)
  have hend : ∀ N, treeEnd (r := 1) (M N) (n N) (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) +
      diffusiveTime (M N) (n N) = diffusiveTime (M N) (n N) := fun N ↦ by
    have : IsEmpty (Fin (1 - 1)) := inferInstanceAs (IsEmpty (Fin 0))
    rw [treeEnd, Finset.sum_of_isEmpty]
    simp
  simp only [hend] at hsurv
  obtain ⟨a, ha0, hTa⟩ := lltree2_tight hd cstar hcstar R γ (fun N ↦ (hγ N).1) hγ0 M hM hRot m n
    hmn hϱ lam hlam hlim ξ
  obtain ⟨hK', hKpos⟩ := lltree2_scales d γ hγ hγ0 (fun N ↦ m N - n N) hmn
  set K' : ℕ → ℤ := fun N ↦ min ⌊|Real.logb 3 (γ N)| / (16 * (d + 1))⌋
    (⌊((m N - n N : ℤ) : ℝ) / 4⌋ - 4) with hK'def
  set K : ℕ → ℤ := fun N ↦ min ⌈|Real.logb 3 (γ N)| / 24⌉
    (⌊((m N - n N : ℤ) : ℝ) / 2⌋ - 4) with hKdef
  set err : ℕ → ℝ := fun N ↦ η (γ N) (m N - n N).toNat with herr
  set δ : ℕ → ℝ := fun N ↦
    Real.exp (-(c * γ N ^ (-(1 / 3 : ℝ)) / |Real.log (γ N)| ^ 6)) with hδ
  -- the limits of the errors
  have h3K : Tendsto (fun N ↦ (3 : ℝ) ^ (-K' N)) atTop (𝓝 0) := by
    simp_rw [← Real.rpow_intCast]
    exact (tendsto_rpow_atBot_of_base_gt_one 3 (by norm_num)).comp
      (tendsto_intCast_atBot_iff.2 (tendsto_neg_atTop_atBot.comp hK'))
  have hγd : Tendsto (fun N ↦ γ N ^ (1 / (4 * ((d : ℝ) + 1)))) atTop (𝓝 0) := by
    have h := hγ0.rpow_const (p := 1 / (4 * ((d : ℝ) + 1))) (Or.inr (by positivity))
    rwa [Real.zero_rpow (by positivity)] at h
  have hεK : Tendsto (fun N ↦ ε (K' N).toNat) atTop (𝓝 0) := by
    refine hε.comp (tendsto_atTop.2 fun b ↦ ?_)
    filter_upwards [hK'.eventually_ge_atTop (b : ℤ)] with N hN
    omega
  have herr0 : Tendsto err atTop (𝓝 0) := by
    have hγpos : Tendsto γ atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hγ0, Eventually.of_forall fun N ↦ (hγ N).1⟩
    have hnat : Tendsto (fun N ↦ (m N - n N).toNat) atTop atTop := by
      refine tendsto_atTop.2 fun b ↦ ?_
      filter_upwards [hmn.eventually_ge_atTop (b : ℤ)] with N hN
      omega
    exact hη.comp (hγpos.prodMk hnat)
  have hδ0 : Tendsto δ atTop (𝓝 0) := lltree2_bad_event γ hγ hγ0 hc
  -- the bound at one scale
  set PV : ℕ → ℝ≥0∞ := fun N ↦ ∫⁻ p, (cutoffDiffusion hd (hγ N) ⟨(M N).nu, (M N).nu_pos⟩ (m N)
      p.1 p.2).toMeasure {w | ContinuousPath.exitTime (cube 0 (m N - 2)) w ≤
        ENNReal.ofReal (diffusiveTime (M N) (n N))} ∂treeStart (M N) (m N) with hPV
  set B : ℕ → ℕ → ℝ≥0∞ := fun L N ↦
    ENNReal.ofReal (C (lam + 1) * (γ N ^ (1 / (4 * ((d : ℝ) + 1))) + (3 : ℝ) ^ (-K' N))) +
      2 * PV N + (2 * ENNReal.ofReal (ε (K' N).toNat) + ENNReal.ofReal ((L + 3) * err N)) +
      2 * ENNReal.ofReal (treeTail (M N) (m N) (n N) ξ L) + 2 * ENNReal.ofReal (δ N) with hBdef
  have hB : ∀ L, Tendsto (B L) atTop (𝓝 (2 * ENNReal.ofReal (a L))) := fun L ↦ by
    have two : ∀ {f : ℕ → ℝ≥0∞} {x : ℝ≥0∞}, Tendsto f atTop (𝓝 x) →
        Tendsto (fun N ↦ 2 * f N) atTop (𝓝 (2 * x)) := fun h ↦
      ENNReal.Tendsto.const_mul h (Or.inr ENNReal.ofNat_ne_top)
    have h1 := ENNReal.tendsto_ofReal ((hγd.add h3K).const_mul (C (lam + 1)))
    have h4 := ENNReal.tendsto_ofReal (herr0.const_mul ((L : ℝ) + 3))
    have h := (((h1.add (two hsurv)).add ((two (ENNReal.tendsto_ofReal hεK)).add h4)).add
      (two (ENNReal.tendsto_ofReal (hTa L)))).add (two (ENNReal.tendsto_ofReal hδ0))
    simpa only [add_zero, mul_zero, ENNReal.ofReal_zero, zero_add] using h
  have hle : ∀ L : ℕ, ∀ᶠ N in atTop, ∫⁻ p, ENNReal.ofReal
      |treePhi (M N) hd (hγ N) (m N) (n N) ξ Φ p.1 p.2 -
        treePsi (M N) (m N) (n N) ξ Φ p.1 p.2| ∂treeStart (M N) (m N) ≤ B L N := by
    intro L
    filter_upwards [hγ0.eventually_le_const (hγ₃ R), hγ0.eventually_le_const hγ₂,
      hγ0.eventually_le_const hγe, hK'.eventually_ge_atTop (max 1 (ke : ℤ)), hKpos,
      hmn.eventually_ge_atTop (max 32 (N₂ : ℤ)),
      hlim.eventually_le_const (lt_add_one lam)] with N h3 h2 he hK'N hKN hmnN hheight
    have h32 : n N + 32 ≤ m N := by omega
    have hn2 : n N ≤ m N - 2 := by omega
    have hK'1 : 1 ≤ K' N := le_trans (le_max_left _ _) hK'N
    have hKN' : 1 ≤ K N := hKN
    have hke : ke ≤ (K' N).toNat := by
      have := le_trans (le_max_right _ _) hK'N
      omega
    have hK'm : n N + K' N + 2 ≤ m N := by
      have h1 : K' N ≤ ⌊((m N - n N : ℤ) : ℝ) / 4⌋ - 4 := min_le_right _ _
      have h4 : ⌊((m N - n N : ℤ) : ℝ) / 4⌋ ≤ m N - n N := by
        refine Int.floor_le_iff.2 ?_
        have : (0 : ℝ) ≤ ((m N - n N : ℤ) : ℝ) := by exact_mod_cast (show 0 ≤ m N - n N by omega)
        linarith
      omega
    obtain ⟨hfin, hXm, hint⟩ := haff R (lam + 1) (γ N) (hγ N).1 h3 (M N) (hM N) (hRot N) ξ hξ
      (n N) (m N) h32 (hϱ N) hheight
    simp only [Real.rpow_one, div_one, ENNReal.rpow_one] at hint
    have hbound := lltree2_lintegral_phi_psi_le (M N) hd (hγ N) hn2 ξ hΦm hΦ1 hΦL (K := K N) hK'1
      _ hXm (fun _ _ ↦ mul_nonneg (zpow_nonneg (by norm_num) _) ENNReal.toReal_nonneg)
      (e := err N) (δ := δ N) (εK := ε (K' N).toNat) (L := L) ?_ (hη0 _ _) (Nat.cast_nonneg L)
      ?_ ?_
    · refine hbound.trans ?_
      exact add_le_add (add_le_add (add_le_add (add_le_add hint le_rfl) le_rfl) le_rfl) le_rfl
    · -- the affine approximation
      intro y hy ω a' ha' b' hb'
      have hS := (le_iSup₂ (f := fun x _ ↦ ⨆ x' ∈ cube (latticePt (n N) y) (n N + K' N),
        ENNReal.ofReal |continuousSolution (M N) (m N) ξ ω x -
          continuousSolution (M N) (m N) ξ ω x' - vecDot (matVecMul (cubeMatrix (M N).nu_pos (m N) 0
            (cube (latticePt (n N) y) (n N)) ω) ξ) (x - x')|) a' ha').trans' (le_iSup₂ b' hb')
      refine ((ENNReal.ofReal_le_iff_le_toReal (hfin y hy ω).ne).1 hS).trans_eq ?_
      rw [← mul_assoc, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), add_neg_cancel, zpow_zero,
        one_mul]
    · -- the invariance principle
      intro y _
      obtain ⟨G, hGP, hG⟩ := hinv (γ N) (hγ N) h2 (M N) (hM N) (hRot N) (n N) (m N)
        (by omega) (latticePt (n N) y)
      refine ⟨G, hGP, fun ω hω x hx ↦ ?_⟩
      have hx' : x ∈ closure (cube (latticePt (n N) y) (n N + K N - 1)) :=
        subset_closure (compare_cube_mono _ (by omega) hx)
      obtain ⟨hclt, hexitU, -⟩ := hG ω hω ω (Set.mem_insert _ _) x hx'
      refine ⟨fun ψ h1 h2 ↦ ?_, ?_⟩
      · have := hclt 1 ⟨le_rfl, le_rfl⟩ ψ h1 h2
        simp only [one_mul, mul_one] at this
        exact this
      · simpa only [mul_one] using hexitU
    · -- the exit from the cube around the cell
      intro y _ x hx
      have hik : n N + K' N - ((K' N).toNat : ℤ) = n N := by omega
      have h := hex (γ N) (hγ N) he (M N) (hM N) (hRot N) (m N) (n N + K' N) (K' N).toNat hke
        (by omega) (latticePt (n N) y) x (subset_closure (compare_cube_mono _ (by omega) hx))
      rwa [hik] at h
  have hlimsup : ∀ L : ℕ, limsup (fun N ↦ ∫⁻ p, ENNReal.ofReal
      |treePhi (M N) hd (hγ N) (m N) (n N) ξ Φ p.1 p.2 -
        treePsi (M N) (m N) (n N) ξ Φ p.1 p.2| ∂treeStart (M N) (m N)) atTop ≤
      2 * ENNReal.ofReal (a L) := fun L ↦
    (limsup_le_limsup (hle L)).trans_eq (hB L).limsup_eq
  have h0 : Tendsto (fun L ↦ 2 * ENNReal.ofReal (a L)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (a := 2) (ENNReal.tendsto_ofReal ha0)
      (Or.inr ENNReal.ofNat_ne_top)
  exact tendsto_of_le_liminf_of_limsup_le zero_le (ge_of_tendsto' h0 hlimsup)

end

end LagrangianIntermittency.Tree
