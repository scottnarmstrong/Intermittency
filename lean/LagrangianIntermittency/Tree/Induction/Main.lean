module

public import LagrangianIntermittency.Tree.Induction.Terms
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Corollaries.Separations.Pair
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Frozen.cellOf_eq_of_mem
import LagrangianIntermittency.Tree.Reduction.Exit
import LagrangianIntermittency.Tree.Reduction.Increments
import LagrangianIntermittency.Tree.Reduction.Mean
import LagrangianIntermittency.Tree.Reduction.Measurable
import LagrangianIntermittency.Tree.Reduction.Split

/-! # Lemma 16.2, Step 4: the induction

`sections/13-tree.tex:62-69`. By downward induction on `j`, `𝔼 ⨍_V |f_j − g_j| → 0`
(`lltree3_tendsto_f_g`); hence the product of the tests along the path has the same limit as the
Gaussian tree `g_1` (`lltree3_tendsto_reduction`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology MarkovProcess
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Tree

noncomputable section

variable {d : ℕ}

/-- A version of `f` which is jointly Borel, bounded by one and vanishes off `V` everywhere. -/
private theorem lltree3_version {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Set (Vec d)} (hV : MeasurableSet V) {f : Ω → Vec d → ℝ}
    (h : ∃ F : Ω × Vec d → ℝ, Measurable F ∧ ∀ᵐ ω ∂P, ∀ x, f ω x = F (ω, x))
    (h1 : ∀ ω x, |f ω x| ≤ 1) (h0 : ∀ ω x, x ∉ V → f ω x = 0) :
    ∃ A : Ω × Vec d → ℝ, Measurable A ∧ (∀ p, |A p| ≤ 1) ∧ (∀ ω x, x ∉ V → A (ω, x) = 0) ∧
      ∀ᵐ ω ∂P, ∀ x, f ω x = A (ω, x) := by
  obtain ⟨F, hF, h⟩ := h
  refine ⟨(Prod.snd ⁻¹' V).indicator fun p ↦ max (-1) (min 1 (F p)),
    (measurable_const.max (measurable_const.min hF)).indicator (measurable_snd hV),
    fun p ↦ ?_, fun ω x hx ↦ Set.indicator_of_notMem (show (ω, x) ∉ Prod.snd ⁻¹' V from hx) _, ?_⟩
  · by_cases hp : p ∈ (Prod.snd ⁻¹' V : Set (Ω × Vec d))
    · rw [Set.indicator_of_mem hp]
      exact abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    · rw [Set.indicator_of_notMem hp, abs_zero]
      exact zero_le_one
  · filter_upwards [h] with ω hω x
    by_cases hx : x ∈ V
    · rw [Set.indicator_of_mem (show (ω, x) ∈ Prod.snd ⁻¹' V from hx), ← hω x,
        min_eq_right (abs_le.1 (h1 ω x)).2, max_eq_right (abs_le.1 (h1 ω x)).1]
    · rw [Set.indicator_of_notMem (show (ω, x) ∉ Prod.snd ⁻¹' V from hx), h0 ω x hx]

/-- A function with oscillation at most `δ` on the cells is within `δ` of its cell means, almost
everywhere. -/
private theorem lltree3_ae_sub_cellMean_le {l k : ℤ} (hlk : l ≤ k) {f : Vec d → ℝ}
    (hf : Measurable f) (hf1 : ∀ y, |f y| ≤ 1) (h0 : ∀ y ∉ cube (0 : Vec d) k, f y = 0) {δ : ℝ}
    (hδ : 0 ≤ δ) (hosc : ∀ z ∈ cellIndex d l k, ∀ x ∈ cube (latticePt l z) l,
      ∀ x' ∈ cube (latticePt l z) l, |f x - f x'| ≤ δ) :
    ∀ᵐ x : Vec d, |f x - lltree3_cellMean l k f x| ≤ δ := by
  filter_upwards [(cube_cellPartition hlk (0 : Vec d)).2.2.mem_iff] with x hx
  by_cases hxV : x ∈ cube (0 : Vec d) k
  swap
  · rw [h0 x hxV, lltree3_cellMean_eq_zero hlk f hxV, sub_zero, abs_zero]
    exact hδ
  obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.1 (hx.1 hxV)
  rw [zero_add] at hxz
  change x ∈ cube (latticePt l z) l at hxz
  rw [lltree3_cellMean_of_mem hz hxz]
  set Q := cube (latticePt l z) l with hQ
  have hQtop : volume Q < ⊤ := volume_cube_lt_top _ _
  have hQpos : 0 < volume.real Q := ENNReal.toReal_pos (volume_cube_pos _ _).ne' hQtop.ne
  have hint : IntegrableOn f Q := IntegrableOn.of_bound hQtop hf.aestronglyMeasurable 1
    (ae_of_all _ fun y ↦ by simpa using hf1 y)
  have h1 : ‖∫ y in Q, (f x - f y)‖ ≤ δ * volume.real Q :=
    norm_setIntegral_le_of_norm_le_const hQtop fun y hy ↦ by
      simpa using hosc z hz x hxz y hy
  have hc : IntegrableOn (fun _ ↦ f x) Q := integrableOn_const hQtop.ne
  rw [integral_sub hc hint, setIntegral_const, smul_eq_mul,
    Real.norm_eq_abs] at h1
  have e : f x - volumeAverage Q f =
      (volume.real Q)⁻¹ * (volume.real Q * f x - ∫ y in Q, f y) := by
    rw [volumeAverage, ← measureReal_def, mul_sub, inv_mul_cancel_left₀ hQpos.ne']
  rw [e, abs_mul, abs_of_pos (inv_pos.2 hQpos), inv_mul_le_iff₀ hQpos, mul_comm (volume.real Q) δ]
  exact h1

/-- `‖B − [B]_n‖_{L¹} → 0` when the oscillation of `B` on the cells of `𝒞_n` tends to zero. -/
private theorem lltree3_tendsto_sub_cellMean (M : ℕ → ABKModel d) (m n : ℕ → ℤ)
    (hnm : ∀ N, n N ≤ m N - 2) (B : ℕ → (ℤ → ShellField d) × Vec d → ℝ)
    (hB : ∀ N, Measurable (B N)) (hB1 : ∀ N p, |B N p| ≤ 1)
    (hB0 : ∀ N ω x, x ∉ cube (0 : Vec d) (m N - 2) → B N (ω, x) = 0) (δ : ℕ → ℝ)
    (hδ0 : ∀ N, 0 ≤ δ N) (hδ : Tendsto δ atTop (𝓝 0))
    (hosc : ∀ N, ∀ᵐ ω ∂(M N).P.toMeasure, ∀ z ∈ cellIndex d (n N) (m N - 2),
      ∀ x ∈ cube (latticePt (n N) z) (n N), ∀ x' ∈ cube (latticePt (n N) z) (n N),
        |B N (ω, x) - B N (ω, x')| ≤ δ N) :
    Tendsto (fun N ↦ ∫⁻ p, ENNReal.ofReal
        |B N p - lltree3_cellMean (n N) (m N - 2) (fun y ↦ B N (p.1, y)) p.2|
      ∂treeStart (M N) (m N)) atTop (𝓝 0) := by
  have h := ENNReal.tendsto_ofReal hδ
  rw [ENNReal.ofReal_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    fun N ↦ ?_
  have := lltree2_isProbabilityMeasure_cond (d := d) (m N - 2)
  have hm : Measurable fun p : (ℤ → ShellField d) × Vec d ↦ ENNReal.ofReal
      |B N p - lltree3_cellMean (n N) (m N - 2) (fun y ↦ B N (p.1, y)) p.2| :=
    (((hB N).sub (lltree3_measurable_cellMean _ _ (hB N))).norm).ennreal_ofReal
  change ∫⁻ p, _ ∂treeStart (M N) (m N) ≤ ENNReal.ofReal (δ N)
  rw [treeStart, lintegral_prod _ hm.aemeasurable]
  refine (lintegral_mono_ae (g := fun _ ↦ ENNReal.ofReal (δ N)) ?_).trans_eq
    (by rw [lintegral_const, measure_univ, mul_one])
  filter_upwards [hosc N] with ω hω
  have h1 := lltree3_ae_sub_cellMean_le (hnm N) (f := fun y ↦ B N (ω, y))
    ((hB N).comp measurable_prodMk_left) (fun y ↦ hB1 _ _) (hB0 N ω) (hδ0 N) hω
  refine (lintegral_mono_ae (g := fun _ ↦ ENNReal.ofReal (δ N)) ?_).trans_eq
    (by rw [lintegral_const, measure_univ, mul_one])
  filter_upwards [cond_absolutelyContinuous.ae_le h1] with x hx
  exact ENNReal.ofReal_le_ofReal hx

/-- **The error term** `e_j` tends to zero in `L¹` when `f_{j+1} − g_{j+1} → 0` and `g_{j+1}` is
close to its cell means. -/
private theorem lltree3_tendsto_dev (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R lam : ℝ) (hlam : 0 ≤ lam) (αm αp : ℝ)
    (hα : 0 < αm ∧ αm ≤ αp) (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32)
    (hγ0 : Tendsto γ atTop (𝓝 0)) (M : ℕ → ABKModel d)
    (hM : ∀ N, IsShellModel (M N) (γ N) cstar) (hRot : ∀ N, IsRotationInvariant (M N))
    (m n s : ℕ → ℤ) (hs : ∀ N, n N < s N ∧ s N < m N - 2)
    (hsn : Tendsto (fun N ↦ s N - n N) atTop atTop)
    (hms : Tendsto (fun N ↦ m N - s N) atTop atTop)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (a : ℕ → ℝ) (ha : ∀ N, a N ∈ Set.Icc αm αp)
    (A B : ℕ → (ℤ → ShellField d) × Vec d → ℝ) (hA : ∀ N, Measurable (A N))
    (hB : ∀ N, Measurable (B N)) (hA1 : ∀ N p, |A N p| ≤ 1) (hB1 : ∀ N p, |B N p| ≤ 1)
    (hB0 : ∀ N ω x, x ∉ cube (0 : Vec d) (m N - 2) → B N (ω, x) = 0)
    (hAB : Tendsto (fun N ↦ ∫⁻ p, ENNReal.ofReal |A N p - B N p| ∂treeStart (M N) (m N))
      atTop (𝓝 0))
    (hBn : Tendsto (fun N ↦ ∫⁻ p, ENNReal.ofReal
        |B N p - lltree3_cellMean (n N) (m N - 2) (fun y ↦ B N (p.1, y)) p.2|
      ∂treeStart (M N) (m N)) atTop (𝓝 0)) :
    Tendsto (fun N ↦ ∫⁻ p, ENNReal.ofReal
        (lltree3_dev (M N) hd (hγ N) (m N) (n N) (s N) (a N) p.1 (fun y ↦ A N (p.1, y))
          (fun y ↦ B N (p.1, y)) p.2) ∂treeStart (M N) (m N)) atTop (𝓝 0) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, hdec⟩ := lltree3_decay_term d hd cstar hcstar R lam hlam αm αp hα
  set c0 : ℝ := 4 * d + 2 * (2 ^ d * d / Real.sqrt (2 * αm)) with hc0
  have hc00 : 0 ≤ c0 := by positivity
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  -- the choice of `k`
  have hk0 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((C + c0) * (3 : ℝ) ^ (-(k : ℤ)))) atTop
      (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal ((IntermittentField.crsepn_tendsto_zpow (u := fun k : ℕ ↦ -(k : ℤ))
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).const_mul (C + c0))
    rwa [mul_zero, ENNReal.ofReal_zero] at h
  obtain ⟨k, hkε, hk2⟩ := ((hk0.eventually_lt_const hε).and (eventually_ge_atTop 2)).exists
  have h3 : (0 : ℝ) < 3 ^ (-(k : ℤ)) := zpow_pos (by norm_num) _
  have h4 := lltree3_tendsto_four d hd cstar hcstar αm αp hα γ hγ hγ0 M hM hRot m n s hs hsn
    hms a ha B hB hB1 (2 * k)
  have hU := (((hAB.add hBn).add_const (ENNReal.ofReal (C * (3 : ℝ) ^ (-(k : ℤ))))).add h4).add_const
    (ENNReal.ofReal (c0 * (3 : ℝ) ^ (-(k : ℤ))))
  rw [zero_add, zero_add, add_zero, ← ENNReal.ofReal_add (mul_nonneg hC h3.le)
    (mul_nonneg hc00 h3.le), ← add_mul] at hU
  filter_upwards [hU.eventually_lt_const hkε,
    hdec γ hγ hγ0 M hM hRot m n s hs hsn hms hϱ hlim a ha B hB hB1 k hk2] with N hN hdN
  refine le_trans ?_ hN.le
  have ha0 : 0 < a N := hα.1.trans_le (ha N).1
  refine (lltree3_lintegral_dev_le (M N) hd (hγ N) (hM N) hcstar.1 (m := m N) (n := n N)
    (s := s N) (K := ((2 * k : ℕ) : ℤ)) ha0 (by omega) (by have := (hs N).2; omega) (hA N) (hB N)
    (hA1 N) (hB1 N) (hB0 N)).trans (add_le_add (add_le_add (add_le_add le_rfl ?_) le_rfl) ?_)
  · rw [show ((2 * k : ℕ) : ℤ) = 2 * (k : ℤ) by push_cast; ring]
    exact hdN
  · refine ENNReal.ofReal_le_ofReal (mul_le_mul ?_ ?_ (zpow_pos (by norm_num) _).le hc00)
    · have h1 : Real.sqrt (2 * αm) ≤ Real.sqrt (2 * a N) :=
        Real.sqrt_le_sqrt (by linarith [(ha N).1])
      have h2 : 0 < Real.sqrt (2 * αm) := Real.sqrt_pos.2 (by linarith [hα.1])
      rw [hc0]
      gcongr
    · exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- **The induction** of Lemma 16.2, Step 4 (`13:62-69`): `𝔼 ⨍_V |f_j − g_j| → 0` for every
`j`. -/
theorem lltree3_tendsto_f_g (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ)
    (hmn : Tendsto (fun N ↦ m N - n N) atTop atTop)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1) (r : ℕ) (αm αp : ℝ) (hα : 0 < αm ∧ αm ≤ αp)
    (s : ℕ → Fin (r - 1) → ℤ) (hs : ∀ N l, n N < s N l ∧ s N l < m N - 2)
    (α : ℕ → Fin (r - 1) → ℝ) (hαN : ∀ N l, α N l ∈ Set.Icc αm αp)
    (hsn : ∀ l, Tendsto (fun N ↦ s N l - n N) atTop atTop)
    (hms : ∀ l, Tendsto (fun N ↦ m N - s N l) atTop atTop)
    (Φ : Fin r → Mat d → ℝ → ℝ) (hΦm : ∀ j, Measurable (Function.uncurry (Φ j)))
    (hΦ1 : ∀ j B a, |Φ j B a| ≤ 1) (hΦL : ∀ j B a b, |Φ j B a - Φ j B b| ≤ |a - b|)
    (j : Fin r) :
    haveI : NeZero d := ⟨by omega⟩
    Tendsto (fun N ↦ ∫⁻ p, ENNReal.ofReal
        |treeF (M N) hd (hγ N) (m N) (n N) ξ Φ (s N) (α N) j p.1 p.2 -
          treeG (M N) (m N) (n N) ξ Φ (s N) (α N) j p.1 p.2| ∂treeStart (M N) (m N)) atTop
      (𝓝 0) := by
  have : NeZero d := ⟨by omega⟩
  -- the last level and the first term of every level
  have hφψ (j : Fin r) := lltree2_tendsto_phi_psi d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hmn
    hϱ lam hlam hlim ξ hξ (Φ j) (hΦm j) (hΦ1 j) (hΦL j)
  suffices key : ∀ k : ℕ, ∀ j : Fin r, r - j.val = k → Tendsto (fun N ↦ ∫⁻ p, ENNReal.ofReal
      |treeF (M N) hd (hγ N) (m N) (n N) ξ Φ (s N) (α N) j p.1 p.2 -
        treeG (M N) (m N) (n N) ξ Φ (s N) (α N) j p.1 p.2| ∂treeStart (M N) (m N)) atTop
      (𝓝 0) from key _ j rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro j hk
  by_cases h : j.val + 1 < r
  swap
  · have hlast : j.val + 1 = r := by have := j.isLt; omega
    refine (hφψ j).congr fun N ↦ lintegral_congr fun p ↦ ?_
    rw [lltree2_treeF_last (M N) hd (hγ N) ξ Φ (s N) (α N) j hlast, treeG, dite_eq_right h]
  -- the induction step
  have hj : j.val < r - 1 := by omega
  set J : Fin r := ⟨j.val + 1, h⟩ with hJ
  have hJv : J.val = j.val + 1 := rfl
  have hIH := ih (r - J.val) (by omega) J rfl
  set l0 : Fin (r - 1) := ⟨j.val, hj⟩ with hl0
  have hnm (N : ℕ) : n N ≤ m N - 2 := by
    have := hs N l0
    omega
  have hα0 (N : ℕ) (l : Fin (r - 1)) : 0 ≤ α N l := hα.1.le.trans (hαN N l).1
  -- measurable versions of `f_{j+1}` and `g_{j+1}`
  have hA (N : ℕ) := lltree3_version (P := (M N).P.toMeasure)
    (measurableSet_cube (0 : Vec d) (m N - 2))
    (f := fun ω x ↦ treeF (M N) hd (hγ N) (m N) (n N) ξ Φ (s N) (α N) J ω x)
    (lltree2_exists_measurable_treeF (M N) hd (hγ N) (hnm N) ξ hΦm (s N) (α N) J)
    (fun ω x ↦ lltree2_abs_treeF_le (M N) hd (hγ N) (m N) (n N) ξ hΦ1 (s N) (α N) J ω x)
    (fun ω x hx ↦ Set.indicator_of_notMem hx _)
  have hB (N : ℕ) := lltree3_version (P := (M N).P.toMeasure)
    (measurableSet_cube (0 : Vec d) (m N - 2))
    (f := fun ω x ↦ treeG (M N) (m N) (n N) ξ Φ (s N) (α N) J ω x)
    (lltree2_exists_measurable_treeG (M N) (hnm N) ξ hΦm (s N) (α N) J)
    (fun ω x ↦ lltree2_abs_treeG_le (M N) (m N) (n N) ξ hΦ1 (s N) (α N) J ω x)
    (fun ω x hx ↦ lltree2_treeG_eq_zero (M N) ξ (hnm N) Φ (s N) (α N) J ω hx)
  choose A hAm hA1 hA0 hAf using hA
  choose B hBm hB1 hB0 hBg using hB
  have hAB : Tendsto (fun N ↦ ∫⁻ p, ENNReal.ofReal |A N p - B N p| ∂treeStart (M N) (m N))
      atTop (𝓝 0) := by
    refine hIH.congr fun N ↦ lintegral_congr_ae ?_
    have h1 : ∀ᵐ p ∂treeStart (M N) (m N),
        ∀ x, treeF (M N) hd (hγ N) (m N) (n N) ξ Φ (s N) (α N) J p.1 x = A N (p.1, x) :=
      Measure.quasiMeasurePreserving_fst.ae (hAf N)
    have h2 : ∀ᵐ p ∂treeStart (M N) (m N),
        ∀ x, treeG (M N) (m N) (n N) ξ Φ (s N) (α N) J p.1 x = B N (p.1, x) :=
      Measure.quasiMeasurePreserving_fst.ae (hBg N)
    filter_upwards [h1, h2] with p hp1 hp2
    rw [hp1, hp2]
  -- `g_{j+1}` is close to its cell means
  have hBn : Tendsto (fun N ↦ ∫⁻ p, ENNReal.ofReal
        |B N p - lltree3_cellMean (n N) (m N - 2) (fun y ↦ B N (p.1, y)) p.2|
      ∂treeStart (M N) (m N)) atTop (𝓝 0) := by
    -- `ψ` is constant on the cells
    have hψ (N : ℕ) (ω : ℤ → ShellField d) (z : Fin d → ℤ)
        (hz : z ∈ cellIndex d (n N) (m N - 2)) (x : Vec d)
        (hx : x ∈ cube (latticePt (n N) z) (n N)) (x' : Vec d)
        (hx' : x' ∈ cube (latticePt (n N) z) (n N)) :
        treePsi (M N) (m N) (n N) ξ (Φ J) ω x = treePsi (M N) (m N) (n N) ξ (Φ J) ω x' := by
      have hmem (y : Vec d) (hy : y ∈ cube (latticePt (n N) z) (n N)) :
          y ∈ treeCellSet d (n N) (m N) := by
        have e := cellOf_eq_of_mem hy
        change y ∈ cube (latticePt (n N) (cellOf (n N) y)) (n N) ∧
          cellOf (n N) y ∈ cellIndex d (n N) (m N - 2)
        rw [e]
        exact ⟨hy, hz⟩
      rw [treePsi, Set.indicator_of_mem (hmem x hx), Set.indicator_of_mem (hmem x' hx'),
        lltree2_treeB_of_mem (M N) ω hz hx, lltree2_treeB_of_mem (M N) ω hz hx']
    by_cases h2 : J.val + 1 < r
    swap
    · refine lltree3_tendsto_sub_cellMean M m n hnm B hBm hB1 hB0 (fun _ ↦ 0) (fun _ ↦ le_rfl)
        tendsto_const_nhds fun N ↦ ?_
      filter_upwards [hBg N] with ω hω z hz x hx x' hx'
      rw [← hω x, ← hω x', treeG, dite_eq_right h2, treeG, dite_eq_right h2, hψ N ω z hz x hx x' hx',
        sub_self, abs_zero]
    set l1 : Fin (r - 1) := ⟨J.val, by omega⟩ with hl1
    set i : ℕ → ℤ := fun N ↦ n N + (s N l1 - n N) / 2 with hi
    set c1 : ℝ := 4 * (2 ^ d * d / Real.sqrt (2 * αm)) with hc1
    set δ : ℕ → ℝ := fun N ↦
      c1 * (3 : ℝ) ^ (i N - s N l1) + 2 * d * (3 : ℝ) ^ (n N - i N) with hδ
    have hδ0 : Tendsto δ atTop (𝓝 0) := by
      have h3 : Tendsto (fun N ↦ (3 : ℝ) ^ (i N - s N l1)) atTop (𝓝 0) := by
        refine IntermittentField.crsepn_tendsto_zpow (tendsto_atBot.2 fun b ↦ ?_)
        filter_upwards [(hsn l1).eventually_ge_atTop (2 * (1 - b))] with N hN
        simp only [hi]
        omega
      have h4 : Tendsto (fun N ↦ (3 : ℝ) ^ (n N - i N)) atTop (𝓝 0) := by
        refine IntermittentField.crsepn_tendsto_zpow (tendsto_atBot.2 fun b ↦ ?_)
        filter_upwards [(hsn l1).eventually_ge_atTop (2 * (1 - b))] with N hN
        simp only [hi]
        omega
      simpa only [mul_zero, add_zero] using (h3.const_mul c1).add (h4.const_mul (2 * (d : ℝ)))
    refine lltree3_tendsto_sub_cellMean M m n hnm B hBm hB1 hB0 δ (fun N ↦ by positivity)
      hδ0 fun N ↦ ?_
    filter_upwards [hBg N] with ω hω z hz x hx x' hx'
    rw [← hω x, ← hω x', treeG, dite_eq_left h2, treeG, dite_eq_left h2, hψ N ω z hz x hx x' hx',
      ← mul_sub, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _)
      (lltree2_abs_treePsi_le (M N) (m N) (n N) ξ (hΦ1 J) ω x')).trans ?_
    have ha : 0 < α N l1 := hα.1.trans_le (hαN N l1).1
    have h9 : (0 : ℝ) < 2 * α N l1 * 9 ^ s N l1 :=
      mul_pos (by linarith) (zpow_pos (by norm_num) _)
    have hv : treeVar (α N l1) (s N l1) ≠ 0 := (Real.toNNReal_pos.2 h9).ne'
    have hsq : Real.sqrt (treeVar (α N l1) (s N l1) : ℝ) =
        Real.sqrt (2 * α N l1) * 3 ^ s N l1 := by
      rw [treeVar, Real.coe_toNNReal _ h9.le, Real.sqrt_mul (by linarith)]
      congr 1
      rw [show (9 : ℝ) ^ s N l1 = ((3 : ℝ) ^ s N l1) ^ 2 by
        rw [sq, ← mul_zpow]; norm_num, Real.sqrt_sq (zpow_pos (by norm_num) _).le]
    have hdist : ‖x - x'‖ ≤ (3 : ℝ) ^ n N := by
      rw [IntermittentField.Dimension.cube_eq_ball, Metric.mem_ball] at hx hx'
      rw [← dist_eq_norm]
      linarith [dist_triangle_right x x' (latticePt (n N) z)]
    have hin : i N ≤ m N - 1 := by
      have := hs N l1
      simp only [hi]
      omega
    have hdm : ‖x - x'‖ ≤ (3 : ℝ) ^ (m N - 2) :=
      hdist.trans (zpow_le_zpow_right₀ (by norm_num) (hnm N))
    have h1 := lltree3_abs_treeAvg_sub_le hv hin
      (lltree2_measurable_treeG_apply (M N) (m N) (n N) ξ hΦm (s N) (α N)
        ⟨J.val + 1, h2⟩ ω)
      (fun y ↦ lltree2_abs_treeG_le (M N) (m N) (n N) ξ hΦ1 (s N) (α N) _ ω y)
      (fun y hy ↦ lltree2_treeG_eq_zero (M N) ξ (hnm N) Φ (s N) (α N) _ ω hy) hdm
    refine h1.trans (add_le_add ?_ ?_)
    · have h2' : Real.sqrt (2 * αm) ≤ Real.sqrt (2 * α N l1) :=
        Real.sqrt_le_sqrt (by linarith [(hαN N l1).1])
      have h3 : 0 < Real.sqrt (2 * αm) := Real.sqrt_pos.2 (by linarith [hα.1])
      have h4 : (0 : ℝ) < 3 ^ s N l1 := zpow_pos (by norm_num) _
      rw [hsq, hc1, zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0),
        show 4 * (2 ^ d * d / Real.sqrt (2 * αm)) * ((3 : ℝ) ^ i N / 3 ^ s N l1) =
          4 * (2 ^ d * d * 3 ^ i N / (Real.sqrt (2 * αm) * 3 ^ s N l1)) by
          field_simp]
      gcongr
    · rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), mul_div_assoc]
      gcongr
  -- the error term
  have hdev := lltree3_tendsto_dev d hd cstar hcstar R lam hlam αm αp hα γ hγ hγ0 M hM hRot m n
    (fun N ↦ s N l0) (fun N ↦ hs N l0) (hsn l0) (hms l0) hϱ hlim (fun N ↦ α N l0)
    (fun N ↦ hαN N l0) A B hAm hBm hA1 hB1 hB0 hAB hBn
  have hsum := (hφψ j).add hdev
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
    fun N ↦ ?_
  refine le_trans (lintegral_mono_ae ?_) (le_of_eq (lintegral_add_right _
    (lltree3_measurable_dev (M N) hd (hγ N) (m N) (n N) (s N l0) (α N l0) (hAm N)
      (hBm N)).ennreal_ofReal))
  have h1 : ∀ᵐ p ∂treeStart (M N) (m N),
      ∀ x, treeF (M N) hd (hγ N) (m N) (n N) ξ Φ (s N) (α N) J p.1 x = A N (p.1, x) :=
    Measure.quasiMeasurePreserving_fst.ae (hAf N)
  have h2 : ∀ᵐ p ∂treeStart (M N) (m N),
      ∀ x, treeG (M N) (m N) (n N) ξ Φ (s N) (α N) J p.1 x = B N (p.1, x) :=
    Measure.quasiMeasurePreserving_fst.ae (hBg N)
  have := lltree2_isProbabilityMeasure_cond (d := d) (m N - 2)
  have h3 : ∀ᵐ p ∂treeStart (M N) (m N), p.2 ∈ cube (0 : Vec d) (m N - 2) :=
    Measure.quasiMeasurePreserving_snd.ae
      (ae_cond_mem (measurableSet_cube (0 : Vec d) (m N - 2)))
  filter_upwards [h1, h2, h3] with p hp1 hp2 hp3
  have hsplit := lltree2_abs_sub_le (M N) hd (hγ N) ξ (hnm N) hΦm hΦ1 (s N) (hα0 N) j h p.1 p.2
  have herr : treeErr (M N) hd (hγ N) (m N) (n N) ξ Φ (s N) (α N) j h p.1 p.2 =
      lltree3_dev (M N) hd (hγ N) (m N) (n N) (s N l0) (α N l0) p.1 (fun y ↦ A N (p.1, y))
        (fun y ↦ B N (p.1, y)) p.2 := by
    rw [← funext hp1, ← funext hp2, treeErr, Set.indicator_of_mem hp3]
    rfl
  rw [herr] at hsplit
  exact (ENNReal.ofReal_le_ofReal hsplit).trans ENNReal.ofReal_add_le

/-- **The reduction** `e.tree.reduction` in the limit: the expected product of the tests along the
path and the Gaussian tree `g_1` have the same limit. Here `k = m − 2` gives `Δ` and `k = m` gives
`Δ°`. -/
theorem lltree3_tendsto_reduction (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ)
    (hmn : Tendsto (fun N ↦ m N - n N) atTop atTop)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1) (r : ℕ) (αm αp : ℝ) (hα : 0 < αm ∧ αm ≤ αp)
    (s : ℕ → Fin (r - 1) → ℤ) (hs : ∀ N l, n N < s N l ∧ s N l < m N - 2)
    (α : ℕ → Fin (r - 1) → ℝ) (hαN : ∀ N l, α N l ∈ Set.Icc αm αp)
    (hsn : ∀ l, Tendsto (fun N ↦ s N l - n N) atTop atTop)
    (hms : ∀ l, Tendsto (fun N ↦ m N - s N l) atTop atTop)
    (Φ : Fin r → Mat d → ℝ → ℝ) (hΦm : ∀ j, Measurable (Function.uncurry (Φ j)))
    (hΦ1 : ∀ j B a, |Φ j B a| ≤ 1) (hΦL : ∀ j B a b, |Φ j B a - Φ j B b| ≤ |a - b|)
    (hr : 0 < r) (k : ℕ → ℤ) (hk : ∀ N, m N - 2 ≤ k N) :
    haveI : NeZero d := ⟨by omega⟩
    Tendsto (fun N ↦
      (∫ p, ∫ w, ∏ j, Φ j (treeB (M N) (m N) (n N) p.1
            (w (treeTime (M N) (n N) (s N) (α N) j).toNNReal))
          (treeInc (M N) (m N) (n N) ξ (k N) p.1 (treeTime (M N) (n N) (s N) (α N) j) w)
        ∂(cutoffDiffusion hd (hγ N) ⟨(M N).nu, (M N).nu_pos⟩ (m N) p.1 p.2).toMeasure
        ∂treeStart (M N) (m N)) -
      ∫ p, treeG (M N) (m N) (n N) ξ Φ (s N) (α N) ⟨0, hr⟩ p.1 p.2 ∂treeStart (M N) (m N))
      atTop (𝓝 0) := by
  have : NeZero d := ⟨by omega⟩
  have hα0 (N : ℕ) (l : Fin (r - 1)) : 0 ≤ α N l := hα.1.le.trans (hαN N l).1
  have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (lltree2_survival d hd cstar hcstar γ hγ hγ0 M hM hRot m n hmn r (by omega) αp
      (hα.1.le.trans hα.2) s hms α fun N l ↦ ⟨hα0 N l, (hαN N l).2⟩)
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (lltree3_tendsto_f_g d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hmn hϱ lam hlam hlim ξ hξ r
      αm αp hα s hs α hαN hsn hms Φ hΦm hΦ1 hΦL ⟨0, hr⟩)
  have h12 := h1.add h2
  rw [ENNReal.toReal_zero, add_zero] at h12
  refine squeeze_zero_norm' ?_ h12
  filter_upwards [hmn.eventually_ge_atTop 2] with N hN
  have hnm : n N ≤ m N - 2 := by omega
  simp only [Function.comp_apply]
  -- integrability of `f_1` and `g_1`
  have hf : Integrable (fun p : (ℤ → ShellField d) × Vec d ↦
      treeF (M N) hd (hγ N) (m N) (n N) ξ Φ (s N) (α N) ⟨0, hr⟩ p.1 p.2)
      (treeStart (M N) (m N)) := by
    obtain ⟨F, hF, hae⟩ := lltree2_exists_measurable_treeF (M N) hd (hγ N) hnm ξ hΦm (s N)
      (α N) ⟨0, hr⟩
    refine Integrable.of_bound (hF.aestronglyMeasurable.congr ?_) 1 (ae_of_all _ fun p ↦ by
      simpa using lltree2_abs_treeF_le (M N) hd (hγ N) (m N) (n N) ξ hΦ1 (s N) (α N) _ p.1 p.2)
    have h : ∀ᵐ p ∂treeStart (M N) (m N), ∀ x,
        treeF (M N) hd (hγ N) (m N) (n N) ξ Φ (s N) (α N) ⟨0, hr⟩ p.1 x = F (p.1, x) :=
      Measure.quasiMeasurePreserving_fst.ae hae
    filter_upwards [h] with p hp
    exact (hp p.2).symm
  have hg : Integrable (fun p : (ℤ → ShellField d) × Vec d ↦
      treeG (M N) (m N) (n N) ξ Φ (s N) (α N) ⟨0, hr⟩ p.1 p.2) (treeStart (M N) (m N)) := by
    obtain ⟨F, hF, hae⟩ := lltree2_exists_measurable_treeG (M N) hnm ξ hΦm (s N) (α N) ⟨0, hr⟩
    refine Integrable.of_bound (hF.aestronglyMeasurable.congr ?_) 1 (ae_of_all _ fun p ↦ by
      simpa using lltree2_abs_treeG_le (M N) (m N) (n N) ξ hΦ1 (s N) (α N) _ p.1 p.2)
    have h : ∀ᵐ p ∂treeStart (M N) (m N), ∀ x,
        treeG (M N) (m N) (n N) ξ Φ (s N) (α N) ⟨0, hr⟩ p.1 x = F (p.1, x) :=
      Measure.quasiMeasurePreserving_fst.ae hae
    filter_upwards [h] with p hp
    exact (hp p.2).symm
  have h3 := lltree2_integral_prod_sub_le (M N) hd (hγ N) hnm (hk N) ξ hΦm hΦ1 (s N) (hα0 N) hr
  have h4 := norm_integral_le_lintegral_norm (μ := treeStart (M N) (m N))
    fun p : (ℤ → ShellField d) × Vec d ↦
      treeF (M N) hd (hγ N) (m N) (n N) ξ Φ (s N) (α N) ⟨0, hr⟩ p.1 p.2 -
        treeG (M N) (m N) (n N) ξ Φ (s N) (α N) ⟨0, hr⟩ p.1 p.2
  rw [integral_sub hf hg] at h4
  simp only [Real.norm_eq_abs] at h4 ⊢
  exact (abs_sub_le _ _ _).trans (add_le_add h3 h4)

end

end LagrangianIntermittency.Tree
