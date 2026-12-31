module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.Weighted.Defs.Observables
public import IntermittentField.Exponents.Existence.Seq
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import IntermittentField.Variance.Main.Cells
public import QuenchedIntermittency.Frozen.Defs.Moments_windowCellAvg
import AnomalousScaling.FirstOrder.Good.Cubes
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import IntermittentField.Exponents.Maximal.Geometry
import IntermittentField.Exponents.Maximal.Homogeneity
import IntermittentField.Exponents.Oscillation.Fatou
import IntermittentField.Exponents.Oscillation.Limit.Main
import IntermittentField.Exponents.Oscillation.Sum.Sum
import IntermittentField.Ext.Scale.FaceGe
import IntermittentField.Frozen.inviscidStructureFn_eq
import IntermittentField.Frozen.tendsto_cubeMatrix_inviscidCellMatrix
import LagrangianIntermittency.Peclet.Upper.Unit
import QuenchedIntermittency.Ext.UpdB.Extended.InviscidMax
import QuenchedIntermittency.Ext.UpdB.OrderSecond.Limit
import QuenchedIntermittency.Ext.UpdB.OrderWideWindow.Window
import QuenchedIntermittency.Moments.Second.BandMoment
import QuenchedIntermittency.Moments.Window.Spatial.Cells
import QuenchedIntermittency.Moments.Window.Spatial.Geometry
import QuenchedIntermittency.Moments.Window.Spatial.Integrated

/-!
# The window bound at `ν = 0`

`sections/12-order.tex`, Steps 8.2 and 8.3: the window bound (e.ord7.win) for one window or two separated
windows, along `ν ↓ 0`, with a continuous weight `g` of the oscillation on each window which satisfies
`g(x) x ^ p ≤ κ x ^ t`. The three uses are

* `g = 1`, `t = p`, `κ = 1`: the pairs of windows of case (a);
* `g = 1 - χ(· / T)`, `t = p + ϑ`, `κ = T ^ (-ϑ)`: the discarded part of a level;
* `g = χ(· / T)`, `t = p / 2`, `κ = (2 T) ^ (p / 2)`: the pairs of windows of the truncated average.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted IntermittentField
open LagrangianIntermittency QuenchedIntermittency.Moments
open scoped ENNReal

namespace QuenchedIntermittency

/-- The cell average of a window centred at a cube of the partition, as a sum over its cells. -/
theorem order_windowCellAvg_eq {d : ℕ} [NeZero d] (M : ABKModel d) {n l : ℤ} (p : ℝ) (hn : n + 2 ≤ l)
    (hnl : n ≤ l - 2) (hl : l - 2 ≤ -2) [Fintype (cellIndex d n (l - 2))] (a : cellIndex d (l - 2) (-2))
    (w : Window d) (hw : w.centre = latticePt (l - 2) a.1) (hws : w.scale = l)
    (hI : cube w.centre (w.scale - 2) ⊆ cube 0 0) (ξ : Vec d) (ω : ℤ → ShellField d) :
    Moments.windowCellAvg M n 0 p w (hn.trans_eq hws.symm) hI ξ ω =
      (Fintype.card (cellIndex d n (l - 2)) : ℝ≥0∞)⁻¹ * ∑ b : cellIndex d n (l - 2), ENNReal.ofReal
        (vecNorm (matVecMul (cubeMatrix M.nu_pos 0 0
          (cube (latticePt n (crvar2Equiv hnl hl (a, b)).1) n) ω) ξ) ^ p) := by
  have : Nonempty (cellIndex d n (l - 2)) := ⟨⟨0, crvar2_zero_mem _ _⟩⟩
  let f (y : Fin d → ℤ) := vecNorm (matVecMul (cubeMatrix M.nu_pos 0 0 (cube (latticePt n y) n) ω) ξ) ^ p
  have hz : latticePt n ((3 : ℤ) ^ (l - 2 - n).toNat • a.1) = w.centre :=
    (crvar2_latticePt_smul hnl a.1).trans hw.symm
  unfold Moments.windowCellAvg
  change ENNReal.ofReal (cellAvg _ (fun y ↦ f y.1)) = _
  rw [Moments.qiwinB2_cellAvg_eq w hz f, ← Nat.card_coe_set_eq, ← finsum_set_coe_eq_finsum_mem, hws]
  change ENNReal.ofReal (cellAvg (cellIndex d n (l - 2))
    (fun b ↦ f (b.1 + (3 : ℤ) ^ (l - 2 - n).toNat • a.1))) = _
  rw [lipeu_ofReal_cellAvg (fun b ↦ Real.rpow_nonneg (vecNorm_nonneg _) p)]
  refine congrArg _ (Finset.sum_congr rfl fun b _ ↦ ?_)
  change ENNReal.ofReal (f _) = ENNReal.ofReal (f _)
  rw [crvar2Equiv_val hnl hl, crvar2Fine, add_comm b.1]

/-- **(e.ord7.win) at `ν = 0`**, with a weight of the oscillation on each window. -/
theorem order_window_zero (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {jd : ℕ}
    (hjd : 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2) {R : ℕ} (hR : 10 ≤ R) (Λ : ℝ) :
    ∃ C ≥ (1 : ℝ), ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ ∈ Set.Ioc (0 : ℝ) γ₀, ∀ p ∈ Set.Icc (2 : ℝ) (Λ * γ ^ (-(1 / 2) : ℝ)),
    ∀ t ∈ Set.Icc (p / 2) (5 / 4 * p),
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ e : Vec d, vecNorm e = 1 → ∀ ξ : Vec d, vecNorm ξ = 1 →
    ∀ (N l : ℤ) (s S : ℕ), l = -(s : ℤ) → l + N = S → 2 ≤ S →
    ∀ (hnl : -N ≤ l - 2) (hl : l - 2 ≤ -2), ∀ [Fintype (cellIndex d (-N) (l - 2))],
    ∀ r : ℕ, 0 < r → r ≤ 2 → ∀ (a : Fin r → cellIndex d (l - 2) (-2)) (z : Fin r → Fin d → ℤ),
    (∀ i, ‖latticePt (l - 2) (a i).1 - latticePt l (z i)‖ ≤ (3 : ℝ) ^ l / 2) →
    Pairwise (fun i j ↦ (3 : ℝ) ^ (l + jd + 5) < ‖latticePt (l - 2) (a i).1 - latticePt (l - 2) (a j).1‖) →
    (∀ i, closure (cube (latticePt l (z i)) (l + jd + 4)) ⊆ cube 0 0) →
    ∀ (g : ℝ → ℝ) (κ : ℝ), Continuous g → 0 ≤ κ → (∀ x, 0 ≤ x → g x * x ^ p ≤ κ * x ^ t) →
    let r₀ : ℝ := 1 - 2 / R
    (∫⁻ ω, ∏ i, (ENNReal.ofReal (g (cubeOscillation (cube (latticePt (l - 2) (a i).1) l) l
          (inviscidSolution 0 ξ ω))) *
        ((Fintype.card (cellIndex d (-N) (l - 2)) : ℝ≥0∞)⁻¹ * ∑ b : cellIndex d (-N) (l - 2),
          ENNReal.ofReal (vecNorm (matVecMul (inviscidCellMatrix 0
            (latticePt (-N) (crvar2Equiv hnl hl (a i, b)).1) (-N) ω) ξ) ^ p))) ∂M.P.toMeasure) ≤
      ENNReal.ofReal κ ^ r * (ENNReal.ofReal (C ^ p) * exexistSeq M e p S ^ r *
        ∑ i, (∫⁻ ω, ENNReal.ofReal (cubeOscillation (cube (latticePt l (z i)) (l + jd + 4)) (l + jd + 4)
          (inviscidSolution 0 ξ ω) ^ ((r : ℝ) * t / r₀)) ∂M.P.toMeasure) ^ r₀) := by
  obtain ⟨Cδ, -, HW⟩ := orderWideWindow_oscillation_multi d hd hcstar hjd hR Λ
  obtain ⟨C, hC, γ₁, hγ₁, HW⟩ := HW Cδ le_rfl
  obtain ⟨γ₂, hγ₂, HO⟩ := order_ae_tendsto_oscillation d hd cstar hcstar.1
  obtain ⟨γ₃, hγ₃, HB⟩ := tendsto_cubeMatrix_inviscidCellMatrix d hd cstar hcstar
  obtain ⟨γ₄, hγ₄, HS⟩ := order_tendsto_structureMax d hd cstar hcstar
  obtain ⟨γ₅, hγ₅, HI⟩ := exosc_sum_limit_cube d hd cstar hcstar.1
  obtain ⟨γ₆, hγ₆, HF⟩ := scale_face d hd cstar hcstar
  obtain ⟨γ₇, hγ₇, HT⟩ := inviscidStructureFn_eq d hd cstar hcstar
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  refine ⟨(d : ℝ) ^ 2 * C, one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd₁) hC,
    min γ₁ (min γ₂ (min γ₃ (min γ₄ (min γ₅ (min γ₆ γ₇))))),
    ⟨lt_min hγ₁.1 (by positivity), (min_le_left ..).trans hγ₁.2⟩, ?_⟩
  intro γ hγ p hp t ht M hM hrot e he ξ hξ N l s S hs hS hS₂ hnl hl _ r hr hr₂ a z hz hsep hU g κ hg hκ hgκ r₀
  obtain ⟨hγ, hle⟩ := hγ
  simp only [le_min_iff] at hle
  obtain ⟨hle₁, hle₂, hle₃, hle₄, hle₅, hle₆, hle₇⟩ := hle
  have hp₁ : 1 ≤ p := one_le_two.trans hp.1
  have hp₀ : 0 ≤ p := zero_le_one.trans hp₁
  have ht₀ : 0 ≤ t := by linarith only [hp₀, ht.1]
  have hR' : (10 : ℝ) ≤ R := by exact_mod_cast hR
  have hr₀ : 0 < r₀ := sub_pos.2 ((div_lt_one (by linarith only [hR'])).2 (by linarith only [hR']))
  have hv : 0 ≤ (r : ℝ) * t / r₀ := by positivity
  have hl₀ : l ≤ 0 := by omega
  have hn : -N + 2 ≤ l := by omega
  let w (i : Fin r) : Window d := ⟨1, latticePt (l - 2) (a i).1, l, ⟨(a i).1, rfl⟩⟩
  have hw (i) : (w i).rot = 1 ∧ (w i).scale = l := ⟨rfl, rfl⟩
  have hWQ (i) : (w i).carrier ⊆ cube (latticePt l (z i)) (l + jd) := by
    have H := qiwinB6_window_geometry hjd (w i) rfl (latticePt l (z i)) (hz i)
    exact subset_closure.trans (H.1.trans H.2.1)
  have hsub (i) : (w i).carrier ⊆ cube 0 0 := (hWQ i).trans
    ((compare_cube_mono _ (by omega : l + (jd : ℤ) ≤ l + jd + 4)).trans (subset_closure.trans (hU i)))
  have hWl (i) : cube (latticePt (l - 2) (a i).1) l ⊆ cube 0 0 := by
    have h := hsub i
    rwa [exmax_carrier_of_rot_one (hw i).1] at h
  have hI (i) : cube (w i).centre ((w i).scale - 2) ⊆ cube 0 0 :=
    (compare_cube_mono _ (by omega : l - 2 ≤ l)).trans (hWl i)
  have hcell (y : cellIndex d (-N) (-2)) : cube (latticePt (-N) y.1) (-N) ⊆ cube 0 0 := by
    have h := (cube_cellPartition (show -N ≤ -2 by omega) (0 : Vec d)).2.1 y.1 y.2
    rw [zero_add] at h
    exact h.trans (compare_cube_mono _ (by omega))
  obtain ⟨ν, hν⟩ := order_exists_seq_viscosity
  let Mν (j : ℕ) : ABKModel d := { M with nu := (ν j).1, nu_pos := (ν j).2 }
  let osc (j : ℕ) (i : Fin r) (ω : ℤ → ShellField d) : ℝ :=
    cubeOscillation (cube (latticePt (l - 2) (a i).1) l) l (orderViscousSolution (ν j) ξ ω)
  let A (j : ℕ) (i : Fin r) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
    (Fintype.card (cellIndex d (-N) (l - 2)) : ℝ≥0∞)⁻¹ * ∑ b : cellIndex d (-N) (l - 2),
      ENNReal.ofReal (vecNorm (matVecMul (cubeMatrix (ν j).2 0 0
        (cube (latticePt (-N) (crvar2Equiv hnl hl (a i, b)).1) (-N)) ω) ξ) ^ p)
  let Q (j : ℕ) (i : Fin r) : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal
    (cubeOscillation (cube (latticePt l (z i)) (l + jd + 4)) (l + jd + 4)
      (orderViscousSolution (ν j) ξ ω) ^ ((r : ℝ) * t / r₀)) ∂M.P.toMeasure
  let Smax (j : ℕ) : ℝ≥0∞ := (Finset.Icc (-N + 2) l).sup (structureFunction (Mν j) (-N) e e p)
  have hosc₀ (j i ω) : 0 ≤ osc j i ω := exosc_cubeOscillation_nonneg ..
  -- the bound at positive viscosity
  have hν_le (j : ℕ) : ∫⁻ ω, ∏ i, (ENNReal.ofReal (g (osc j i ω)) * A j i ω) ∂M.P.toMeasure ≤
      ENNReal.ofReal κ ^ r * (ENNReal.ofReal (((d : ℝ) ^ 2 * C) ^ p) * Smax j ^ r * ∑ i, Q j i ^ r₀) := by
    have h := HW γ ⟨hγ, hle₁⟩ p hp t ht (Mν j) hM hrot hM.2.2 (-N) e he 0 l hn hl₀ r hr hr₂ w
      (fun i ↦ latticePt l (z i)) hw hz hsep hU ξ hξ
    have hQ (i : Fin r) : ∫⁻ ω, Moments.cubeOscAvg (Mν j) (l + jd) 0 (latticePt l (z i)) ξ
        (subset_closure.trans (hU i)) ω ^ ((r : ℝ) * t / r₀) ∂M.P.toMeasure = Q j i := by
      refine lintegral_congr fun ω ↦ ?_
      unfold Moments.cubeOscAvg
      exact ENNReal.ofReal_rpow_of_nonneg (exosc_cubeOscillation_nonneg ..) hv
    have hW (i : Fin r) : cube (w i).centre (l - 4 + 4) ⊆ cube 0 0 := by
      rw [sub_add_cancel]
      exact hWl i
    have hpt (ω : ℤ → ShellField d) : ∏ i, (ENNReal.ofReal (g (osc j i ω)) * A j i ω) ≤
        ENNReal.ofReal κ ^ r * (ENNReal.ofReal (((d : ℝ) ^ 2) ^ p) *
          ∏ i, (Moments.cubeOscAvg (Mν j) (l - 4) 0 (w i).centre ξ (hW i) ω ^ t *
            ∑ k : Fin d, flatObservable (sigmaBar (Mν j)) Cδ (Mν j).nu (-N) (Pi.single k 1) p 0 (w i) ω)) := by
      have h₁ := Moments.qiwin_prod_windowCellAvg_le (Mν j) Cδ hp₁ hr₂ w hw hn hl₀ hsub hI hW ξ ω
      simp only [fun i ↦ order_windowCellAvg_eq (Mν j) p hn hnl hl (a i) (w i) rfl rfl (hI i) ξ ω] at h₁
      have hO (i : Fin r) : Moments.cubeOscAvg (Mν j) (l - 4) 0 (w i).centre ξ (hW i) ω =
          ENNReal.ofReal (osc j i ω) := Moments.cubeOscAvg_sub_four (Mν j) l 0 _ ξ (hW i) ω
      have h₂ (i : Fin r) : ENNReal.ofReal (g (osc j i ω)) * ENNReal.ofReal (osc j i ω) ^ p ≤
          ENNReal.ofReal κ * ENNReal.ofReal (osc j i ω) ^ t := by
        rw [ENNReal.ofReal_rpow_of_nonneg (hosc₀ j i ω) hp₀, ENNReal.ofReal_rpow_of_nonneg (hosc₀ j i ω) ht₀,
          ← ENNReal.ofReal_mul' (Real.rpow_nonneg (hosc₀ j i ω) _), ← ENNReal.ofReal_mul hκ]
        exact ENNReal.ofReal_le_ofReal (hgκ _ (hosc₀ j i ω))
      rw [Finset.prod_mul_distrib]
      refine (mul_le_mul' le_rfl h₁).trans ?_
      rw [mul_left_comm, mul_left_comm (ENNReal.ofReal κ ^ r), ← Finset.prod_mul_distrib]
      refine mul_le_mul' le_rfl ?_
      calc _ ≤ ∏ i : Fin r, (ENNReal.ofReal κ * (ENNReal.ofReal (osc j i ω) ^ t *
            ∑ k : Fin d, flatObservable (sigmaBar (Mν j)) Cδ (Mν j).nu (-N) (Pi.single k 1) p 0 (w i) ω)) := by
            refine Finset.prod_le_prod fun i _ ↦ ?_
            rw [hO, ← mul_assoc, ← mul_assoc]
            exact mul_le_mul' (h₂ i) le_rfl
        _ = _ := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            simp only [hO]
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul' le_rfl ((mul_le_mul' le_rfl h).trans_eq ?_)
    rw [Real.mul_rpow (by positivity) hC₀.le, ENNReal.ofReal_mul (by positivity)]
    rw [mul_assoc, mul_assoc, mul_assoc]
    exact congrArg (fun x ↦ ENNReal.ofReal (((d : ℝ) ^ 2) ^ p) * (ENNReal.ofReal (C ^ p) * (Smax j ^ r * x)))
      (Finset.sum_congr rfl fun i _ ↦ congrArg (· ^ r₀) (hQ i))
  -- the limit of the right side
  have hSlim : Tendsto Smax atTop (𝓝 (exexistSeq M e p S)) :=
    (HS γ hγ hle₄ M hM hrot e he p hp.1 (-N) l S hS₂ (by omega)).comp hν
  have hS₀ : exexistSeq M e p S ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le ?_ ((HF γ hγ hle₆ M hM hrot e he p hp₁).2 (max (S : ℤ) 2) (le_max_right ..)))
    exact ENNReal.ofReal_pos.2 (by positivity)
  have hS₁ : exexistSeq M e p S ≠ ∞ := by
    have h := (HT γ hγ hle₇ M hM hrot e he p hp.1 l (-N) hn).2.ne
    rwa [exexistSeq_eq M e p (n := S) _ (by omega)] at h
  have hQlim (i : Fin r) : Tendsto (fun j ↦ Q j i) atTop (𝓝 (∫⁻ ω, ENNReal.ofReal
      (cubeOscillation (cube (latticePt l (z i)) (l + jd + 4)) (l + jd + 4)
        (inviscidSolution 0 ξ ω) ^ ((r : ℝ) * t / r₀)) ∂M.P.toMeasure)) := by
    have hidx : ((jd + 4 : ℕ) : ℤ) - (s : ℤ) = l + jd + 4 := by push_cast; omega
    have h := (HI γ hγ hle₅ M hM hrot _ hv (jd + 4) ξ s {z i} (fun _ ↦ 1) (fun m hm ↦ by
      rw [Finset.mem_singleton.1 hm, hidx, ← hs]
      exact ⟨zero_le_one, subset_closure.trans (hU i)⟩)).comp hν
    simp only [Finset.sum_singleton, one_mul, hidx, ← hs] at h
    exact h
  have hRlim : Tendsto (fun j ↦ ENNReal.ofReal κ ^ r * (ENNReal.ofReal (((d : ℝ) ^ 2 * C) ^ p) * Smax j ^ r *
      ∑ i, Q j i ^ r₀)) atTop (𝓝 (ENNReal.ofReal κ ^ r * (ENNReal.ofReal (((d : ℝ) ^ 2 * C) ^ p) *
        exexistSeq M e p S ^ r * ∑ i, (∫⁻ ω, ENNReal.ofReal
          (cubeOscillation (cube (latticePt l (z i)) (l + jd + 4)) (l + jd + 4)
            (inviscidSolution 0 ξ ω) ^ ((r : ℝ) * t / r₀)) ∂M.P.toMeasure) ^ r₀))) := by
    have hK₀ : ENNReal.ofReal (((d : ℝ) ^ 2 * C) ^ p) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
    refine ENNReal.Tendsto.mul (ENNReal.Tendsto.const_mul (ENNReal.Tendsto.pow hSlim) (Or.inr ENNReal.ofReal_ne_top))
      (Or.inl (mul_ne_zero hK₀ (pow_ne_zero _ hS₀)))
      (tendsto_finsetSum _ fun i _ ↦ (ENNReal.continuous_rpow_const.tendsto _).comp (hQlim i))
      (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hS₁)))
  refine exosc_fatou (fun j ↦ ?_) ?_ hRlim (Eventually.of_forall hν_le)
  · refine Finset.aemeasurable_fun_prod _ fun i _ ↦ AEMeasurable.mul ?_ ?_
    · exact (hg.measurable.comp (order_measurable_oscillation (hWl i) ξ (ν j))).ennreal_ofReal.aemeasurable
    · exact aemeasurable_const.mul (Finset.aemeasurable_fun_sum _ fun b _ ↦
        qisecond_cell_measurable (Mν j) (m := 0) (by omega) p ξ (crvar2Equiv hnl hl (a i, b)))
  · filter_upwards [HO γ hγ hle₂ M hM hrot, (ae_all_iff (ι := cellIndex d (-N) (-2))).2 fun y ↦
      (HB γ hγ hle₃ M hM hrot 0 (-N) y.1 (hcell y)).1] with ω hω hω'
    have hcont := (order_continuous_cellNorm ξ).rpow_const (p := p) fun _ ↦ Or.inr hp₀
    have : Nonempty (cellIndex d (-N) (l - 2)) := ⟨⟨0, crvar2_zero_mem _ _⟩⟩
    have hcardJ : (Fintype.card (cellIndex d (-N) (l - 2)) : ℝ≥0∞)⁻¹ ≠ ∞ :=
      ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    refine ENNReal.tendsto_finsetProd_of_ne_top _ (fun i _ ↦ ?_) fun i _ ↦ ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hcardJ (ENNReal.sum_ne_top.2 fun b _ ↦ ENNReal.ofReal_ne_top))
    refine ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal ((hg.tendsto _).comp ((hω ξ _ l (hWl i)).comp hν)))
      (Or.inr (ENNReal.mul_ne_top hcardJ (ENNReal.sum_ne_top.2 fun b _ ↦ ENNReal.ofReal_ne_top)))
      (ENNReal.Tendsto.const_mul (tendsto_finsetSum _ fun b _ ↦ ENNReal.tendsto_ofReal
        ((hcont.tendsto _).comp ((hω' (crvar2Equiv hnl hl (a i, b))).comp hν))) (Or.inr hcardJ))
      (Or.inr ENNReal.ofReal_ne_top)

end QuenchedIntermittency
