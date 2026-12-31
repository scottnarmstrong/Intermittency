module

public import LagrangianIntermittency.Ext.Floor.Neighbour.Comparison
public import LagrangianIntermittency.Ext.Floor.Layer.Tiles
public import AnomalousScaling.Frozen.Defs.latticePt
public import Mathlib.MeasureTheory.Function.EssSup
import LagrangianIntermittency.Ext.Floor.Layer.Selection
import LagrangianIntermittency.Ext.Floor.Layer.Chain
import LagrangianIntermittency.Ext.Floor.Layer.Minimum
import LagrangianIntermittency.ABK5.Package.Carrier
import AnomalousScaling.Exports.ABKInputsP3
public import AnomalousScaling.Exports.LagrangianP2Reg
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Frozen.cube_isDomain
import AnomalousScaling.LocalStability.Exact.Adjoint
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Measurability.Cutoff
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! # Essential oscillation contraction across a good layer

Lemma 9.3 (`sections/06-floor.tex:150–176`). The contraction and the local comparison use one
calibration of the good cubes. -/

public section

open MeasureTheory Metric Set Filter Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section5.Support Algsuperdiff.Section5.Percolation
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Freezing
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open DivergenceFormProcess.Form
open AnomalousScaling

namespace LagrangianIntermittency

open FloorLayer

variable {d : ℕ}

private theorem floorLayer_center_dist (x : Vec d) (j : ℤ)
    {u v : Fin d → ℤ} (h : siteDist u v ≤ 1) :
    dist (x + latticePt j u) (x + latticePt j v) ≤ (3 : ℝ) ^ j := by
  rw [dist_pi_le_iff (by positivity)]
  intro a
  simp only [Pi.add_apply, Real.dist_eq, add_sub_add_left_eq_sub, latticePt,
    Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]
  rw [abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 3) j)]
  apply mul_le_of_le_one_right (by positivity)
  have hcoord := (natAbs_sub_le_siteDist u v a).trans h
  rw [← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  exact_mod_cast hcoord

private theorem floorLayer_test_subset (x : Vec d) (k : ℤ) (r : ℕ) (hr : 1 ≤ r)
    {w : Fin d → ℤ} (hw : w ∈ {v | inCube (r + 1) v} ∪ floorBoundary {v | inCube (r + 1) v}) :
    cube (x + latticePt (k - r - 2) w) (k - r) ⊆ cube x k := by
  let i : ℤ := k - r
  let j : ℤ := i - 2
  obtain ⟨v, hv, hz⟩ : ∃ v, inCube (r + 1) v ∧
      dist (x + latticePt j w) (x + latticePt j v) ≤ (3 : ℝ) ^ j := by
    rcases hw with hw | ⟨_, v, hv, hadj⟩
    · exact ⟨w, hw, by simp only [dist_self, (zpow_pos (by norm_num : (0 : ℝ) < 3) j).le]⟩
    · refine ⟨v, hv, ?_⟩
      obtain ⟨a, ha⟩ := floorGrid_adj_iff.mp hadj
      obtain ⟨b, hb, rfl⟩ : ∃ b : ℤ, (b = 1 ∨ b = -1) ∧ w = v + Pi.single a b :=
        ha.elim (fun h ↦ ⟨1, Or.inl rfl, h⟩) (fun h ↦ ⟨-1, Or.inr rfl, h⟩)
      rw [dist_pi_le_iff (by positivity)]
      intro l
      simp only [latticePt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.dist_eq,
        add_sub_add_left_eq_sub, ← mul_sub, Int.cast_add, add_sub_cancel_left, abs_mul,
        abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 3) j)]
      apply mul_le_of_le_one_right (by positivity)
      by_cases hal : l = a
      · subst l
        rcases hb with rfl | rfl <;> simp
      · simp [Pi.single_eq_of_ne hal]
  have hcenter : x + latticePt j v ∈ closure (cube x (k - 1)) := by
    have hu := floorTile_union_cube x j (r + 1)
    rw [show j + ((r + 1 : ℕ) : ℤ) = k - 1 by dsimp [j, i]; omega] at hu
    rw [← hu]
    exact mem_iUnion₂.2 ⟨v, hv, Metric.mem_closedBall_self (by positivity)⟩
  have hball : cube x (k - 1) = Metric.ball x ((3 : ℝ) ^ (k - 1) / 2) := by
    ext y
    rw [mem_cube_iff_norm_sub_lt, Metric.mem_ball, dist_eq_norm]
  rw [hball, closure_ball x (by positivity), Metric.mem_closedBall] at hcenter
  have h₁ : (3 : ℝ) ^ (k - 1) * 3 = 3 ^ k := by
    rw [← zpow_add_one₀ (by norm_num)]
    congr 1
    omega
  have hi : (3 : ℝ) ^ i ≤ 3 ^ (k - 1) := zpow_le_zpow_right₀ (by norm_num) (by dsimp [i]; omega)
  have hj : (3 : ℝ) ^ j = (3 : ℝ) ^ i / 9 := by
    rw [show j = i - 2 from rfl, zpow_sub₀ (by norm_num)]
    norm_num
  intro y hy
  rw [mem_cube_iff_norm_sub_lt, ← dist_eq_norm] at hy ⊢
  have htri := dist_triangle y (x + latticePt j w) x
  have htri' := dist_triangle (x + latticePt j w) (x + latticePt j v) x
  change dist y (x + latticePt j w) < (3 : ℝ) ^ i / 2 at hy
  linarith only [htri, htri', hy, hcenter, hz, h₁, hi, hj, show 0 < (3 : ℝ) ^ (k - 1) by positivity]

private theorem floorLayer_closedBall_eq (z : Vec d) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Metric.closedBall z ρ = {y | ∀ a, |y a - z a| ≤ ρ} := by
  ext y
  simp only [Metric.mem_closedBall, dist_pi_le_iff hρ, Real.dist_eq, mem_ofPred_eq]

private theorem floorLayer_half_tile {V : Set (Vec d)} (hV : IsClosed V)
    {f : Vec d → ℝ} (hf : ContinuousOn f V) (mid : ℝ) :
    (∃ E, MeasurableSet E ∧ E ⊆ V ∧ volume V ≤ 2 * volume E ∧ ∀ y ∈ E, mid ≤ f y) ∨
    (∃ E, MeasurableSet E ∧ E ⊆ V ∧ volume V ≤ 2 * volume E ∧ ∀ y ∈ E, f y ≤ mid) := by
  let E := V ∩ f ⁻¹' Ici mid
  let F := V ∩ f ⁻¹' Iic mid
  have hEF : E ∪ F = V := by
    ext y
    constructor
    · exact fun h ↦ h.elim And.left And.left
    · exact fun hy ↦ (le_total mid (f y)).elim (fun h ↦ Or.inl ⟨hy, h⟩) (fun h ↦ Or.inr ⟨hy, h⟩)
  have hVvol : volume V ≤ volume E + volume F := hEF ▸ measure_union_le E F
  rcases le_total (volume E) (volume F) with h | h
  · exact Or.inr ⟨F, (hf.preimage_isClosed_of_isClosed hV isClosed_Iic).measurableSet, inter_subset_left,
      hVvol.trans ((add_le_add_left h _).trans_eq (two_mul _).symm), fun _ hy ↦ hy.2⟩
  · exact Or.inl ⟨E, (hf.preimage_isClosed_of_isClosed hV isClosed_Ici).measurableSet, inter_subset_left,
      hVvol.trans ((add_le_add_right h _).trans_eq (two_mul _).symm), fun _ hy ↦ hy.2⟩

private theorem floorLayer_exp_bound {cnb : ℝ} (hc : 0 < cnb) (hc₁ : cnb < 1)
    {J : ℕ} {S A C : ℝ} (hS : 1 ≤ S) (hJ : (J : ℝ) ≤ A * S)
    (hC : A * (-Real.log cnb) + Real.log 2 ≤ C) :
    Real.exp (-(C * S)) ≤ cnb ^ J / 2 := by
  have hlog := Real.log_neg hc hc₁
  have h₂ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [← Real.exp_log hc, ← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_log (by norm_num : (0 : ℝ) < 2),
    ← Real.exp_neg, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hj := mul_le_mul_of_nonneg_right hJ (neg_nonneg.mpr hlog.le)
  have hs := le_mul_of_one_le_right h₂ hS
  have hC' := mul_le_mul_of_nonneg_right hC (zero_le_one.trans hS)
  nlinarith only [hj, hs, hC']


/-- The good-tile lower bound holds on the frontier and therefore in the enclosed interior. -/
theorem floorLayer_compare_inside [NeZero d] {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (x : Vec d) (j : ℤ) (P : Set (Fin d → ℤ))
    (hcompact : IsCompact (closure (floorInterior x j P)))
    (hΩU : closure (floorInterior x j P) ⊆ U)
    (hVU : ∀ w ∈ floorBoundary P, floorTile x j w ⊆ U)
    {ν : ℝ} (hν : 0 < ν) {k : CoeffField d}
    (hk : ∀ᵐ y ∂volume.restrict U, matTranspose (k y) = -k y)
    {u : H1Function U}
    (hu : IsScalarForcedWeakSolution (fun y ↦ ν • (1 : Mat d) + k y) U (fun _ ↦ 0) u)
    {f : Vec d → ℝ} (hf : ContinuousOn f U)
    (hfu : f =ᵐ[volume.restrict U] u.toFun) {b : ℝ}
    (htile : ∀ w ∈ floorBoundary P, ∀ᵐ y ∂volume.restrict (floorTile x j w), b ≤ u.toFun y) :
    (∀ y ∈ frontier (floorInterior x j P), b ≤ f y) ∧
      ∀ y ∈ floorInterior x j P, b ≤ f y := by
  have hfront : ∀ y ∈ frontier (floorInterior x j P), b ≤ f y := by
    intro y hy
    obtain ⟨w, hw, hyw⟩ := mem_iUnion₂.mp (floorInterior_frontier_subset x j P hy)
    have hsub := hVU w hw
    have hae : (fun y ↦ max b (f y)) =ᵐ[volume.restrict (floorTile x j w)] f := by
      filter_upwards [htile w hw, ae_restrict_of_ae_restrict_of_subset hsub hfu] with y hy he
      exact max_eq_right (he.symm ▸ hy)
    have hcont := hf.mono hsub
    have hcl : floorTile x j w ⊆ closure (interior (floorTile x j w)) := by
      change Metric.closedBall (x + latticePt j w) ((3 : ℝ) ^ j / 2) ⊆ _
      rw [← closure_ball _ (by positivity : (3 : ℝ) ^ j / 2 ≠ 0)]
      exact closure_mono (interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball)
    have hyb := Measure.eqOn_of_ae_eq hae (continuous_max.comp_continuousOn (continuousOn_const.prodMk hcont))
      hcont hcl hyw
    exact (le_max_left b (f y)).trans_eq hyb
  exact ⟨hfront, floorLayer_minimum hU isOpen_interior hcompact hΩU hν hk hu hf hfu hfront⟩

/-- Lemma 9.3 with the very same comparison constants as Lemma 9.2.
The last conjunct is the separating-layer clause of `floorBounds`. -/
theorem floor_separatingLayer (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (Cgood : ℝ) (hCgood : 0 < Cgood) :
    ∃ γLocal a₀ δ₀ cnb C : ℝ, ∃ ha₀ : 0 < a₀,
    0 < γLocal ∧ γLocal ≤ 1 / 32 ∧
    ∃ hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) (1 / 4),
    0 < cnb ∧ cnb < 1 ∧ 1 ≤ C ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γLocal →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    (∀ i m : ℤ, i ≤ m → ∀ (z : Vec d) (ω : Cutoff.CutoffSample d),
      IsFloorGood M Cgood a₀ δ₀ hCgood ha₀ hδ₀ i z ω →
    ∀ u : H1Function (cube z i), IsDivFormWeakSolutionOn (coeffField M.nu m ω.1) (cube z i) u 0 →
      (∀ᵐ x ∂volume.restrict (cube z i), 0 ≤ u x) →
    ∀ t : ℝ, 0 < t → ∀ E : Set (Vec d), MeasurableSet E →
      E ⊆ {x | ∀ a, |x a - z a| ≤ (3 : ℝ) ^ i / 18} →
      volume {x : Vec d | ∀ a, |x a - z a| ≤ (3 : ℝ) ^ i / 18} ≤ 2 * volume E →
      (∀ᵐ x ∂volume.restrict E, t ≤ u x) →
      ∀ᵐ x ∂volume.restrict {x : Vec d | ∀ a, |x a - z a| ≤ (3 : ℝ) ^ i / 3}, cnb * t ≤ u x) ∧
    (∀ (x : Vec d) (k : ℤ) (r : ℕ) (hr : 4 ≤ r), ∀ m : ℤ, k ≤ m → ∀ ω : Cutoff.CutoffSample d,
      (∀ Γ : List (Fin d → ℤ), IsFloorCrossing r hr Γ → Γ.Nodup →
        (3 : ℝ) ^ r / 2 ≤ ({v | v ∈ Γ.tail ∧
          IsFloorGood M Cgood a₀ δ₀ hCgood ha₀ hδ₀ (k - r) (x + latticePt (k - r - 2) v) ω}.ncard : ℝ)) →
    ∀ u : H1Function (cube x k), IsDivFormWeakSolutionOn (coeffField M.nu m ω.1) (cube x k) u 0 →
      (∃ K : ℝ, ∀ᵐ y ∂volume.restrict (cube x k), |u y| ≤ K) →
      essSup u.toFun (volume.restrict (cube x (k - 2))) -
          essInf u.toFun (volume.restrict (cube x (k - 2))) ≤
        (1 - Real.exp (-(C * ((3 : ℝ) ^ r) ^ (d - 1)))) *
          (essSup u.toFun (volume.restrict (cube x k)) - essInf u.toFun (volume.restrict (cube x k)))) := by
  classical
  let : NeZero d := ⟨by omega⟩
  obtain ⟨γLocal, a₀, δ₀, cnb, ha₀, hγpos, hγ32, hδ₀, hcnb, hcnb₁, hnb⟩ :=
    floor_neighbourComparison d hd cstar hcstar Cgood hCgood
  let A : ℝ := 3 * 4 ^ d
  let C := max 1 (A * (-Real.log cnb) + Real.log 2)
  refine ⟨γLocal, a₀, δ₀, cnb, C, ha₀, hγpos, hγ32, hδ₀, hcnb, hcnb₁, le_max_left _ _, ?_⟩
  intro γ hγ hγle M hM hrot
  have hcompare := hnb γ hγ hγle M hM hrot
  refine ⟨hcompare, ?_⟩
  intro x k r hr m hkm ω hcross u hu hb
  let i : ℤ := k - r
  let j : ℤ := k - r - 2
  let U := cube x k
  let I := cube x (k - 2)
  let a := (coeffField M.nu m ω.1).toFun
  let lo := essInf u.toFun (volume.restrict U)
  let hi := essSup u.toFun (volume.restrict U)
  let t := (hi - lo) / 2
  let S : ℝ := ((3 : ℝ) ^ r) ^ (d - 1)
  let q := Real.exp (-(C * S))
  have hU := LocalStability.isOpenBoundedConvexDomain_cube x k
  have hI := cube_isDomain x (k - 2)
  have hIU : I ⊆ U := compare_cube_mono x (by omega)
  let : NeBot (ae (volume.restrict I)) :=
    ae_restrict_neBot.mpr (hI.1.measure_ne_zero _ hI.2.2)
  obtain ⟨K, hK⟩ := hb
  have hlo : ∀ᵐ y ∂volume.restrict U, lo ≤ u.toFun y :=
    ae_essInf_le ⟨-K, hK.mono fun _ hy ↦ (abs_le.mp hy).1⟩
  have hhi : ∀ᵐ y ∂volume.restrict U, u.toFun y ≤ hi :=
    ae_le_essSup ⟨K, hK.mono fun _ hy ↦ (abs_le.mp hy).2⟩
  have hloI := ae_restrict_of_ae_restrict_of_subset hIU hlo
  have hhiI := ae_restrict_of_ae_restrict_of_subset hIU hhi
  have hosc (l h : ℝ) (hl : ∀ᵐ y ∂volume.restrict I, l ≤ u.toFun y)
      (hh : ∀ᵐ y ∂volume.restrict I, u.toFun y ≤ h) :
      essSup u.toFun (volume.restrict I) - essInf u.toFun (volume.restrict I) ≤ h - l :=
    sub_le_sub (essSup_le_of_ae_le h hh (IsCoboundedUnder.of_frequently_ge hloI.frequently))
      (le_essInf_of_ae_le l hl (IsCoboundedUnder.of_frequently_le hhiI.frequently))
  change essSup u.toFun (volume.restrict I) - essInf u.toFun (volume.restrict I) ≤
    (1 - q) * (hi - lo)
  by_cases ht : 0 < t
  swap
  · have hδ : hi - lo ≤ 0 := by dsimp [t] at ht; linarith only [le_of_not_gt ht]
    have hq : 0 ≤ q := (Real.exp_pos _).le
    exact (hosc lo hi hloI hhiI).trans (by nlinarith only [mul_nonpos_of_nonneg_of_nonpos hq hδ])
  let good : Set (Fin d → ℤ) := {v | IsFloorGood M Cgood a₀ δ₀ hCgood ha₀ hδ₀ i
    (x + latticePt j v) ω}
  obtain ⟨hfill, -, s, hs⟩ := floorLayers_of_crossings hd r hr good (by
    intro v vs hadj hv htail hmid hlast hnodup
    exact hcross (v :: vs) ⟨hadj, hv, htail, hmid, hlast⟩ hnodup)
  let P := floorFill {v : Fin d → ℤ | inCube (r + 1) v}
    {v | floorCostDistance {v | inCube r v}
      (floorCost {v | inCube r v} {v | inCube (r + 1) v} good) v ≤ s.1}
  obtain ⟨hP₀, hP₁, hP₂, -, -, hne, hfin, hconn, hgood⟩ := hfill s
  let B := floorBoundary P
  let Ω := floorInterior x j P
  obtain ⟨hIΩ, hΩcl, hclU⟩ := floorInterior_cube_bounds x k r P (hP₀.trans hP₁) hP₂
  have hΩU := hΩcl.trans hclU
  have hΩcp : IsCompact (closure Ω) :=
    (cube_isDomain x (k - 1)).2.1.isCompact_closure.of_isClosed_subset isClosed_closure hΩcl
  have hS : 1 ≤ S := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have hJ : (B.ncard : ℝ) ≤ A * S := by
    dsimp only [A, S, B]
    exact_mod_cast hs
  have hq : q ≤ cnb ^ B.ncard / 2 := floorLayer_exp_bound hcnb hcnb₁ hS hJ (le_max_right _ _)
  let z (v : B) := x + latticePt j v.1
  let V (v : B) := floorTile x j v.1
  let W (v : B) := {y : Vec d | ∀ b, |y b - z v b| ≤ (3 : ℝ) ^ i / 3}
  have hj : (3 : ℝ) ^ j = (3 : ℝ) ^ i / 9 := by
    rw [show j = i - 2 by rfl, zpow_sub₀ (by norm_num)]
    norm_num
  have hV (v : B) : V v = {y | ∀ b, |y b - z v b| ≤ (3 : ℝ) ^ i / 18} := by
    change Metric.closedBall (z v) ((3 : ℝ) ^ j / 2) = _
    rw [hj, show (3 : ℝ) ^ i / 9 / 2 = 3 ^ i / 18 by ring]
    exact floorLayer_closedBall_eq _ (by positivity)
  have hWQ (v : B) : W v ⊆ cube (z v) i := by
    change {y : Vec d | ∀ b, |y b - z v b| ≤ (3 : ℝ) ^ i / 3} ⊆ _
    rw [← floorLayer_closedBall_eq _ (by positivity)]
    intro y hy
    rw [Metric.mem_closedBall] at hy
    rw [mem_cube_iff_norm_sub_lt, ← dist_eq_norm]
    linarith only [hy, show 0 < (3 : ℝ) ^ i by positivity]
  have htet (v w : B) (hvw : siteDist w.1 v.1 ≤ 1) : V w ⊆ W v := by
    change V w ⊆ {y : Vec d | ∀ b, |y b - z v b| ≤ (3 : ℝ) ^ i / 3}
    rw [← floorLayer_closedBall_eq _ (by positivity)]
    intro y hy
    have hy' : dist y (z w) ≤ (3 : ℝ) ^ j / 2 := hy
    have hz := floorLayer_center_dist x j hvw
    have htri := dist_triangle y (z w) (z v)
    apply Metric.mem_closedBall.mpr
    change dist (z w) (z v) ≤ (3 : ℝ) ^ j at hz
    linarith only [htri, hz, hy', hj, show 0 ≤ (3 : ℝ) ^ i by positivity]
  have hQU (v : B) : cube (z v) i ⊆ U :=
    floorLayer_test_subset x k r (by omega) (hgood v.1 v.2).1.1.1
  have hVU (v : B) : V v ⊆ U :=
    (htet v v (by simp only [siteDist_self, Nat.zero_le])).trans ((hWQ v).trans (hQU v))
  have hVs (v : B) : IsClosed (V v) := Metric.isClosed_closedBall
  obtain ⟨w, hw⟩ := hne
  let w₀ : B := ⟨w, hw⟩
  have him : i ≤ m := by dsimp [i]; omega
  have hscalar (v : H1Function U) (hv : IsDivFormWeakSolutionOn a U v 0) :
      IsScalarForcedWeakSolution a U (fun _ ↦ 0) v := by
    refine ⟨MemLp.zero, fun φ ↦ ?_⟩
    simpa only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero, zero_mul] using
      (isDivFormWeakSolutionOn_def.mp hv) φ
  obtain ⟨f, hf, hfu, -⟩ := continuousOn_of_weakSolution_continuousCoeff hd hU.isOpen M.nu_pos
    (FirstOrder.osa_symmPart_coeffField M.nu m ω.1)
    (((continuous_coeffField M.nu m ω.1).sub continuous_const).continuousOn)
    (show MemScalarLInfOn U (fun _ ↦ 0) from MemLp.zero) (hscalar u hu)
  have hacut : a = fun y ↦ M.nu • (1 : Mat d) + Cutoff.cutoff m ω y := by
    funext y
    rw [show a y = coeffField M.nu m ω.1 y from rfl, liabk5_coeffField_eq, Cutoff.coefficientCutoff_apply]
  have hside (v : H1Function U) (hv : IsDivFormWeakSolutionOn a U v 0)
      (hv₀ : ∀ᵐ y ∂volume.restrict U, 0 ≤ v.toFun y) (g : Vec d → ℝ)
      (hg : ContinuousOn g U) (hgv : g =ᵐ[volume.restrict U] v.toFun)
      (E : Set (Vec d)) (hE : MeasurableSet E) (hEV : E ⊆ V w₀)
      (hvol : volume (V w₀) ≤ 2 * volume E) (htE : ∀ᵐ y ∂volume.restrict E, t ≤ v.toFun y) :
      ∀ᵐ y ∂volume.restrict I, q * (hi - lo) ≤ v.toFun y := by
    have hlocal (w : B) (b : ℝ) (hb : 0 < b) (F : Set (Vec d)) (hF : MeasurableSet F)
        (hFV : F ⊆ V w) (hvolF : volume (V w) ≤ 2 * volume F)
        (hbF : ∀ᵐ y ∂volume.restrict F, b ≤ v.toFun y) :
        ∀ᵐ y ∂volume.restrict (W w), cnb * b ≤ v.toFun y := by
      have hopen := (cube_isDomain (z w) i).1
      rw [hV w] at hFV hvolF
      exact hcompare i m him (z w) ω (hgood w.1 w.2).1.2
        (v.restrict hopen (hQU w)) (isDivFormWeakSolutionOn_restrict hopen (hQU w) hv)
        (ae_restrict_of_ae_restrict_of_subset (hQU w) hv₀) b hb F hF hFV hvolF hbF
    have hseed := ae_restrict_of_ae_restrict_of_subset
      (htet w₀ w₀ (by simp only [siteDist_self, Nat.zero_le])) (hlocal w₀ t ht E hE hEV hvol htE)
    have hchain := floorLayer_chain x j hfin hconn w₀ hcnb hcnb₁.le ht hseed (by
      intro v' w' hstar b hb hv'
      exact ae_restrict_of_ae_restrict_of_subset (htet v' w' (by
        change siteDist v'.1 w'.1 = 1 at hstar
        rw [siteDist_comm, hstar]))
        (hlocal v' b hb (V v') (hVs v').measurableSet Subset.rfl (by
          rw [two_mul]; exact le_self_add) hv'))
    let b := cnb ^ B.ncard * t
    have hweak := hscalar v hv
    rw [hacut] at hweak
    have hgΩ := (floorLayer_compare_inside hU x j P hΩcp hΩU
      (fun w hw ↦ hVU ⟨w, hw⟩) M.nu_pos (Eventually.of_forall (Cutoff.cutoff_skew m ω))
      hweak hg hgv (fun w hw ↦ hchain ⟨w, hw⟩)).2
    have hqb : q * (hi - lo) ≤ b := by
      dsimp only [b, t]
      have hδ : 0 ≤ hi - lo := by dsimp [t] at ht; linarith only [ht]
      have h := mul_le_mul_of_nonneg_right hq hδ
      linarith only [h]
    filter_upwards [ae_restrict_mem hI.1.measurableSet,
      ae_restrict_of_ae_restrict_of_subset hIU hgv] with y hy he
    exact he ▸ hqb.trans (hgΩ y (hIΩ hy))
  let : IsFiniteMeasure (volume.restrict U) := hU.isBoundedDomain.isFiniteMeasure_restrict_volume
  let v (s h : ℝ) : H1Function U := s • u + H1Function.const h
  have vval (s h : ℝ) (y : Vec d) : (v s h).toFun y = s * u.toFun y + h := by
    simp only [v, H1Function.add_toFun, H1Function.smul_toFun]
    rfl
  have vsol (s h : ℝ) : IsDivFormWeakSolutionOn a U (v s h) 0 := by
    apply isDivFormWeakSolutionOn_def.mpr
    intro φ
    have he := (hscalar u hu).2 φ
    simp only [zero_mul, integral_zero] at he
    simp only [v, H1Function.add_grad, H1Function.smul_grad, H1Function.grad_const,
      add_zero, matVecMul_smul, vecDot_smul_left, integral_const_mul,
      Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero, he, mul_zero]
  have hvc (s h : ℝ) : ContinuousOn (fun y ↦ s * f y + h) U :=
    (continuousOn_const.mul hf).add continuousOn_const
  have hvae (s h : ℝ) : (fun y ↦ s * f y + h) =ᵐ[volume.restrict U] (v s h).toFun := by
    filter_upwards [hfu] with y hy
    rw [vval, hy]
  rcases floorLayer_half_tile (hVs w₀) (hf.mono (hVU w₀)) ((lo + hi) / 2) with
    ⟨E, hE, hEV, hvol, hElo⟩ | ⟨E, hE, hEV, hvol, hEhi⟩
  · have hv₀ : ∀ᵐ y ∂volume.restrict U, 0 ≤ (v 1 (-lo)).toFun y :=
      hlo.mono fun y hy ↦ by rw [vval]; linarith only [hy]
    have htE : ∀ᵐ y ∂volume.restrict E, t ≤ (v 1 (-lo)).toFun y := by
      filter_upwards [ae_restrict_mem hE,
        ae_restrict_of_ae_restrict_of_subset (hEV.trans (hVU w₀)) hfu] with y hy he
      rw [vval, ← he]
      have := hElo y hy
      dsimp [t]
      linarith only [this]
    have hl := hside (v 1 (-lo)) (vsol _ _) hv₀ _ (hvc _ _) (hvae _ _) E hE hEV hvol htE
    refine (hosc (lo + q * (hi - lo)) hi (hl.mono fun y hy ↦ ?_) hhiI).trans_eq (by ring)
    rw [vval] at hy
    linarith only [hy]
  · have hv₀ : ∀ᵐ y ∂volume.restrict U, 0 ≤ (v (-1) hi).toFun y :=
      hhi.mono fun y hy ↦ by rw [vval]; linarith only [hy]
    have htE : ∀ᵐ y ∂volume.restrict E, t ≤ (v (-1) hi).toFun y := by
      filter_upwards [ae_restrict_mem hE,
        ae_restrict_of_ae_restrict_of_subset (hEV.trans (hVU w₀)) hfu] with y hy he
      rw [vval, ← he]
      have := hEhi y hy
      dsimp [t]
      linarith only [this]
    have hh := hside (v (-1) hi) (vsol _ _) hv₀ _ (hvc _ _) (hvae _ _) E hE hEV hvol htE
    refine (hosc lo (hi - q * (hi - lo)) hloI (hh.mono fun y hy ↦ ?_)).trans_eq (by ring)
    rw [vval] at hy
    linarith only [hy]

end LagrangianIntermittency
