module

public import LagrangianIntermittency.Frozen.Defs.continuousSolution
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Exports.LagrangianP2Reg
import LagrangianIntermittency.Ext.Floor.Flat.Scales
import LagrangianIntermittency.Peclet.Holder.Solution
import LagrangianIntermittency.Process.Martingale.Basic
import LagrangianIntermittency.Paths.Measurable.Solution
import IntermittentField.Inviscid.Cell.Cover
import Mathlib.MeasureTheory.Function.EssSup

/-! # Iteration of essential oscillations in Proposition 9.1

Pass between the weak solution and its continuous representative on each
nested cube and apply the maximum principle at the outermost scale. -/

public section

open MeasureTheory Set Homogenization Filter
open AnomalousScaling IntermittentField SpontaneousStochasticity
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support

namespace LagrangianIntermittency

variable {d : ℕ}

private theorem floorFlat_outer_cube {m n : ℤ} {y : Fin d → ℤ}
    (hy : y ∈ cellIndex d n (m - 2)) : cube (latticePt n y) (m - 1) ⊆ cube (0 : Vec d) m := by
  intro z hz
  have hc : ‖latticePt n y‖ < (3 : ℝ) ^ (m - 2) / 2 := by
    have hh : latticePt n y ∈ cube (0 : Vec d) (m - 2) := by
      rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, neg_zero, vadd_eq_add, zero_add]
      exact hy
    simpa only [mem_cube_iff_norm_sub_lt, sub_zero] using hh
  rw [mem_cube_iff_norm_sub_lt] at hz ⊢
  have h₃ : (3 : ℝ) ^ (m - 1) * 3 = 3 ^ m := by
    rw [show (3 : ℝ) ^ (m - 1) * 3 = 3 ^ (m - 1) * 3 ^ (1 : ℤ) by rw [zpow_one],
      ← zpow_add₀ (by norm_num)]
    congr 1
    omega
  have hle : (3 : ℝ) ^ (m - 2) ≤ 3 ^ (m - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  calc
    ‖z - 0‖ = ‖z‖ := by rw [sub_zero]
    _ ≤ ‖z - latticePt n y‖ + ‖latticePt n y‖ := norm_le_norm_sub_add _ _
    _ < 3 ^ (m - 1) / 2 + 3 ^ (m - 2) / 2 := add_lt_add hz hc
    _ ≤ 3 ^ m / 2 := by linarith only [h₃, hle, show 0 ≤ (3 : ℝ) ^ (m - 1) by positivity]

private theorem floorFlat_bounds_ae {u : Vec d → ℝ} (hu : Continuous u) (x : Vec d) (k : ℤ) :
    ∃ B : ℝ, ∀ᵐ z ∂volume.restrict (cube x k), |u z| ≤ B := by
  obtain ⟨B, hB⟩ := (cube_isDomain x k).2.1.isCompact_closure.exists_bound_of_continuousOn hu.continuousOn
  exact ⟨B, ((ae_restrict_mem (cube_isDomain x k).1.measurableSet).mono fun z hz ↦
    by simpa only [Real.norm_eq_abs] using hB z (subset_closure hz))⟩

private theorem floorFlat_ess_bounds_closed {u : Vec d → ℝ} (hu : Continuous u) (x : Vec d) (k : ℤ) :
    ∀ z ∈ closure (cube x k),
      essInf u (volume.restrict (cube x k)) ≤ u z ∧ u z ≤ essSup u (volume.restrict (cube x k)) := by
  obtain ⟨B, hB⟩ := floorFlat_bounds_ae hu x k
  let lo := essInf u (volume.restrict (cube x k))
  let hi := essSup u (volume.restrict (cube x k))
  have hl : ∀ᵐ z ∂volume.restrict (cube x k), lo ≤ u z :=
    ae_essInf_le ⟨-B, hB.mono fun _ h ↦ (abs_le.mp h).1⟩
  have hh : ∀ᵐ z ∂volume.restrict (cube x k), u z ≤ hi :=
    ae_le_essSup ⟨B, hB.mono fun _ h ↦ (abs_le.mp h).2⟩
  have hclosed : IsClosed (u ⁻¹' Icc lo hi) := isClosed_Icc.preimage hu
  refine fun z hz ↦ closure_minimal ?_ hclosed hz
  intro w hw
  by_contra hn
  have ho : IsOpen (cube x k ∩ (u ⁻¹' Icc lo hi)ᶜ) :=
    (cube_isDomain x k).1.inter hclosed.isOpen_compl
  have hzero : volume (cube x k ∩ (u ⁻¹' Icc lo hi)ᶜ) = 0 := by
    rw [inter_comm, ← Measure.restrict_apply' (cube_isDomain x k).1.measurableSet]
    exact ae_iff.mp (hl.and hh)
  exact (ho.measure_ne_zero volume ⟨w, hw, hn⟩) hzero

private theorem floorFlat_ae_neBot (x : Vec d) (k : ℤ) :
    NeBot (ae (volume.restrict (cube x k))) := by
  apply ae_neBot.mpr
  intro h
  have hx : x ∈ cube x k := by rw [mem_cube_iff_norm_sub_lt, sub_self, norm_zero]; positivity
  have hn := (cube_isDomain x k).1.measure_ne_zero volume ⟨x, hx⟩
  apply hn
  rw [← Measure.restrict_apply_univ, h, Measure.coe_zero, Pi.zero_apply]

private theorem floorFlat_osc_mono {u : Vec d → ℝ} (hu : Continuous u) (x : Vec d) :
    Monotone fun k : ℤ ↦ essSup u (volume.restrict (cube x k)) -
      essInf u (volume.restrict (cube x k)) := by
  intro k j hkj
  obtain ⟨B, hB⟩ := floorFlat_bounds_ae hu x j
  have := floorFlat_ae_neBot x k
  have hU := compare_cube_mono x hkj
  have h := ae_restrict_of_ae_restrict_of_subset hU hB
  have hs := essSup_mono_measure' (f := u) (Measure.restrict_mono hU le_rfl)
    (IsCoboundedUnder.of_frequently_ge ((h.mono fun _ hz ↦ (abs_le.mp hz).1).frequently))
    ⟨B, hB.mono fun _ hz ↦ (abs_le.mp hz).2⟩
  have hi := essInf_antitone_measure (f := u)
    (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hU le_rfl))
    ⟨-B, hB.mono fun _ hz ↦ (abs_le.mp hz).1⟩
    (IsCoboundedUnder.of_frequently_le ((h.mono fun _ hz ↦ (abs_le.mp hz).2).frequently))
  exact sub_le_sub hs hi

/-- Composition of the separating-layer inequalities for the Dirichlet solution,
up to the closure of the final cell. -/
theorem floorFlat_oscillation (M : ABKModel d) (m n : ℤ) (hnm : n ≤ m - 1)
    {y : Fin d → ℤ} (hy : y ∈ cellIndex d n (m - 2))
    (I : Finset ℤ) (hI : ∀ k ∈ I, n + 2 ≤ k ∧ k ≤ m - 1)
    (hsep : ∀ k ∈ I, ∀ l ∈ I, k ≠ l → (2 : ℤ) ≤ |k - l|)
    (ω : ℤ → ShellField d) (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1)
    {q : ℝ} (hq : 0 ≤ q)
    (hcontract : ∀ k ∈ I, ∀ u : H1Function (cube (latticePt n y) k),
      IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube (latticePt n y) k) u 0 →
      (∃ K : ℝ, ∀ᵐ z ∂volume.restrict (cube (latticePt n y) k), |u z| ≤ K) →
      essSup u.toFun (volume.restrict (cube (latticePt n y) (k - 2))) -
          essInf u.toFun (volume.restrict (cube (latticePt n y) (k - 2))) ≤
        q * (essSup u.toFun (volume.restrict (cube (latticePt n y) k)) -
          essInf u.toFun (volume.restrict (cube (latticePt n y) k)))) :
    ∀ z ∈ closure (cube (latticePt n y) n), ∀ z' ∈ closure (cube (latticePt n y) n),
      continuousSolution M m ξ ω z - continuousSolution M m ξ ω z' ≤
        q ^ I.card * (Real.sqrt d * (3 : ℝ) ^ m) := by
  let := neZero_of_model M
  let x := latticePt n y
  let f := continuousSolution M m ξ ω
  let F (k : ℤ) := essSup f (volume.restrict (cube x k)) - essInf f (volume.restrict (cube x k))
  obtain ⟨hcont, -, hae⟩ := Paths.isContinuousRep_continuousSolution M m ξ ω
  have houter := floorFlat_outer_cube hy
  have hlocal (k : ℤ) (hk : k ∈ I) : F (k - 2) ≤ q * F k := by
    have hsub := (compare_cube_mono x (hI k hk).2).trans houter
    have hex : ∃ u : H1Function (cube x k),
        IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube x k) u 0 ∧
        u.toFun =ᵐ[volume.restrict (cube x k)] f := by
      obtain ⟨u, hsol, hu⟩ := liholder_localSolution M.nu_pos m k x hsub ω ξ
      have heq := hu.trans (ae_restrict_of_ae_restrict_of_subset hsub hae.symm)
      have hp : ∃ v : H1Function (openCube x ((3 : ℝ) ^ k)),
          IsDivFormWeakSolutionOn (coeffField M.nu m ω) (openCube x ((3 : ℝ) ^ k)) v 0 ∧
          v.toFun =ᵐ[volume.restrict (cube x k)] f := ⟨u, hsol, heq⟩
      rwa [← ivcell_cube_eq_openCube x k] at hp
    obtain ⟨u, hsol, heq⟩ := hex
    have hb : ∃ K : ℝ, ∀ᵐ z ∂volume.restrict (cube x k), |u z| ≤ K := by
      obtain ⟨K, hK⟩ := floorFlat_bounds_ae hcont x k
      exact ⟨K, heq.mp (hK.mono fun z hz heqz ↦ heqz.symm ▸ hz)⟩
    have hinner := ae_restrict_of_ae_restrict_of_subset (compare_cube_mono x (by omega : k - 2 ≤ k)) heq
    have h := hcontract k hk u hsol hb
    change essSup u.toFun (volume.restrict (cube x (k - 2))) -
        essInf u.toFun (volume.restrict (cube x (k - 2))) ≤
      q * (essSup u.toFun (volume.restrict (cube x k)) - essInf u.toFun (volume.restrict (cube x k))) at h
    rw [essSup_congr_ae heq, essInf_congr_ae heq, essSup_congr_ae hinner, essInf_congr_ae hinner] at h
    exact h
  have hiter := floorFlat_iterate I hnm hI hsep (floorFlat_osc_mono hcont x) hq hlocal
  let B := Real.sqrt d / 2 * (3 : ℝ) ^ m
  have hb : ∀ᵐ z ∂volume.restrict (cube x (m - 1)), |f z| ≤ B := by
    filter_upwards [ae_restrict_mem (cube_isDomain x (m - 1)).1.measurableSet] with z hz
    simpa only [f, B, hξ, mul_one] using
      Process.ljmartA_abs_continuousSolution_le M m ξ ω (subset_closure (houter hz))
  have := floorFlat_ae_neBot x (m - 1)
  have hF : F (m - 1) ≤ Real.sqrt d * (3 : ℝ) ^ m := by
    have hu := essSup_le_of_ae_le (f := f) B (hb.mono fun _ h ↦ (abs_le.mp h).2)
      (IsCoboundedUnder.of_frequently_ge ((hb.mono fun _ h ↦ (abs_le.mp h).1).frequently))
    have hl := le_essInf_of_ae_le (f := f) (-B) (hb.mono fun _ h ↦ (abs_le.mp h).1)
      (IsCoboundedUnder.of_frequently_le ((hb.mono fun _ h ↦ (abs_le.mp h).2).frequently))
    change essSup f _ - essInf f _ ≤ _
    dsimp only [B] at hu hl
    linarith only [hu, hl]
  intro z hz z' hz'
  refine (sub_le_sub (floorFlat_ess_bounds_closed hcont x n z hz).2
    (floorFlat_ess_bounds_closed hcont x n z' hz').1).trans
    (hiter.trans (mul_le_mul_of_nonneg_left hF (pow_nonneg hq _)))

end LagrangianIntermittency
