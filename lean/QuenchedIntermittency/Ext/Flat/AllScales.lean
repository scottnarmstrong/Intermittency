module

public import QuenchedIntermittency.Flat.NoFlat.Open
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import SpontaneousStochasticity.Frozen.Defs.MemLocalSobolev
public import Mathlib.MeasureTheory.Measure.Support
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Frozen.exists_isEnergyMeasure
import IntermittentField.Frozen.inviscidSolution_scaling
import IntermittentField.Frozen.inviscidSolution_sobolev
import IntermittentField.Frozen.isEnergyMeasure_properties
import IntermittentField.Inviscid.Cells.Struct
import IntermittentField.Inviscid.MeasureProps.Pos.Extend
import IntermittentField.Inviscid.MeasureProps.Pos.Basic
import IntermittentField.Inviscid.MeasureProps.Props.Psd
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Connected.LocallyPathConnected

/-! # Nonconstancy, critical regularity and restricted energy support at every scale

The unit-cube result is transported by dilation. Connected components of open sets
give the local Sobolev obstruction and positive scalar energy. The support statement
uses the positive scalar measure of the restricted vector measure.
-/

public section

open MeasureTheory Filter Set Topology TopologicalSpace Homogenization
open AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Pointwise

namespace QuenchedIntermittency.Flat

/-- Under (AN) or a positive Gaussian component, all nonzero directions satisfy
Theorem 3.7(a)–(c) on one event for all outer scales and all central-ninth open sets. -/
theorem qinoflat_ae_all_scales_energy_support (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        (HasPropertyAN M ∨ ∃ cG : ℝ, 0 < cG ∧ HasGaussianComponent M γ cG) →
      (∀ m : ℤ, ∃ μ, IsEnergyMeasure M m μ) ∧
      ∀ μ : ℤ → (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d),
        (∀ m, IsEnergyMeasure M m (μ m)) →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (m : ℤ) (ξ : Vec d), ξ ≠ 0 →
        (∃ η : Measure (Vec d), IsFiniteMeasure η ∧
          (∀ E : Set (Vec d), MeasurableSet E →
            η.real E = vecDot ξ (matVecMul (μ m ω (E ∩ cube 0 (m - 2))) ξ)) ∧
          η.support = closure (cube 0 (m - 2))) ∧
        ∀ V : Opens (Vec d), (V : Set (Vec d)).Nonempty → (V : Set (Vec d)) ⊆ cube 0 (m - 2) →
          (¬ ∃ a : ℝ, ∀ x ∈ (V : Set (Vec d)), inviscidSolution m ξ ω x = a) ∧
          ¬ SpontaneousStochasticity.MemLocalSobolev (1 - γ / 2) V (inviscidSolution m ξ ω) ∧
          0 < vecDot ξ (matVecMul (μ m ω V) ξ) ∧ (μ m ω V).PosDef := by
  obtain ⟨γN, hγN, HN⟩ := qinoflat_ae_unit_open_of_an_or_gaussian d hd cstar hc
  obtain ⟨γS, hγS, HS⟩ := inviscidSolution_scaling d hd cstar hc
  obtain ⟨γH, hγH, HH⟩ := inviscidSolution_sobolev d hd cstar hc
  obtain ⟨_, γP, _, hγP, HP⟩ := isEnergyMeasure_properties d hd cstar hc
  obtain ⟨γE, hγE, HE⟩ := exists_isEnergyMeasure d hd cstar hc
  refine ⟨min γN (min γS (min γH (min γP γE))),
    lt_min hγN (lt_min hγS (lt_min hγH (lt_min hγP hγE))), ?_⟩
  intro γ hγ hsmall M hM hrot hlaw
  simp only [le_min_iff] at hsmall
  obtain ⟨hex, henergy⟩ := HE γ hγ hsmall.2.2.2.2 M hM hrot
  refine ⟨hex, fun μ hμ ↦ ?_⟩
  obtain ⟨hpres, hscale⟩ := HS γ hγ hsmall.2.1 M hM hrot
  obtain ⟨hPSD, _, hpositive, _, _⟩ := HP γ hγ hsmall.2.2.2.1 M hM hrot (μ 0) (hμ 0)
  have he := ae_all_iff.2 fun m ↦ henergy (μ 0) (hμ 0) m (μ m) (hμ m)
  have hu := ae_all_iff.2 fun m ↦ (hpres m).quasiMeasurePreserving.ae
    ((HN γ hγ hsmall.1 M hM hrot hlaw).and (hPSD.and hpositive))
  filter_upwards [hscale, HH γ hγ hsmall.2.2.1 M hM hrot, he, hu] with ω hs hh heω huω
  intro m ξ hξ
  let D := cube (0 : Vec d) 0
  let A := cube (0 : Vec d) (m - 2)
  let a := (3 : ℝ) ^ m
  have ha : 0 < a := zpow_pos (by norm_num) _
  let e : Vec d ≃ₜ Vec d := Homeomorph.smulOfNeZero a ha.ne'
  let ω₀ := SpontaneousStochasticity.Shell.dilate γ m ω
  have hA : IsOpen A := (cube_isDomain 0 (m - 2)).1
  have hsD : a • D = cube (0 : Vec d) m := by
    simpa only [smul_zero, zero_add] using ivcells_smul_cube (0 : Vec d) 0 m
  have hpre : e ⁻¹' A ⊆ D := by
    intro x hx
    have hx' : a • x ∈ a • D := hsD ▸ cube_sub_two_subset (0 : Vec d) m hx
    rwa [Set.mem_smul_set_iff_inv_smul_mem₀ ha.ne', inv_smul_smul₀ ha.ne'] at hx'
  obtain ⟨hnc, hpsd, hp⟩ := huω m
  have hncV (V : Set (Vec d)) (hV : IsOpen V) (hne : V.Nonempty) (hVA : V ⊆ A)
      {v : Vec d} (hv : v ≠ 0) : ¬ ∃ b : ℝ, ∀ x ∈ V, inviscidSolution m v ω x = b := by
    rintro ⟨b, hb⟩
    refine hnc v hv (e ⁻¹' V) (hV.preimage e.continuous)
      (hne.preimage e.surjective) ((preimage_mono hVA).trans hpre) ⟨a⁻¹ * b, ?_⟩
    intro y hy
    have h := hs 0 m v y (subset_closure (hpre (hVA hy)))
    have hb' : inviscidSolution m v ω (a • y) = b := hb (e y) hy
    rw [zero_add, hb'] at h
    exact h.symm
  have hE (V : Set (Vec d)) (hVmeas : MeasurableSet V) (hVA : V ⊆ A) :
      μ m ω V = (3 : ℝ) ^ ((d : ℤ) * m) • μ 0 ω₀ (e ⁻¹' V) := by
    have heV : a • (e ⁻¹' V) = V := e.toEquiv.image_preimage V
    exact (congrArg (μ m ω) heV.symm).trans
      (heω m (e ⁻¹' V) (hVmeas.preimage e.continuous.measurable)
        (((preimage_mono hVA).trans hpre).trans subset_closure))
  have hs0 : 0 < (3 : ℝ) ^ ((d : ℤ) * m) := zpow_pos (by norm_num) _
  have hpsdV (V : Set (Vec d)) (hV : MeasurableSet V) (hVA : V ⊆ A) :
      (μ m ω V).PosSemidef := by
    rw [hE V hV hVA]
    exact (hpsd _ (hV.preimage e.continuous.measurable)).smul hs0.le
  have hposV (V : Set (Vec d)) (hV : IsOpen V) (hne : V.Nonempty) (hVA : V ⊆ A)
      (v : Vec d) (hv : v ≠ 0) : 0 < vecDot v (matVecMul (μ m ω V) v) := by
    let U := e ⁻¹' V
    have hU := hV.preimage e.continuous
    have hUD : U ⊆ D := (preimage_mono hVA).trans hpre
    obtain ⟨x, hx⟩ := hne.preimage e.surjective
    let W := connectedComponentIn U x
    have hW : IsOpen W := hU.connectedComponentIn
    have hWU : W ⊆ U := connectedComponentIn_subset U x
    have hnW : W.Nonempty := ⟨x, mem_connectedComponentIn hx⟩
    have hpos := hp W hW (isConnected_connectedComponentIn_iff.2 hx) (hWU.trans hUD) v
      (hnc v hv W hW hnW (hWU.trans hUD))
    obtain ⟨ρ, hρ, hreal, _⟩ := ivpos_quad_measure hpsd ((hμ 0).1 ω₀) v
    let : IsFiniteMeasure ρ := hρ
    rw [hE V hV.measurableSet hVA, smul_matVecMul, vecDot_smul_right, ← hreal U hU.measurableSet]
    rw [← hreal W hW.measurableSet] at hpos
    exact mul_pos hs0 (hpos.trans_le (measureReal_mono hWU))
  let s : SignedMeasure (Vec d) :=
    ((μ m ω).restrict A).mapRange (ivprop_quad ξ).toAddMonoidHom (ivprop_quad ξ).continuous
  have hread (E : Set (Vec d)) (hE : MeasurableSet E) :
      s E = vecDot ξ (matVecMul (μ m ω (E ∩ A)) ξ) := by
    calc
      s E = ivprop_quad ξ ((μ m ω).restrict A E) :=
        VectorMeasure.mapRange_apply ((μ m ω).restrict A) (ivprop_quad ξ).continuous
      _ = _ := by
        rw [VectorMeasure.restrict_apply (μ m ω) hA.measurableSet hE]
        rfl
  obtain ⟨η, hη, hηreal, _⟩ := ivpos_exists_measure s fun E hEm ↦ by
    rw [hread E hEm]
    exact (hpsdV (E ∩ A) (hEm.inter hA.measurableSet) inter_subset_right).dotProduct_mulVec_nonneg ξ
  let : IsFiniteMeasure η := hη
  have hηread (E : Set (Vec d)) (hE : MeasurableSet E) :
      η.real E = vecDot ξ (matVecMul (μ m ω (E ∩ A)) ξ) := (hηreal E hE).trans (hread E hE)
  have hsupport : η.support = closure A := by
    apply subset_antisymm
    · apply Measure.support_subset_of_isClosed isClosed_closure
      rw [mem_ae_iff, ← measureReal_eq_zero_iff, hηread _ isClosed_closure.isOpen_compl.measurableSet,
        show (closure A)ᶜ ∩ A = ∅ from disjoint_iff_inter_eq_empty.mp subset_closure.disjoint_compl_left,
        VectorMeasure.empty]
      change vecDot ξ (Matrix.mulVec (0 : Mat d) ξ) = 0
      rw [Matrix.zero_mulVec, vecDot_zero_right]
    · apply closure_minimal _ Measure.isClosed_support
      intro x hx
      rw [Measure.support_eq_forall_isOpen]
      intro V hxV hV
      have h := hposV (V ∩ A) (hV.inter hA) ⟨x, hxV, hx⟩ inter_subset_right ξ hξ
      have hreal := hηread V hV.measurableSet
      exact pos_iff_ne_zero.2 fun hz ↦ h.ne' (hreal.symm.trans ((measureReal_eq_zero_iff (by finiteness)).2 hz))
  refine ⟨⟨η, hη, hηread, hsupport⟩, ?_⟩
  intro V hVne hVA
  refine ⟨hncV V V.isOpen hVne hVA hξ, ?_, hposV V V.isOpen hVne hVA ξ hξ, ?_⟩
  · intro hsob
    obtain ⟨x, hx⟩ := hVne
    let W : Opens (Vec d) := ⟨connectedComponentIn V x, V.isOpen.connectedComponentIn⟩
    have hWV : (W : Set (Vec d)) ⊆ V := connectedComponentIn_subset V x
    exact (hh m ξ).2 W (hWV.trans (hVA.trans (cube_sub_two_subset 0 m)))
      (isConnected_connectedComponentIn_iff.2 hx)
      (hncV W W.isOpen ⟨x, mem_connectedComponentIn hx⟩ (hWV.trans hVA) hξ)
      (fun ζ ↦ hsob ⟨ζ, ζ.contDiff, ζ.hasCompactSupport, ζ.tsupport_subset.trans hWV⟩)
  · refine Matrix.posDef_iff_dotProduct_mulVec.2 ⟨(hpsdV V V.isOpen.measurableSet hVA).isHermitian, ?_⟩
    intro v hv
    simpa only [star_trivial, vecDot, matVecMul, dotProduct, Matrix.mulVec] using
      hposV V V.isOpen hVne hVA v hv

end QuenchedIntermittency.Flat
