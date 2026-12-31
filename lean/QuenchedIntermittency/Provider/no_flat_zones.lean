module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidSolution
public import SpontaneousStochasticity.Frozen.Defs.MemLocalSobolev
public import QuenchedIntermittency.Frozen.Defs.HasPropertyAN

import QuenchedIntermittency.Flat.NoFlat.Open
import IntermittentField.Frozen.inviscidSolution_scaling
import IntermittentField.Frozen.inviscidSolution_sobolev
import IntermittentField.Frozen.exists_isEnergyMeasure
import IntermittentField.Frozen.isEnergyMeasure_properties
import IntermittentField.Inviscid.Cells.Struct
import IntermittentField.Inviscid.MeasureProps.Pos.Extend
import AnomalousScaling.Model.Core.Facts

/-! Proof of `QuenchedIntermittency.no_flat_zones` (Theorem 3.7(a)–(c)). -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open Set Metric TopologicalSpace
open scoped Pointwise Distributions

namespace QuenchedIntermittency.Provider

noncomputable section

variable {d : ℕ}

private theorem qinoflat_ball_inside {V : Set (Vec d)} (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ B : TopologicalSpace.Opens (Vec d), (B : Set (Vec d)).Nonempty ∧
      IsConnected (B : Set (Vec d)) ∧ (B : Set (Vec d)) ⊆ V := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hV x hx
  have hn : (ball x r).Nonempty := nonempty_ball.2 hr
  exact ⟨⟨ball x r, isOpen_ball⟩, hn, ⟨hn, (convex_ball x r).isPreconnected⟩, hsub⟩

private theorem qinoflat_quad_pos_of_sub {v : VectorMeasure (Vec d) (Mat d)}
    (hPSD : ∀ E, MeasurableSet E → (v E).PosSemidef)
    (hsupp : ∀ E, MeasurableSet E → v E = v (E ∩ closure (cube (0 : Vec d) 0)))
    {B V : Set (Vec d)} (hB : MeasurableSet B) (hV : MeasurableSet V) (hBV : B ⊆ V)
    (ξ : Vec d) (hpos : 0 < vecDot ξ (matVecMul (v B) ξ)) :
    0 < vecDot ξ (matVecMul (v V) ξ) := by
  obtain ⟨ρ, hρ, hreal, _⟩ := ivpos_quad_measure hPSD hsupp ξ
  rw [← hreal B hB] at hpos
  rw [← hreal V hV]
  exact hpos.trans_le (measureReal_mono hBV)

/-- Theorem 3.7 (no flat zones, `01-statements.tex:186–194`), parts (a)–(c) with the "in particular" of (c)
(`M_{γ,m}(V)` positive definite; the support clause is equivalent to (c) for all open `V`). `M_{γ,m}` is an energy
measure of the law at the outer scale `m` (*The intermittent field*'s `IsEnergyMeasure M m`, `01-statements.tex:83`).
The last sentence (`T_{A_*}ξ ∉ H^{−γ/2}`) is not part of this statement; it is the separate theorem
`centralNinthLimit_not_mem`. -/
theorem no_flat_zones (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → HasPropertyAN M →
      ∀ μ : ℤ → (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d),
        (∀ m, IsEnergyMeasure M m (μ m)) →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (m : ℤ) (ξ : Vec d), Book.Ch02.vecNorm ξ = 1 →
        ∀ V : TopologicalSpace.Opens (Vec d), (V : Set (Vec d)).Nonempty →
          (V : Set (Vec d)) ⊆ cube 0 (m - 2) →
          (¬ ∃ a : ℝ, ∀ x ∈ (V : Set (Vec d)), inviscidSolution m ξ ω x = a) ∧
          ¬ SpontaneousStochasticity.MemLocalSobolev (1 - γ / 2) V (inviscidSolution m ξ ω) ∧
          0 < vecDot ξ (matVecMul (μ m ω V) ξ) ∧ (μ m ω V).PosDef := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨γN, hγN, HN⟩ := Flat.qinoflat_ae_unit_open d hd cstar hcstar
  obtain ⟨γS, hγS, HS⟩ := inviscidSolution_scaling d hd cstar hcstar
  obtain ⟨γH, hγH, HH⟩ := inviscidSolution_sobolev d hd cstar hcstar
  obtain ⟨_, γP, _, hγP, HP⟩ := isEnergyMeasure_properties d hd cstar hcstar
  obtain ⟨γE, hγE, HE⟩ := exists_isEnergyMeasure d hd cstar hcstar
  refine ⟨min γN (min γS (min γH (min γP γE))),
    lt_min hγN (lt_min hγS (lt_min hγH (lt_min hγP hγE))), ?_⟩
  intro γ hγ hsmall M hM hrot hAN μ hμ
  have h₁ : γ ≤ min γS (min γH (min γP γE)) := hsmall.trans (min_le_right _ _)
  have h₂ : γ ≤ min γH (min γP γE) := h₁.trans (min_le_right _ _)
  have h₃ : γ ≤ min γP γE := h₂.trans (min_le_right _ _)
  obtain ⟨hpres, hscale⟩ := HS γ hγ (h₁.trans (min_le_left _ _)) M hM hrot
  have hH := HH γ hγ (h₂.trans (min_le_left _ _)) M hM hrot
  have hN := HN γ hγ (hsmall.trans (min_le_left _ _)) M hM hrot hAN
  obtain ⟨hPSD, _, hP, _, _⟩ := HP γ hγ (h₃.trans (min_le_left _ _)) M hM hrot (μ 0) (hμ 0)
  have hE := (HE γ hγ (h₃.trans (min_le_right _ _)) M hM hrot).2 (μ 0) (hμ 0)
  have hAE := ae_all_iff.2 fun m : ℤ ↦
    (hpres m).quasiMeasurePreserving.ae (hN.and (hPSD.and hP))
  have hEA := ae_all_iff.2 fun m : ℤ ↦ hE m (μ m) (hμ m)
  filter_upwards [hscale, hH, hAE, hEA] with ω hs hh ha he
  intro m ξ hξ V hVnon hVD
  let a := (3 : ℝ) ^ m
  have ha0 : 0 < a := zpow_pos (by norm_num) _
  let E := (fun x : Vec d ↦ a • x) ⁻¹' (V : Set (Vec d))
  have hEo : IsOpen E := V.isOpen.preimage (continuous_const_smul a)
  have hEV : a • E = (V : Set (Vec d)) := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ ha0.ne']
    change a • (a⁻¹ • x) ∈ (V : Set (Vec d)) ↔ x ∈ (V : Set (Vec d))
    rw [smul_inv_smul₀ ha0.ne']
  have hEn : E.Nonempty := by
    obtain ⟨x, hx⟩ := hVnon
    refine ⟨a⁻¹ • x, ?_⟩
    change a • (a⁻¹ • x) ∈ (V : Set (Vec d))
    rwa [smul_inv_smul₀ ha0.ne']
  have hED : E ⊆ cube (0 : Vec d) 0 := by
    intro x hx
    have hu := cube_sub_two_subset (0 : Vec d) m (hVD hx)
    have hcube : a • cube (0 : Vec d) 0 = cube 0 m := by
      simpa only [smul_zero, zero_add] using ivcells_smul_cube (0 : Vec d) 0 m
    rw [← hcube, Set.mem_smul_set_iff_inv_smul_mem₀ ha0.ne', inv_smul_smul₀ ha0.ne'] at hu
    exact hu
  let ω' := SpontaneousStochasticity.Shell.dilate γ m ω
  obtain ⟨hnc, hpsd, hpositive⟩ := ha m
  have hξ0 : ξ ≠ 0 := by
    rintro rfl
    simp [Book.Ch02.vecNorm] at hξ
  have hncV (W : TopologicalSpace.Opens (Vec d)) (hWV : (W : Set (Vec d)) ⊆ V)
      (hWne : (W : Set (Vec d)).Nonempty) :
      ¬ ∃ b : ℝ, ∀ x ∈ (W : Set (Vec d)), inviscidSolution m ξ ω x = b := by
    let W' := (fun x : Vec d ↦ a • x) ⁻¹' (W : Set (Vec d))
    have hWo : IsOpen W' := W.isOpen.preimage (continuous_const_smul a)
    have hW'E : W' ⊆ E := preimage_mono hWV
    have hW'n : W'.Nonempty := by
      obtain ⟨x, hx⟩ := hWne
      refine ⟨a⁻¹ • x, ?_⟩
      change a • (a⁻¹ • x) ∈ (W : Set (Vec d))
      rwa [smul_inv_smul₀ ha0.ne']
    rintro ⟨b, hb⟩
    refine hnc ξ hξ0 W' hWo hW'n (hW'E.trans hED) ⟨a⁻¹ * b, fun x hx ↦ ?_⟩
    have hsc := hs 0 m ξ x (subset_closure (hED (hW'E hx)))
    rw [zero_add, hb _ hx] at hsc
    exact hsc.symm
  obtain ⟨W, hWne, hWcon, hWV⟩ := qinoflat_ball_inside V.isOpen hVnon
  have hnoSob : ¬ SpontaneousStochasticity.MemLocalSobolev (1 - γ / 2) V (inviscidSolution m ξ ω) := by
    intro hSob
    refine (hh m ξ).2 W (hWV.trans (hVD.trans (cube_sub_two_subset 0 m))) hWcon
      (hncV W hWV hWne) ?_
    intro zeta
    exact hSob ⟨zeta, zeta.contDiff, zeta.hasCompactSupport, zeta.tsupport_subset.trans hWV⟩
  obtain ⟨B, hBn, hBc, hBE⟩ := qinoflat_ball_inside hEo hEn
  have hpos (e : Vec d) (he0 : e ≠ 0) : 0 < vecDot e (matVecMul (μ 0 ω' E) e) :=
    qinoflat_quad_pos_of_sub hpsd ((hμ 0).1 ω') B.isOpen.measurableSet hEo.measurableSet hBE e
      (hpositive B B.isOpen hBc (hBE.trans hED) e (hnc e he0 B B.isOpen hBn (hBE.trans hED)))
  have hμV := he m E hEo.measurableSet (hED.trans subset_closure)
  rw [hEV] at hμV
  let s := (3 : ℝ) ^ ((d : ℤ) * m)
  have hs0 : 0 < s := zpow_pos (by norm_num) _
  have hposV (e : Vec d) (he0 : e ≠ 0) : 0 < vecDot e (matVecMul (μ m ω V) e) := by
    rw [hμV, smul_matVecMul, vecDot_smul_right]
    exact mul_pos hs0 (hpos e he0)
  refine ⟨hncV V Subset.rfl hVnon, hnoSob, hposV ξ hξ0, Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, ?_⟩⟩
  · rw [hμV]
    exact (hpsd E hEo.measurableSet).isHermitian.smul (by simp [IsSelfAdjoint])
  · intro e he0
    simpa only [star_trivial, vecDot, matVecMul, dotProduct, Matrix.mulVec] using hposV e he0

end

end QuenchedIntermittency.Provider
