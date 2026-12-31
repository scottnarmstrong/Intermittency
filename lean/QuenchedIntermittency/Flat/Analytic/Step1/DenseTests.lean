module

public import QuenchedIntermittency.Flat.Analytic.Step1.Defect
import IntermittentField.Second.Frac.Energy
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.Model.BlockLinear.Linearity
import AnomalousScaling.Model.Solution.Poincare
import AnomalousScaling.Prelim.Measurability.Stability
import IntermittentField.Inviscid.Selection.Osc

/-! # Dense tests for the essential-supremum defect -/

public section

open MeasureTheory Homogenization AnomalousScaling IntermittentField DivergenceFormProcess.Form
open scoped ENNReal

namespace QuenchedIntermittency.Flat

variable {d : ℕ} [NeZero d]

private theorem qiflatE_continuous_value (a : CoeffField d)
    (ha : IsUniformlyElliptic (cube (0 : Vec d) 0) a) :
    Continuous (fun g : Fin d → qiLittleHolder d ↦ ZeroTraceSobolev.toL2
      (solutionZeroTrace (cube 0 0) (cube_isDomain 0 0) a ha 0 (l2OnUnitCube (qiflatS1_field g)))) := by
  let D := cube (0 : Vec d) 0
  let hD := cube_isDomain (0 : Vec d) 0
  let F (g : Fin d → qiLittleHolder d) := l2OnUnitCube (qiflatS1_field g)
  let W g := solutionZeroTrace D hD a ha (0 : Vec d) (F g)
  have hlin (c : ℝ) (g h : Fin d → qiLittleHolder d) : W (c • g + h) = c • W g + W h := by
    simpa only [W, F, qiflatS1_l2_add_smul, smul_zero, add_zero] using
      Model.solutionZeroTrace_smul_add hD ha c (0 : Vec d) 0 (F g) (F h)
  have hzero : W 0 = 0 := by
    have hh := hlin 1 0 0
    simpa only [one_smul, add_zero, right_eq_add] using hh
  let A : (Fin d → qiLittleHolder d) →ₗ[ℝ] ScalarL2 D :=
    { toFun := fun g ↦ ZeroTraceSobolev.toL2 (W g)
      map_add' := fun g h ↦ by
        simpa only [one_smul, map_add] using congrArg ZeroTraceSobolev.toL2 (hlin 1 g h)
      map_smul' := fun c g ↦ by
        simpa only [add_zero, hzero, map_smul, RingHom.id_apply] using
          congrArg ZeroTraceSobolev.toL2 (hlin c g 0) }
  obtain ⟨P, hP, hp⟩ := Model.exists_poincare_zeroTraceSobolev (d := d) hD.1 hD.2.1
  obtain ⟨lam, hlam, hell⟩ := ha.2
  let T := vectorL2ToHilbertVectorL2 (U := D)
  refine (A.mkContinuous (P * ‖T‖ / lam) fun g ↦ ?_).continuous
  have hF : ‖F g‖ ≤ ‖g‖ := by
    have hb := Lp.norm_le_of_ae_bound (f := F g) (norm_nonneg g) ?_
    · have hμ : measureUnivNNReal (volumeMeasureOn D) = 1 := by
        simp [measureUnivNNReal, volumeMeasureOn, D, IntermittentField.sofrac_volume_cube]
      change ‖F g‖ ≤ (measureUnivNNReal (volumeMeasureOn D) : ℝ) ^
        (2 : ℝ≥0∞).toReal⁻¹ * ‖g‖ at hb
      simpa only [hμ, NNReal.coe_one, Real.one_rpow, one_mul] using hb
    · rw [show F g = (qiflatS1_memLp g).toLp _ from sodir_l2OnUnitCube_eq (qiflatS1_memLp g)]
      filter_upwards [(qiflatS1_memLp g).coeFn_toLp] with x hx
      rw [hx, pi_norm_le_iff_of_nonneg (norm_nonneg g)]
      exact fun i ↦ by simpa only [Real.norm_eq_abs] using qiflatS1_abs_field_le g x i
  have hw := (eq_solution_iff D hD a ha 0 (F g) (W g)).1 rfl
  have he := norm_gradient_le_of_weakSolution ha hlam hell
    (F := T (F g)) (by simpa only [T, hilbertVectorL2ToVectorL2_vectorL2ToHilbertVectorL2] using hw)
  calc ‖A g‖ ≤ P * ‖ZeroTraceSobolev.gradient (W g)‖ := hp _
    _ ≤ P * (‖T (F g)‖ / lam) := mul_le_mul_of_nonneg_left he hP
    _ ≤ P * ((‖T‖ * ‖g‖) / lam) := by
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right ((T.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hF (norm_nonneg T))) hlam.le) hP
    _ = _ := by ring

/-- The defect computed on a dense subset of the unit seminorm ball equals the full-ball defect. -/
theorem qiflatS1_E_eq_ball_of_dense {S : Set (Fin d → qiLittleHolder d)}
    (hS : S ⊆ qiflatS1_ball d) (hclose : qiflatS1_ball d ⊆ closure S) (s : ℝ) (hs : 0 < s)
    (a : CoeffField d) (ha : IsUniformlyElliptic (cube (0 : Vec d) 0) a) :
    qiflatS1_E S s hs a ha = qiflatS1_E (qiflatS1_ball d) s hs a ha := by
  let D := cube (0 : Vec d) 0
  let hD := cube_isDomain (0 : Vec d) 0
  let b : CoeffField d := fun _ ↦ s • (1 : Mat d)
  let hb : IsUniformlyElliptic D b := const_isUniformlyElliptic hs D
  let V (a : CoeffField d) (ha : IsUniformlyElliptic D a) (g : Fin d → qiLittleHolder d) :=
    ZeroTraceSobolev.toL2 (solutionZeroTrace D hD a ha 0 (l2OnUnitCube (qiflatS1_field g)))
  let z (g : Fin d → qiLittleHolder d) := V a ha g - V b hb g
  let μ := volume.restrict D
  have hc : Continuous z := (qiflatE_continuous_value a ha).sub (qiflatE_continuous_value b hb)
  have hz (g : Fin d → qiLittleHolder d) :
      eLpNorm (z g) ⊤ μ = eLpNorm (fun x ↦ qiflatS1_sol a ha g x - qiflatS1_lap s hs g x) ⊤ μ := by
    apply eLpNorm_congr_ae
    filter_upwards [Lp.coeFn_sub (V a ha g) (V b hb g)] with x hx
    simpa only [qiflatS1_lap, qiflatS1_sol, TwoLevel.solutionFun, vecDot_zero_left, zero_add,
      Pi.sub_apply, z, V, b, hb] using hx
  let B (T : Set (Fin d → qiLittleHolder d)) := ⨆ g ∈ T, eLpNorm (z g) ⊤ μ
  have hB (T : Set (Fin d → qiLittleHolder d)) : qiflatS1_E T s hs a ha = ENNReal.ofReal s * B T := by
    change (⨆ g ∈ T, ENNReal.ofReal s * eLpNorm (fun x ↦
      qiflatS1_sol a ha g x - qiflatS1_lap s hs g x) ⊤ μ) = _
    simp only [B, ENNReal.mul_iSup, hz]
  rw [hB, hB]
  apply congrArg (ENNReal.ofReal s * ·)
  apply le_antisymm
  · exact iSup₂_le fun g hg ↦ le_iSup₂_of_le g (hS hg) le_rfl
  · refine iSup₂_le fun g hg ↦ ?_
    have hclosed : IsClosed {g | eLpNorm (z g) ⊤ μ ≤ B S} :=
      (ivselA_isClosed_linf μ (B S)).preimage hc
    have hsub : S ⊆ {g | eLpNorm (z g) ⊤ μ ≤ B S} := fun x hx ↦
      le_iSup₂ (f := fun g (_ : g ∈ S) ↦ eLpNorm (z g) ⊤ μ) x hx
    exact closure_minimal hsub hclosed (hclose hg)

end QuenchedIntermittency.Flat
