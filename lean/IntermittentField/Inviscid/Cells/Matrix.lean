module

public import IntermittentField.Inviscid.Cells.Face
public import IntermittentField.Inviscid.Limit.Linear
public import IntermittentField.Frozen.Defs.cubeMatrix
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.TwoLevel.Defs.Box

/-!
# The cell matrix in face form

For `Q = c + □_n ⊆ □_m`, the matrix `𝔹_Q^{(m,ν)}` of `cubeMatrix` has entries
`(i, k) ↦ 3^{-n} ⨍_Q (v_k(x_i = c_i + 3^n/2) - v_k(x_i = c_i - 3^n/2)) dx` for every continuous representative `v_k`
of `u^ν_m[e_k]` equal to `ℓ` off `□_m`: the divergence theorem on `Q` for `u ∈ H¹(Q) ∩ C(Q̄)` (07:116,
`(e.inv.faces)`), from `ivcells_face`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 DivergenceFormProcess.Form
open scoped Pointwise

namespace IntermittentField

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
theorem ivcells_vecDot_update (ξ x : Vec d) (i : Fin d) (s : ℝ) :
    vecDot ξ (Function.update x i s) = vecDot ξ x + ξ i * (s - x i) := by
  have : Function.update x i s = x + (s - x i) • (Pi.single i 1 : Vec d) := by
    ext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  rw [this, vecDot_add_right, vecDot_smul_right]
  have : vecDot ξ (Pi.single i 1 : Vec d) = ξ i := vecDot_basisVec_right ξ i
  rw [this]
  ring

theorem ivcells_cubeMatrix_entry {m : ℤ} {ν : {v : ℝ // 0 < v}} {ω : ℤ → ShellField d} {c : Vec d} {n : ℤ}
    (hQ : cube c n ⊆ cube 0 m) (i k : Fin d) {v : Vec d → ℝ} (hvc : Continuous v)
    (hv0 : ∀ x ∉ cube (0 : Vec d) m, v x = vecDot (Pi.single k 1 : Vec d) x)
    (hva : v =ᵐ[volume.restrict (cube 0 m)] ivlim_sol m (Pi.single k 1) ω ν) :
    cubeMatrix ν.2 m 0 (cube c n) ω i k = ((3 : ℝ) ^ n)⁻¹ * volumeAverage (cube c n) fun x ↦
      v (Function.update x i (c i + (3 : ℝ) ^ n / 2)) - v (Function.update x i (c i - (3 : ℝ) ^ n / 2)) := by
  set ξ : Vec d := Pi.single k 1 with hξ
  have hD := cube_isDomain (0 : Vec d) m
  have hU := isOpenBoundedConvexDomain_cube_zero (d := d) m
  have ha := coeffField_isUniformlyElliptic ν.2 m ω hD.2.1
  obtain ⟨u, hu1, hu2⟩ := ZeroTraceSobolev.exists_h10Function hU
    (solutionZeroTrace (cube 0 m) hD (coeffField ν.1 m ω) ha ξ 0)
  have h3 : (0 : ℝ) < (3 : ℝ) ^ n := zpow_pos (by norm_num) n
  have hvd : Continuous fun x : Vec d ↦ vecDot ξ x := by unfold vecDot; fun_prop
  -- the representative of the `H¹₀` part
  have hwu : (fun x ↦ v x - vecDot ξ x) =ᵐ[volume.restrict (cube 0 m)] u.toFun := by
    have h1 : ⇑(ZeroTraceSobolev.toL2 (solutionZeroTrace (cube 0 m) hD (coeffField ν.1 m ω) ha ξ 0)) =ᵐ[
        volume.restrict (cube 0 m)] u.toFun := by
      rw [← hu1]
      exact u.toH1Function.coeFn_toScalarL2
    filter_upwards [hva, h1] with x hx hx'
    rw [hx]
    change vecDot ξ x + _ - vecDot ξ x = _
    rw [hx']; ring
  have hgr : ∀ᵐ x ∂volume.restrict (cube 0 m),
      solutionGrad (cube 0 m) hD (coeffField ν.1 m ω) ha ξ 0 x i = ξ i + u.grad x i := by
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient
      (solutionZeroTrace (cube 0 m) hD (coeffField ν.1 m ω) ha ξ 0)),
      u.toH1Function.coeFn_gradToHilbertVectorL2] with x hx hx'
    change ξ i + hilbertVectorL2ToVectorL2 _ x i = _
    rw [hx, ← hu2, hx']
    rw [HilbertVec.toVec_ofVec]
    rfl
  set a : Vec d := fun j ↦ c j - (3 : ℝ) ^ n / 2 with ha_def
  set b : Vec d := fun j ↦ c j + (3 : ℝ) ^ n / 2 with hb_def
  have hbox : cube c n = Set.pi univ fun j ↦ Ioo (a j) (b j) := TwoLevel.chain_cube_eq_pi c n
  have hface := ivcells_face hD.1 hD.2.1 u (w := fun x ↦ v x - vecDot ξ x) (hvc.sub hvd)
    (fun x hx ↦ by rw [hv0 x hx, sub_self]) hwu (a := a) (b := b)
    (fun j ↦ by simp only [ha_def, hb_def]; linarith) (hbox ▸ hQ) i
  rw [← hbox] at hface
  have hQd := cube_isDomain c n
  have hQm : MeasurableSet (cube c n) := hQd.1.measurableSet
  have hQb : Bornology.IsBounded (cube c n) := hQd.2.1
  have hfinQ : IsFiniteMeasure (volume.restrict (cube c n)) :=
    isFiniteMeasure_restrict.2 hQb.measure_lt_top.ne
  have hA : 0 < (volume (cube c n)).toReal :=
    ENNReal.toReal_pos (hQd.1.measure_pos volume hQd.2.2).ne' hQb.measure_lt_top.ne
  set A := (volume (cube c n)).toReal with hAdef
  have hfin : IsFiniteMeasure (volume.restrict (cube 0 m)) :=
    isFiniteMeasure_restrict.2 hD.2.1.measure_lt_top.ne
  have hgi : IntegrableOn (fun x ↦ u.grad x i) (cube c n) :=
    ((u.gradMemL2 i).integrable (by norm_num)).mono_measure (Measure.restrict_mono hQ le_rfl)
  have hFc : Continuous fun x : Vec d ↦
      v (Function.update x i (b i)) - v (Function.update x i (a i)) :=
    (hvc.comp (continuous_id.update i continuous_const)).sub (hvc.comp (continuous_id.update i continuous_const))
  have hFi : IntegrableOn (fun x : Vec d ↦
      v (Function.update x i (b i)) - v (Function.update x i (a i))) (cube c n) :=
    (hFc.continuousOn.integrableOn_compact hQb.isCompact_closure).mono_set subset_closure
  have hbi : b i - a i = (3 : ℝ) ^ n := by simp only [ha_def, hb_def]; ring
  have hF : ∫ x in cube c n, ((v (Function.update x i (b i)) - vecDot ξ (Function.update x i (b i))) -
      (v (Function.update x i (a i)) - vecDot ξ (Function.update x i (a i)))) =
      (∫ x in cube c n, (v (Function.update x i (b i)) - v (Function.update x i (a i)))) -
        (3 : ℝ) ^ n * ξ i * A := by
    have : ∀ x : Vec d, ((v (Function.update x i (b i)) - vecDot ξ (Function.update x i (b i))) -
        (v (Function.update x i (a i)) - vecDot ξ (Function.update x i (a i)))) =
        (v (Function.update x i (b i)) - v (Function.update x i (a i))) - (3 : ℝ) ^ n * ξ i := fun x ↦ by
      rw [ivcells_vecDot_update, ivcells_vecDot_update, ← hbi]; ring
    simp only [this]
    rw [integral_sub hFi (integrable_const _), setIntegral_const, measureReal_def, smul_eq_mul]
    ring
  rw [hF, hbi] at hface
  have hgr' : ∫ x in cube c n, solutionGrad (cube 0 m) hD (coeffField ν.1 m ω) ha ξ 0 x i =
      ξ i * A + (∫ x in cube c n, u.grad x i) := by
    have e1 := integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hQ hgr)
    have e2 := integral_add (integrable_const (ξ i)) hgi
    rw [e1, e2, setIntegral_const, measureReal_def, smul_eq_mul, mul_comm]
  simp only [cubeMatrix, Matrix.of_apply, AnomalousScaling.cubeAverage, volumeAverageVec]
  unfold volumeAverage
  rw [hgr', ← hAdef]
  have hG : ∫ x in cube c n, (v (Function.update x i (b i)) - v (Function.update x i (a i))) =
      (3 : ℝ) ^ n * (∫ x in cube c n, u.grad x i) + (3 : ℝ) ^ n * ξ i * A :=
    sub_eq_iff_eq_add.1 hface.symm
  simp only [ha_def, hb_def] at hG
  rw [hG]
  generalize (∫ x in cube c n, u.grad x i) = G
  field_simp
  ring

end IntermittentField
