module

public import IntermittentField.Frozen.Defs.gradMatrix
public import AnomalousScaling.Frozen.Defs.IsShellModel
import IntermittentField.Inviscid.Bridge.Measurability
import IntermittentField.Second.Pathwise.Fields
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.Fresh.Inner.Dilation
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.LocalStability.Meas.Moments
import AnomalousScaling.Prelim.Measurability.Cutoff

/-! # The pairing `⟨B e, φ⟩` of one realization

`sections/10-second.tex:142` ("`⟨B e₁, φ⟩` is bounded in `L²(ℙ)`"). Here `B(x) = J_m(3^m x)` on `D`.
For a continuous bounded `φ` the pairing `∫_D (B e_i) · φ` is a measurable function of the shells
(`scgrad_measurable_pairing`), and it is in `L²(ℙ)` for every `ν > 0`, `m` and shell model
(`scgrad_memLp_pairing`): the energy identity of the cell problem gives
`‖B e_i‖_{L¹(D)} ≤ d (ν + Λ_m) / ν`, with `Λ_m` the `L²` bound of AZ for the cutoff stream matrix.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped Pointwise RealInnerProductSpace Matrix.Norms.Elementwise

namespace IntermittentField

noncomputable section

variable {d : ℕ} [NeZero d] {ν : ℝ}

/-- `B e ∈ L²(D)`, `B(x) = J_m(3^m x)`. -/
theorem scgrad_memLp_column (hν : 0 < ν) (m : ℤ) (ω : ℤ → ShellField d) (e : Vec d) :
    MemLp (fun y ↦ gradMatrix hν m ω ((3 : ℝ) ^ m • y) *ᵥ e) 2
      (volume.restrict (cube (0 : Vec d) 0)) := by
  have : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) 0)) :=
    isFiniteMeasure_restrict.2 (cube_isDomain (0 : Vec d) 0).2.1.measure_lt_top.ne
  have h0 : flipShells m 0 1 false false ω = ω := by
    simp [flipShells]
  obtain ⟨z, hz, -⟩ := sopath_fields hν one_pos m 0 1 false false ω e
  rw [h0] at hz
  have hg : MemLp (fun y ↦ e + z.grad y) 2 (volume.restrict (cube (0 : Vec d) 0)) :=
    (memLp_const e).add (memLp_pi_iff.2 fun i ↦ z.gradMemL2 i)
  exact hg.ae_eq (hz.mono fun y hy ↦ hy.symm)

/-- The `i`-th column of `J_m` is the gradient of the cell problem with datum `ℓ_{e_i}`. -/
private theorem scgrad_column_eq (hν : 0 < ν) (m : ℤ) (ω : ℤ → ShellField d) (i j : Fin d)
    (x : Vec d) :
    (gradMatrix hν m ω x *ᵥ Pi.single i 1) j = solutionGrad (cube 0 m) (cube_isDomain 0 m)
      (coeffField ν m ω) (coeffField_isUniformlyElliptic hν m ω (cube_isDomain 0 m).2.1)
      (Pi.single i 1) 0 x j := by
  rw [mulVec_single_one]
  exact rfl

/-- Linear functionals of the gradient of the cell solution are measurable in the shells. -/
private theorem scgrad_measurable_inner (hν : 0 < ν) (m : ℤ) (e : Vec d)
    (Ψ : HilbertVectorL2 (cube (0 : Vec d) m)) :
    Measurable fun ω : ℤ → ShellField d ↦ ⟪Ψ, ZeroTraceSobolev.gradient
      (solutionZeroTrace (cube 0 m) (cube_isDomain 0 m) (coeffField ν m ω)
        (coeffField_isUniformlyElliptic hν m ω (cube_isDomain 0 m).2.1) e 0)⟫ := by
  have h := (ivbridge_measurable_solution (d := d) m e).comp_measurable
    (measurable_const.prodMk measurable_id (f := fun _ : ℤ → ShellField d ↦
      (⟨ν, hν⟩ : {v : ℝ // 0 < v})))
  exact ((continuous_const.inner (ZeroTraceSobolev.gradient
    (U := cube (0 : Vec d) m)).continuous).comp_stronglyMeasurable h).measurable

/-- The pairing `∫_D (B e_i) · φ` on `D` is an `L²(□_m)` pairing with the gradient of the cell
solution. -/
private theorem scgrad_pairing_eq (hν : 0 < ν) (m : ℤ) (ω : ℤ → ShellField d) (i : Fin d)
    {φ : Vec d → Vec d} (Ψ : HilbertVectorL2 (cube (0 : Vec d) m))
    (hΨ : Ψ =ᵐ[volume.restrict (cube (0 : Vec d) m)]
      fun x ↦ HilbertVec.ofVec (φ (((3 : ℝ) ^ m)⁻¹ • x)))
    (hψm : MemLp (fun x ↦ φ (((3 : ℝ) ^ m)⁻¹ • x)) 2 (volume.restrict (cube (0 : Vec d) m))) :
    ∫ y in cube (0 : Vec d) 0, (gradMatrix hν m ω ((3 : ℝ) ^ m • y) *ᵥ Pi.single i 1) ⬝ᵥ φ y =
      (((3 : ℝ) ^ m) ^ d)⁻¹ *
        ((∫ x in cube (0 : Vec d) m, (Pi.single i 1 : Vec d) ⬝ᵥ φ (((3 : ℝ) ^ m)⁻¹ • x)) +
          ⟪Ψ, ZeroTraceSobolev.gradient (solutionZeroTrace (cube 0 m) (cube_isDomain 0 m)
            (coeffField ν m ω) (coeffField_isUniformlyElliptic hν m ω (cube_isDomain 0 m).2.1)
            (Pi.single i 1) 0)⟫) := by
  have hR0 : (0 : ℝ) < (3 : ℝ) ^ m := zpow_pos (by norm_num) m
  have hRV : (3 : ℝ) ^ m • cube (0 : Vec d) 0 = cube (0 : Vec d) m := by
    simpa only [zero_add] using (Fresh.zero_cube_dilation (d := d) 0 m).symm
  have : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) m)) :=
    isFiniteMeasure_restrict.2 (cube_isDomain (0 : Vec d) m).2.1.measure_lt_top.ne
  have h1 : ∀ y : Vec d, (gradMatrix hν m ω ((3 : ℝ) ^ m • y) *ᵥ Pi.single i 1) ⬝ᵥ φ y =
      (fun x ↦ (gradMatrix hν m ω x *ᵥ Pi.single i 1) ⬝ᵥ φ (((3 : ℝ) ^ m)⁻¹ • x))
        ((3 : ℝ) ^ m • y) := fun y ↦ by
    simp only [inv_smul_smul₀ hR0.ne']
  rw [integral_congr_ae (Filter.Eventually.of_forall h1),
    Measure.setIntegral_comp_smul_of_pos volume
      (fun x ↦ (gradMatrix hν m ω x *ᵥ Pi.single i 1) ⬝ᵥ φ (((3 : ℝ) ^ m)⁻¹ • x)) _ hR0, hRV,
    Module.finrank_fin_fun, smul_eq_mul, L2.inner_def]
  congr 1
  have hG := Lp.memLp (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient
    (solutionZeroTrace (cube 0 m) (cube_isDomain 0 m) (coeffField ν m ω)
      (coeffField_isUniformlyElliptic hν m ω (cube_isDomain 0 m).2.1) (Pi.single i 1) 0)))
  have hdot : ∀ F : Vec d → Vec d, MemLp F 2 (volume.restrict (cube (0 : Vec d) m)) →
      Integrable (fun x ↦ F x ⬝ᵥ φ (((3 : ℝ) ^ m)⁻¹ • x))
        (volume.restrict (cube (0 : Vec d) m)) := fun F hF ↦
    integrable_finsetSum _ fun j _ ↦ (hF.eval j).integrable_mul (hψm.eval j)
  have h2 : ∀ x : Vec d, gradMatrix hν m ω x *ᵥ Pi.single i 1 = Pi.single i 1 +
      hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient
        (solutionZeroTrace (cube 0 m) (cube_isDomain 0 m) (coeffField ν m ω)
          (coeffField_isUniformlyElliptic hν m ω (cube_isDomain 0 m).2.1) (Pi.single i 1) 0)) x :=
    fun x ↦ funext fun j ↦ scgrad_column_eq hν m ω i j x
  simp only [h2, add_dotProduct]
  rw [integral_add (hdot _ (memLp_const _)) (hdot _ hG)]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hΨ, coeFn_hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient
    (solutionZeroTrace (cube 0 m) (cube_isDomain 0 m) (coeffField ν m ω)
      (coeffField_isUniformlyElliptic hν m ω (cube_isDomain 0 m).2.1) (Pi.single i 1) 0))]
    with x hx hx'
  rw [hx, hx', HilbertVec.inner_def, HilbertVec.toVec_ofVec]
  exact dotProduct_comm _ _

/-- The pairing `∫_D (B e_i) · φ`, `φ` continuous and bounded, is a measurable function of the
shells. -/
theorem scgrad_measurable_pairing (hν : 0 < ν) (m : ℤ) (i : Fin d) {φ : Vec d → Vec d}
    (hφ : Continuous φ) {B : ℝ} (hB : ∀ y j, |φ y j| ≤ B) :
    Measurable fun ω : ℤ → ShellField d ↦ ∫ y in cube (0 : Vec d) 0,
      (gradMatrix hν m ω ((3 : ℝ) ^ m • y) *ᵥ Pi.single i 1) ⬝ᵥ φ y := by
  have : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) m)) :=
    isFiniteMeasure_restrict.2 (cube_isDomain (0 : Vec d) m).2.1.measure_lt_top.ne
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 i)
  have hψm : MemLp (fun x ↦ φ (((3 : ℝ) ^ m)⁻¹ • x)) 2
      (volume.restrict (cube (0 : Vec d) m)) :=
    MemLp.of_bound (hφ.comp (continuous_const_smul _)).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun x ↦ (pi_norm_le_iff_of_nonneg hB0).2 fun j ↦ hB _ j)
  have hH : MemLp (fun x ↦ HilbertVec.ofVec (φ (((3 : ℝ) ^ m)⁻¹ • x))) 2
      (volume.restrict (cube (0 : Vec d) m)) :=
    MemLp.of_eval_piLp fun j ↦ hψm.eval j
  simp only [scgrad_pairing_eq hν m _ i (hH.toLp _) hH.coeFn_toLp hψm]
  exact ((scgrad_measurable_inner hν m _ _).const_add _).const_mul _

/-- The energy identity of the cell problem, in the coordinates of `D`:
`‖B e_i‖_{L¹(D)} ≤ d K / ν` when the entries of `a_m` are bounded by `K` on `□_m`. -/
private theorem scgrad_column_L1 (hν : 0 < ν) (m : ℤ) (ω : ℤ → ShellField d) (i : Fin d) {K : ℝ}
    (hK : ν ≤ K) (ha : ∀ x ∈ cube (0 : Vec d) m, ∀ a c, |coeffField ν m ω x a c| ≤ K) :
    ∫ y in cube (0 : Vec d) 0, ∑ j, |(gradMatrix hν m ω ((3 : ℝ) ^ m • y) *ᵥ Pi.single i 1) j| ≤
      d * (K / ν) := by
  set V := cube (0 : Vec d) m with hV
  set R : ℝ := (3 : ℝ) ^ m with hR
  have hR0 : 0 < R := zpow_pos (by norm_num) m
  have hRV : R • cube (0 : Vec d) 0 = V := by
    rw [hV, hR]
    simpa only [zero_add] using (Fresh.zero_cube_dilation (d := d) 0 m).symm
  have : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) 0)) :=
    isFiniteMeasure_restrict.2 (cube_isDomain (0 : Vec d) 0).2.1.measure_lt_top.ne
  set e : Vec d := Pi.single i 1 with he
  have hell := coeffField_isUniformlyElliptic hν m ω (cube_isDomain (0 : Vec d) m).2.1
  set w := solutionZeroTrace V (cube_isDomain 0 m) (coeffField ν m ω) hell e 0 with hw
  set G : Vec d → Vec d := ⇑(hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w)) with hG
  set g : Vec d → Vec d := fun x ↦ e + G x with hg
  set A : Vec d → Mat d := fun x ↦ coeffField ν m ω x with hA
  set h : Vec d → Vec d := fun y ↦ gradMatrix hν m ω (R • y) *ᵥ e with hh
  have hhg : ∀ y, h y = g (R • y) := fun y ↦ funext fun j ↦ scgrad_column_eq hν m ω i j _
  have hhm : MemLp h 2 (volume.restrict (cube (0 : Vec d) 0)) := scgrad_memLp_column hν m ω e
  have hK0 : 0 < K := hν.trans_le hK
  -- the equation tested with `w`
  have hsol : IsWeakSolution V (coeffField ν m ω) e 0 w :=
    (eq_solution_iff V (cube_isDomain 0 m) _ hell e 0 w).1 rfl
  have heq : ∫ x in V, vecDot (matVecMul (A x) (g x)) (G x) = 0 := by
    refine (hsol w).trans ?_
    rw [neg_eq_zero]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict V)] with x hx
    rw [hx]
    simp [vecDot]
  have hD : ∫ y in cube (0 : Vec d) 0, vecDot (matVecMul (A (R • y)) (h y)) (h y - e) = 0 := by
    have hG' : ∀ y, h y - e = G (R • y) := fun y ↦ by rw [hhg, hg]; exact add_sub_cancel_left _ _
    simp only [hG']
    simp only [hhg]
    rw [Measure.setIntegral_comp_smul_of_pos volume
      (fun x ↦ vecDot (matVecMul (A x) (g x)) (G x)) _ hR0, hRV, heq, smul_zero]
  have hAc : ∀ a c, Continuous fun y ↦ A (R • y) a c := fun a c ↦
    ((continuous_coeffField ν m ω).matrix_elem a c).comp (continuous_const_smul R)
  have hmem : ∀ y ∈ cube (0 : Vec d) 0, R • y ∈ V := fun y hy ↦ by
    rw [← hRV]; exact Set.smul_mem_smul_set hy
  have hDm := (cube_isDomain (0 : Vec d) 0).1.measurableSet
  have hAtop : ∀ a c, MemLp (fun y ↦ A (R • y) a c) ⊤ (volume.restrict (cube (0 : Vec d) 0)) :=
    fun a c ↦ memLp_top_of_bound (hAc a c).aestronglyMeasurable K
      ((ae_restrict_iff' hDm).2 (Filter.Eventually.of_forall fun y hy ↦ ha _ (hmem y hy) a c))
  have hflux : ∀ a, MemLp (fun y ↦ matVecMul (A (R • y)) (h y) a) 2
      (volume.restrict (cube (0 : Vec d) 0)) := fun a ↦ by
    have h1 : ∀ c ∈ Finset.univ, MemLp (fun y ↦ A (R • y) a c * h y c) 2
        (volume.restrict (cube (0 : Vec d) 0)) := fun c _ ↦
      MemLp.mul (p := ⊤) (q := 2) (r := 2) (hAtop a c) (hhm.eval c)
    exact memLp_finsetSum Finset.univ h1
  have hie : Integrable (fun y ↦ vecDot (matVecMul (A (R • y)) (h y)) e)
      (volume.restrict (cube (0 : Vec d) 0)) :=
    integrable_finsetSum _ fun a _ ↦
      (hflux a).integrable_mul (memLp_const (e a) : MemLp (fun _ ↦ e a) 2 _)
  have hih : Integrable (fun y ↦ vecDot (matVecMul (A (R • y)) (h y)) (h y))
      (volume.restrict (cube (0 : Vec d) 0)) :=
    integrable_finsetSum _ fun a _ ↦ (hflux a).integrable_mul (hhm.eval a)
  have hq : ∫ y in cube (0 : Vec d) 0, vecDot (matVecMul (A (R • y)) (h y)) (h y) =
      ∫ y in cube (0 : Vec d) 0, vecDot (matVecMul (A (R • y)) (h y)) e := by
    have hsub : ∀ y, vecDot (matVecMul (A (R • y)) (h y)) (h y - e) =
        vecDot (matVecMul (A (R • y)) (h y)) (h y) -
          vecDot (matVecMul (A (R • y)) (h y)) e := fun y ↦ dotProduct_sub _ _ _
    simp only [hsub] at hD
    rw [integral_sub hih hie] at hD
    linarith
  -- coercivity and the bound of the right side
  set S : Vec d → ℝ := fun y ↦ ∑ j, |h y j| with hS
  set Q : Vec d → ℝ := fun y ↦ ∑ j, h y j ^ 2 with hQ
  have hSi : Integrable S (volume.restrict (cube (0 : Vec d) 0)) :=
    integrable_finsetSum _ fun j _ ↦ ((hhm.eval j).integrable one_le_two).abs
  have hQi : Integrable Q (volume.restrict (cube (0 : Vec d) 0)) :=
    integrable_finsetSum _ fun j _ ↦ (hhm.eval j).integrable_sq
  have hcoer : ∀ y, vecDot (matVecMul (A (R • y)) (h y)) (h y) = ν * Q y := fun y ↦ by
    rw [vecDot_comm, ← vecDot_matVecMul_symmPart, hA,
      FirstOrder.osa_symmPart_coeffField ν m ω (R • y),
      show matVecMul (ν • (1 : Mat d)) (h y) = ν • h y from
        (Matrix.smul_mulVec ν 1 _).trans (by rw [Matrix.one_mulVec])]
    simp only [vecDot, hQ, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hbd : ∀ y ∈ cube (0 : Vec d) 0, vecDot (matVecMul (A (R • y)) (h y)) e ≤ K * S y := by
    intro y hy
    have h1 : vecDot (matVecMul (A (R • y)) (h y)) e = ∑ c, A (R • y) i c * h y c := by
      change (A (R • y) *ᵥ h y) ⬝ᵥ e = _
      rw [he, dotProduct_single_one]
      rfl
    rw [h1, hS, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ ↦ (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (ha _ (hmem y hy) i c) (abs_nonneg _)
  have h1 : ν * ∫ y in cube (0 : Vec d) 0, Q y ≤ K * ∫ y in cube (0 : Vec d) 0, S y := by
    rw [← integral_const_mul, ← integral_const_mul]
    simp only [← hcoer]
    rw [hq]
    exact integral_mono_ae hie (hSi.const_mul K) ((ae_restrict_iff' hDm).2
      (Filter.Eventually.of_forall hbd))
  set c : ℝ := K / ν with hc
  have hc0 : 0 < c := div_pos hK0 hν
  have h2 : ∫ y in cube (0 : Vec d) 0, Q y ≤ c * ∫ y in cube (0 : Vec d) 0, S y := by
    rw [hc, div_mul_eq_mul_div, le_div_iff₀ hν, mul_comm]
    exact h1
  have h3 : 2 * c * (∫ y in cube (0 : Vec d) 0, S y) - d * c ^ 2 ≤
      ∫ y in cube (0 : Vec d) 0, Q y := by
    have hvol : volume.real (cube (0 : Vec d) 0) = 1 := by
      simpa [Measure.real] using (compare_cube_domain (0 : Vec d) 0).2.2.2
    have hi : Integrable (fun y ↦ 2 * c * S y - d * c ^ 2)
        (volume.restrict (cube (0 : Vec d) 0)) := (hSi.const_mul _).sub (integrable_const _)
    have := integral_mono hi hQi fun y ↦ by
      have : ∑ j, (2 * c * |h y j| - c ^ 2) ≤ ∑ j, h y j ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ by
          nlinarith [sq_nonneg (|h y j| - c), sq_abs (h y j)]
      simpa [hS, hQ, Finset.sum_sub_distrib, ← Finset.mul_sum] using this
    rwa [integral_sub (hSi.const_mul _) (integrable_const _), integral_const_mul, integral_const,
      measureReal_restrict_apply_univ, hvol, one_smul] at this
  have h4 : c * (∫ y in cube (0 : Vec d) 0, S y) ≤ c * (d * c) := by nlinarith
  exact le_of_mul_le_mul_left h4 hc0

/-- **`⟨B e_i, φ⟩ ∈ L²(ℙ)`** (10:142), for `φ` continuous and bounded. -/
theorem scgrad_memLp_pairing (M : ABKModel d) (hν : 0 < ν) (m : ℤ) (i : Fin d)
    {φ : Vec d → Vec d} (hφ : Continuous φ) {B : ℝ} (hB : ∀ y j, |φ y j| ≤ B) :
    MemLp (fun ω : ℤ → ShellField d ↦ ∫ y in cube (0 : Vec d) 0,
      (gradMatrix hν m ω ((3 : ℝ) ^ m • y) *ᵥ Pi.single i 1) ⬝ᵥ φ y) 2 M.P.toMeasure := by
  have hmaj : MemLp (fun ω : ℤ → ShellField d ↦
      B * (d * ((ν + LocalStability.locMeasTail m ω) / ν))) 2 M.P.toMeasure := by
    have := (((memLp_const ν).add (LocalStability.memLp_two_locMeasTail M m)).const_mul
      ν⁻¹).const_mul (B * d)
    refine this.ae_eq (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [Pi.add_apply]
    ring
  refine hmaj.of_le (scgrad_measurable_pairing hν m i hφ hB).aestronglyMeasurable ?_
  filter_upwards [Cutoff.ae_lowerTailGood M] with ω hω
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 i)
  have hK : ν ≤ ν + LocalStability.locMeasTail m ω :=
    le_add_of_nonneg_right (LocalStability.locMeasTail_nonneg m ω)
  have hL1 := scgrad_column_L1 hν m ω i hK fun x hx a c ↦
    LocalStability.abs_coeffField_le_tail hν.le hω le_rfl
      (by simpa only [cube, zero_vadd] using hx) a c
  have hhm := scgrad_memLp_column hν m ω (Pi.single i 1)
  refine le_trans ?_ (Real.le_norm_self _)
  refine (norm_integral_le_of_norm_le (g := fun y ↦ B * ∑ j,
    |(gradMatrix hν m ω ((3 : ℝ) ^ m • y) *ᵥ Pi.single i 1) j|) ?_ ?_).trans ?_
  · have : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) 0)) :=
      isFiniteMeasure_restrict.2 (cube_isDomain (0 : Vec d) 0).2.1.measure_lt_top.ne
    exact (integrable_finsetSum _ fun j _ ↦ ((hhm.eval j).integrable one_le_two).abs).const_mul B
  · refine Filter.Eventually.of_forall fun y ↦ ?_
    rw [Finset.mul_sum, dotProduct, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hB y j) (abs_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hL1 hB0

end

end IntermittentField
