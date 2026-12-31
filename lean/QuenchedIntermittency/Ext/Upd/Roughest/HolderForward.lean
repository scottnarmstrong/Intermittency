module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import QuenchedIntermittency.Frozen.Defs.roughestExponent
public import QuenchedIntermittency.Frozen.Defs.holderExponent
import QuenchedIntermittency.Separation.Upper.Cells
import QuenchedIntermittency.Flat.Analytic.Step1.Geometry
import QuenchedIntermittency.Common.Rates.LogRate
import AnomalousScaling.Prelim.Compare.FaceGeometry
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Exponents.Dimension.Kernel
import IntermittentField.Exponents.Oscillation.Sum.Linear
import IntermittentField.Exponents.Quenched.Cells
import IntermittentField.Inviscid.Limit.Holder
import IntermittentField.Inviscid.Limit.Solution

/-! # From Hölder continuity to the roughest-cell exponent

The face estimate in `sections/11-large.tex:14` works with the sup metric
on `Vec d` and the Euclidean norms in the cell matrices.
-/

public section

open Filter Topology MeasureTheory Metric Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace QuenchedIntermittency

variable {d : ℕ} [NeZero d]

private theorem roughest_cell_of_holder {ξ : Vec d} (hξ : vecNorm ξ = 1) {ω : ℤ → ShellField d}
    (hlin : inviscidSolution 0 ξ ω = fun x ↦ ∑ i, ξ i * inviscidSolution 0 (Pi.single i 1) ω x)
    {α K : ℝ} (hK : 0 ≤ K)
    (hH : ∀ x ∈ closure (cube 0 (-2)), ∀ z ∈ closure (cube 0 (-2)),
      |inviscidSolution 0 ξ ω x - inviscidSolution 0 ξ ω z| ≤ K * euclideanDist x z ^ α)
    (N : ℤ) (hN : 2 ≤ N) :
    roughestCell N hN ξ hξ ω ≤ Real.sqrt d * K * ((3 : ℝ) ^ (-N)) ^ α := by
  let S := cellIndex d (-N) (-2)
  have hS : Nonempty S := ⟨⟨0, by
    change (0 : Fin d → ℤ) ∈ cellIndex d (-N) (-2)
    simp [cellIndex]⟩⟩
  let L : ℝ := (3 : ℝ) ^ (-N)
  have hL : 0 < L := zpow_pos (by norm_num) _
  have hpoint (y : S) :
      vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω) ξ) ≤
        Real.sqrt d * (L⁻¹ * (K * L ^ α)) := by
    let c := latticePt (-N) (y : Fin d → ℤ)
    have hc : closedBall c (L / 2) ⊆ closure (cube (0 : Vec d) (-2)) := by
      rw [← IntermittentField.Dimension.closure_cube_eq c (-N)]
      exact closure_mono (quenched_cells_subset (by omega) y.2)
    rw [← exosc_faceGrad_inviscid ξ hlin c (-N)]
    refine (IntermittentField.Dimension.vecNorm_le_sqrt_mul_norm _).trans
      (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    rw [cubeFaceGrad, Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr hL.le)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hL.le)
    have hint (s : ℝ) : IntegrableOn
        (fun x ↦ inviscidSolution 0 ξ ω (Function.update x i s)) (cube c (-N)) :=
      integrableOn_cube ((continuous_inviscidSolution 0 ξ ω).comp
        (show Continuous (fun x : Vec d ↦ Function.update x i s) by fun_prop))
    simp only [cubeFaceAvg, volumeAverage, ← mul_sub]
    rw [← integral_sub (hint _) (hint _)]
    exact Separation.qisepUp_abs_volumeAverage_le hc hH i
  change L * (⨆ y : S, _) ≤ _
  calc
    _ ≤ L * (Real.sqrt d * (L⁻¹ * (K * L ^ α))) :=
      mul_le_mul_of_nonneg_left (ciSup_le hpoint) hL.le
    _ = _ := by change _ = Real.sqrt d * K * L ^ α; field_simp

/-- On a realization with slope linearity, any positive Hölder exponent on
the closed central ninth is a lower bound for the roughest-cell exponent. -/
private theorem roughest_exponent_ge_euclidean {ξ : Vec d} (hξ : vecNorm ξ = 1) {ω : ℤ → ShellField d}
    (hlin : inviscidSolution 0 ξ ω = fun x ↦ ∑ i, ξ i * inviscidSolution 0 (Pi.single i 1) ω x)
    {α K : ℝ} (hK : 0 ≤ K)
    (hH : ∀ x ∈ closure (cube 0 (-2)), ∀ z ∈ closure (cube 0 (-2)),
      |inviscidSolution 0 ξ ω x - inviscidSolution 0 ξ ω z| ≤ K * euclideanDist x z ^ α) :
    (α : EReal) ≤ roughestExponent ξ hξ ω := by
  let G (k : ℕ) := ENNReal.ofReal (roughestCell ((k : ℤ) + 2) (by omega) ξ hξ ω)
  have h := Common.qicommon_limsup_logRate_le (x := G) (a := -α) ?_
  · unfold roughestExponent
    change (α : EReal) ≤ liminf (-fun k ↦ ENNReal.log (G k) *
      ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop
    rw [EReal.liminf_neg]
    exact (by rw [EReal.coe_neg, neg_neg] : -(↑(-α) : EReal) = ↑α) ▸ EReal.neg_le_neg_iff.mpr h
  · intro ε hε
    have H : Tendsto (fun k : ℕ ↦ (3 : ℝ) ^ (ε * ((k : ℝ) + 2))) atTop atTop :=
      (tendsto_rpow_atTop_of_base_gt_one 3 (by norm_num)).comp
      (Tendsto.const_mul_atTop hε (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
    filter_upwards [H.eventually_ge_atTop (Real.sqrt d * K)] with k hk
    apply ENNReal.ofReal_le_ofReal
    refine (roughest_cell_of_holder hξ hlin hK hH _ (by omega)).trans ?_
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
    push_cast
    calc
      _ ≤ (3 : ℝ) ^ (ε * ((k : ℝ) + 2)) * (3 : ℝ) ^ (-((k : ℝ) + 2) * α) :=
        mul_le_mul_of_nonneg_right hk (by positivity)
      _ = _ := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring

/-- On a realization with slope linearity, every Hölder exponent on
the closed central ninth bounds the roughest-cell exponent from below. -/
theorem qirough_exponent_ge_of_holder {ξ : Vec d} (hξ : vecNorm ξ = 1) {ω : ℤ → ShellField d}
    (hlin : inviscidSolution 0 ξ ω = fun x ↦ ∑ i, ξ i * inviscidSolution 0 (Pi.single i 1) ω x)
    {α : ℝ} (hα : 0 ≤ α) {K : ℝ≥0}
    (hH : HolderOnWith K α.toNNReal (inviscidSolution 0 ξ ω) (closure (cube 0 (-2)))) :
    (α : EReal) ≤ roughestExponent ξ hξ ω := by
  refine roughest_exponent_ge_euclidean hξ hlin K.coe_nonneg fun x hx z hz ↦ ?_
  have h := hH.dist_le_of_le hx hz (Flat.qiflatS1_dist_le_euclideanDist x z)
  simpa only [Real.dist_eq, Real.coe_toNNReal _ hα] using h

/-- Constancy on the open central ninth gives the exponent `+∞`. -/
theorem qirough_exponent_eq_top_of_constant {ξ : Vec d} (hξ : vecNorm ξ = 1)
    {ω : ℤ → ShellField d}
    (hlin : inviscidSolution 0 ξ ω = fun x ↦ ∑ i, ξ i * inviscidSolution 0 (Pi.single i 1) ω x)
    (hc : ∃ a : ℝ, ∀ x ∈ cube 0 (-2), inviscidSolution 0 ξ ω x = a) :
    roughestExponent ξ hξ ω = ⊤ := by
  obtain ⟨a, ha⟩ := hc
  have heq : ∀ x ∈ closure (cube 0 (-2)), inviscidSolution 0 ξ ω x = a :=
    fun x hx ↦ closure_minimal ha (isClosed_eq (continuous_inviscidSolution 0 ξ ω) continuous_const) hx
  by_contra ht
  obtain ⟨r, hr, -⟩ := EReal.lt_iff_exists_real_btwn.1 (lt_top_iff_ne_top.mpr ht)
  let α := max r 0
  have hα : 0 ≤ α := le_max_right _ _
  have hH : HolderOnWith 0 α.toNNReal (inviscidSolution 0 ξ ω) (closure (cube 0 (-2))) := by
    intro x hx z hz
    rw [heq x hx, heq z hz, edist_self]
    exact zero_le
  exact hr.not_ge ((by exact_mod_cast le_max_left r (0 : ℝ) : (r : EReal) ≤ (α : EReal)).trans
    (qirough_exponent_ge_of_holder hξ hlin hα hH))

/-- The basis solutions have the explicit regularity of *The intermittent field* on one event.
Linearity gives the lower roughness bound and a positive admissible Hölder exponent for every slope
on that event. -/
theorem qirough_regular_ae (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA Creg : ℝ, 0 < γA ∧ 1 ≤ Creg ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (ξ : Vec d) (hξ : vecNorm ξ = 1),
        (inviscidSolution 0 ξ ω = fun x ↦ ∑ i, ξ i * inviscidSolution 0 (Pi.single i 1) ω x) ∧
        0 ≤ roughestExponent ξ hξ ω ∧
        ((1 - Creg * Real.sqrt γ : ℝ) : EReal) ≤ roughestExponent ξ hξ ω ∧
        ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∃ K : ℝ≥0,
          HolderOnWith K α.toNNReal (inviscidSolution 0 ξ ω) (closure (cube 0 (-2))) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨Creg, hC, HH⟩ := ivlim_ae_holder_explicit d hd cstar hcstar
  obtain ⟨γ₁, hγ₁, HH⟩ := HH Creg le_rfl
  obtain ⟨γ₂, hγ₂, HA⟩ := ivlim_ae_inviscidSolution d hd cstar hcstar
  let γA := min γ₁ (min γ₂ ((2 * Creg)⁻¹ ^ 2))
  refine ⟨γA, Creg, lt_min hγ₁ (lt_min hγ₂ (by positivity)), hC, ?_⟩
  intro γ hγ hγA M hM hrot
  have hγ₁' := hγA.trans (min_le_left _ _)
  have hγ₂' := hγA.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hs : Real.sqrt γ ≤ (2 * Creg)⁻¹ :=
    (Real.sqrt_le_left (by positivity)).2
      (hγA.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hs' : Creg * Real.sqrt γ ≤ 1 / 2 := by
    calc
      _ ≤ Creg * (2 * Creg)⁻¹ := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by field_simp
  have hCα : 0 ≤ 1 - Creg * Real.sqrt γ := by linarith only [hs']
  obtain ⟨α, hα, H⟩ := HA γ hγ hγ₂'
  obtain ⟨HS, HL⟩ := H M hM hrot
  have Hbas := ae_all_iff.2 (fun i : Fin d ↦ HH γ hγ hγ₁' M hM hrot (Pi.single i 1))
  have hsub : closure (cube (0 : Vec d) (-2)) ⊆ closure (cube 0 0) :=
    closure_mono (compare_cube_mono _ (by norm_num))
  filter_upwards [HS, HL, Hbas] with ω hs hlin hbas ξ hξ
  have hsum := exosc_linear_sum (U := fun e ↦ inviscidSolution 0 e ω) (hlin 0) ξ
  have hbase i := hbas i _ (hs 0 (Pi.single i 1)).1
  choose K hK using hbase
  let L : ℝ := ∑ i, |ξ i| * max (K i) 0
  have hL : 0 ≤ L := Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (le_max_right _ _)
  have hround : ((1 - Creg * Real.sqrt γ : ℝ) : EReal) ≤ roughestExponent ξ hξ ω := by
    apply roughest_exponent_ge_euclidean hξ hsum hL
    intro x hx z hz
    rw [hsum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    dsimp only [L]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← mul_sub, abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hK i x (hsub hx) z (hsub hz)).trans ?_) (abs_nonneg _)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (euclideanNorm_nonneg _) _)
  refine ⟨hsum, (by exact_mod_cast hCα : (0 : EReal) ≤
    ((1 - Creg * Real.sqrt γ : ℝ) : EReal)).trans hround, hround, α, by linarith only [hα.1], hα.2.le, ?_⟩
  obtain ⟨K', hK'⟩ := (hs 0 ξ).2
  have hp : 0 ≤ α := (by norm_num : (0 : ℝ) ≤ 3 / 4).trans hα.1
  let J : ℝ≥0 := ⟨max K' 0, le_max_right _ _⟩
  refine ⟨J, fun x hx z hz ↦ ?_⟩
  rw [edist_dist, edist_dist, Real.dist_eq, Real.coe_toNNReal _ hp, dist_eq_norm,
    ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp,
    ← ENNReal.ofReal_mul J.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal ((hK' x (hsub hx) z (hsub hz)).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _)))

end QuenchedIntermittency
