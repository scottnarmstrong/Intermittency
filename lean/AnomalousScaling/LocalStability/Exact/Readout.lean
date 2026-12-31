module

public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.affineSlope
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ZeroTraceSobolev
public import Homogenization.Geometry.ConvexDomain
import AnomalousScaling.Frozen.eq_affineSlope_iff
import AnomalousScaling.TwoLevel.Dipole.Representer

/-!
# The functional `ζ · ∇ℓ(·, W')` and its flux

AZ `sections/12-local-stability.tex:220-225`: on `W' = z' + □_{L'}`,
`f_ζ(x) = 12·3^{-2L'}|W'|^{-1} ζ·(x - z') 1_{W'}(x)` satisfies `ζ·∇ℓ(F, W') = ∫ f_ζ F`.
The field `F_ζ` (`12:372`), with components `6·3^{-2L'}|W'|^{-1} ζ_a ((x_a - z'_a)² - 3^{2L'}/4)`
in `W'` and zero outside, has `∇·F_ζ = f_ζ`, tested against `H¹₀` of any convex domain containing
`W'`.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open AnomalousScaling.TwoLevel

namespace AnomalousScaling.LocalStability

variable {d : ℕ} {z' : Vec d} {L' : ℤ} {ζ : Vec d}

/-- `f_ζ`, the density of `F ↦ ζ·∇ℓ(F, W')` on `W' = z' + □_{L'}`. -/
@[expose] noncomputable def readoutDensity (z' : Vec d) (L' : ℤ) (ζ : Vec d) : Vec d → ℝ :=
  (cube z' L').indicator fun x ↦
    12 * (3 : ℝ) ^ (-2 * L') * (volume (cube z' L')).toReal⁻¹ * vecDot ζ (x - z')

/-- `F_ζ`, the field supported in `W'` with `∇·F_ζ = f_ζ`. -/
@[expose] noncomputable def readoutFlux (z' : Vec d) (L' : ℤ) (ζ : Vec d) : Vec d → Vec d :=
  (cube z' L').indicator fun x i ↦
    6 * (3 : ℝ) ^ (-2 * L') * (volume (cube z' L')).toReal⁻¹ * ζ i *
      ((x i - z' i) ^ 2 - (3 : ℝ) ^ (2 * L') / 4)

private theorem readout_cube_eq_ball (z' : Vec d) (L' : ℤ) :
    cube z' L' = Metric.ball z' ((3 : ℝ) ^ L' / 2) :=
  azDipole_cube_eq_ball z' L'

private theorem readout_volume (z' : Vec d) (L' : ℤ) :
    (volume (cube z' L')).toReal = ((3 : ℝ) ^ L') ^ d := by
  rw [readout_cube_eq_ball]
  exact azDipole_volume_real_ball z' (zpow_pos three_pos _)

private theorem readout_const (z' : Vec d) (L' : ℤ) (c : ℝ) :
    c * (3 : ℝ) ^ (-2 * L') * (volume (cube z' L')).toReal⁻¹ =
      c / ((3 : ℝ) ^ L') ^ (d + 2) := by
  rw [readout_volume, neg_mul, zpow_neg, mul_comm 2 L', zpow_mul, zpow_ofNat, pow_add, mul_assoc,
    div_eq_mul_inv, mul_inv, mul_comm (_ ^ 2)⁻¹]

private theorem readoutDensity_of_mem {x : Vec d} (hx : x ∈ cube z' L') :
    readoutDensity z' L' ζ x = 12 / ((3 : ℝ) ^ L') ^ (d + 2) * vecDot ζ (x - z') := by
  rw [readoutDensity, Set.indicator_of_mem hx, readout_const]

private theorem readoutFlux_of_mem {x : Vec d} (hx : x ∈ cube z' L') :
    readoutFlux z' L' ζ x = -fun i ↦ 6 / ((3 : ℝ) ^ L') ^ (d + 2) * ζ i *
      (((3 : ℝ) ^ L' / 2) ^ 2 - (x i - z' i) ^ 2) := by
  have h : (3 : ℝ) ^ (2 * L') / 4 = ((3 : ℝ) ^ L' / 2) ^ 2 := by
    rw [mul_comm, zpow_mul, zpow_ofNat]
    ring
  rw [readoutFlux, Set.indicator_of_mem hx]
  funext i
  rw [readout_const, h, Pi.neg_apply]
  ring

private theorem readout_memLp_indicator {E : Type*} [NormedAddCommGroup E] (z' : Vec d) (L' : ℤ)
    {f : Vec d → E} (hf : Continuous f) : MemLp ((cube z' L').indicator f) 2 volume := by
  rw [readout_cube_eq_ball, memLp_indicator_iff_restrict measurableSet_ball]
  have : IsFiniteMeasure (volume.restrict (Metric.ball z' ((3 : ℝ) ^ L' / 2))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  obtain ⟨C, hC⟩ := (isCompact_closedBall z' ((3 : ℝ) ^ L' / 2)).exists_bound_of_continuousOn
    hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C (ae_restrict_of_forall_mem measurableSet_ball
    fun x hx ↦ hC x (Metric.ball_subset_closedBall hx))

theorem memLp_readoutDensity (z' : Vec d) (L' : ℤ) (ζ : Vec d) :
    MemLp (readoutDensity z' L' ζ) 2 volume :=
  readout_memLp_indicator z' L' (by unfold vecDot; fun_prop)

theorem memLp_readoutFlux (z' : Vec d) (L' : ℤ) (ζ : Vec d) :
    MemLp (readoutFlux z' L' ζ) 2 volume :=
  readout_memLp_indicator z' L' (by fun_prop)

/-- `‖f_ζ‖_∞ ≤ 6√d 3^{-L'} |W'|^{-1}` for a unit vector `ζ` (`12:224`). -/
theorem abs_readoutDensity_le (hζ : vecNormSq ζ = 1) (x : Vec d) :
    |readoutDensity z' L' ζ x| ≤
      6 * Real.sqrt d * (3 : ℝ) ^ (-L') * (volume (cube z' L')).toReal⁻¹ := by
  have hs : 0 < (3 : ℝ) ^ L' := zpow_pos three_pos _
  by_cases hx : x ∈ cube z' L'
  swap
  · rw [readoutDensity, Set.indicator_of_notMem hx, abs_zero]
    positivity
  have hcoord (i : Fin d) : (x i - z' i) ^ 2 ≤ ((3 : ℝ) ^ L' / 2) ^ 2 := by
    rw [readout_cube_eq_ball, Metric.mem_ball] at hx
    have h := (dist_le_pi_dist x z' i).trans hx.le
    rw [Real.dist_eq] at h
    exact sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
  have hdot : |vecDot ζ (x - z')| ≤ Real.sqrt d * ((3 : ℝ) ^ L' / 2) := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    refine (sq_vecDot_le_vecNormSq_mul_vecNormSq _ _).trans ?_
    rw [hζ, one_mul, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    have h : ∑ i, (x - z') i * (x - z') i ≤ ∑ _i : Fin d, ((3 : ℝ) ^ L' / 2) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ by simpa only [Pi.sub_apply, ← pow_two] using hcoord i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact h
  rw [readoutDensity_of_mem hx, abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left hdot (by positivity)).trans_eq ?_
  rw [readout_volume, zpow_neg, pow_add]
  field_simp
  ring

/-- `ζ·∇ℓ(w, W') = ∫_{W'} f_ζ w` (`12:224`). -/
theorem integral_readoutDensity_mul_eq_vecDot_affineSlope
    (hW' : IsOpen (cube z' L') ∧ Bornology.IsBounded (cube z' L') ∧ (cube z' L').Nonempty)
    (w : ScalarL2 (cube z' L')) (ζ : Vec d) :
    ∫ x in cube z' L', readoutDensity z' L' ζ x * w x =
      vecDot ζ (affineSlope (cube z' L') hW' w) := by
  obtain ⟨c, hmin⟩ := (eq_affineSlope_iff (cube z' L') hW' w _).1 rfl
  rw [setIntegral_congr_fun hW'.1.measurableSet
    fun x hx ↦ congrArg (· * w x) (readoutDensity_of_mem hx)]
  have hw : MemLp w 2 (volume.restrict (cube z' L')) := Lp.memLp w
  simp only [readout_cube_eq_ball] at hmin hw ⊢
  exact azDipole_integral_eq_affineSlope (zpow_pos three_pos _) hw hmin ζ

/-- `∇·F_ζ = f_ζ`: `∫_U f_ζ v = -∫_U F_ζ·∇v` for `v ∈ H¹₀(U)`, `U ⊇ W'`. -/
theorem integral_readoutDensity_mul_eq_neg_flux [NeZero d] {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (hsub : cube z' L' ⊆ U) (ζ : Vec d)
    (v : ZeroTraceSobolev U) :
    ∫ x in U, readoutDensity z' L' ζ x * ZeroTraceSobolev.toL2 v x =
      -∫ x in U, vecDot (readoutFlux z' L' ζ x)
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) x) := by
  obtain ⟨ψ, hψ1, hψ2⟩ := ZeroTraceSobolev.exists_h10Function hU v
  have hval : (ψ.toH1Function.toFun : Vec d → ℝ) =ᵐ[volume.restrict U]
      ZeroTraceSobolev.toL2 v := hψ1 ▸ ψ.toH1Function.coeFn_toScalarL2.symm
  have hgrad : ψ.toH1Function.grad =ᵐ[volume.restrict U]
      hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) := by
    filter_upwards [ψ.toH1Function.coeFn_gradToHilbertVectorL2,
      coeFn_hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v)] with x h1 h2
    rw [h2, ← hψ2, h1]
    rfl
  have hWm : MeasurableSet (cube z' L') := by
    rw [readout_cube_eq_ball]
    exact measurableSet_ball
  have hrestrict (f : Vec d → ℝ) (hf : ∀ x ∉ cube z' L', f x = 0) :
      ∫ x in U, f x = ∫ x in cube z' L', f x :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.isOpen.measurableSet hsub
      fun x hx ↦ hf x hx.2
  have hrep := azDipole_pairing_eq (zpow_pos (three_pos (α := ℝ)) L')
    (readout_cube_eq_ball z' L' ▸ hsub) ψ ζ
  rw [← readout_cube_eq_ball] at hrep
  calc ∫ x in U, readoutDensity z' L' ζ x * ZeroTraceSobolev.toL2 v x
      = ∫ x in U, readoutDensity z' L' ζ x * ψ.toH1Function.toFun x := by
        refine integral_congr_ae ?_
        filter_upwards [hval] with x hx
        rw [hx]
    _ = ∫ x in cube z' L', 12 / ((3 : ℝ) ^ L') ^ (d + 2) * vecDot ζ (x - z') * ψ x := by
        rw [hrestrict _ fun x hx ↦ by rw [readoutDensity, Set.indicator_of_notMem hx, zero_mul]]
        exact setIntegral_congr_fun hWm fun x hx ↦ by
          simp only [readoutDensity_of_mem hx]
    _ = -∫ x in cube z' L', vecDot (readoutFlux z' L' ζ x) (ψ.toH1Function.grad x) := by
        rw [hrep, ← integral_neg]
        refine setIntegral_congr_fun hWm fun x hx ↦ ?_
        simp only [readoutFlux_of_mem hx, vecDot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib,
          neg_neg]
    _ = -∫ x in U, vecDot (readoutFlux z' L' ζ x)
          (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) x) := by
        rw [← hrestrict _ fun x hx ↦ by
          simp [readoutFlux, Set.indicator_of_notMem hx, vecDot]]
        refine congrArg _ (integral_congr_ae ?_)
        filter_upwards [hgrad] with x hx
        rw [hx]

/-- `∫ |F_ζ|² ≤ (3/2) |W'|^{-1}` for a unit vector `ζ`. -/
theorem integral_vecNormSq_readoutFlux_le (hζ : vecNormSq ζ = 1) :
    ∫ x in cube z' L', vecNormSq (readoutFlux z' L' ζ x) ≤
      3 / 2 * (volume (cube z' L')).toReal⁻¹ := by
  rw [readout_volume]
  set s : ℝ := (3 : ℝ) ^ L' with hsdef
  have hs : 0 < s := zpow_pos three_pos _
  have hball : cube z' L' = Metric.ball z' (s / 2) := readout_cube_eq_ball z' L'
  have : IsFiniteMeasure (volume.restrict (cube z' L')) := by
    rw [hball]
    exact isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hmem {g : Vec d → ℝ} (hg : Continuous g) : MemLp g 2 (volume.restrict (cube z' L')) := by
    have h := readout_memLp_indicator z' L' hg
    rw [hball] at h ⊢
    exact (memLp_indicator_iff_restrict measurableSet_ball).1 h
  -- the second moment, from the affine fit of a coordinate
  have hmom (i : Fin d) : ∫ x in cube z' L', (x i - z' i) ^ 2 = s ^ (d + 2) / 12 := by
    have hmin : Algsuperdiff.Section4.Support.IsAffineMinimizer (Metric.ball z' (s / 2))
        (fun x ↦ x i - z' i) (-z' i) (Pi.single i 1) := by
      have h0 : Algsuperdiff.Section4.Support.affineDistOn (Metric.ball z' (s / 2))
          (fun x ↦ x i - z' i) (-z' i) (Pi.single i 1) = 0 := by
        have h (x : Vec d) : x i - z' i -
            Algsuperdiff.Section4.Support.affineEval (-z' i) (Pi.single i 1) x = 0 := by
          simp only [Algsuperdiff.Section4.Support.affineEval, vecDot, Pi.single_apply, ite_mul,
            one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          ring
        simp [Algsuperdiff.Section4.Support.affineDistOn,
          Algsuperdiff.Section4.Support.normalizedL2On, volumeAverage, h]
      exact le_antisymm (h0 ▸ Algsuperdiff.Section4.Support.affineExcessRaw_nonneg _ _)
        (Algsuperdiff.Section4.Support.affineExcessRaw_le_affineDistOn _ _ _ _)
    have h := azDipole_integral_eq_affineSlope hs
      (hball ▸ hmem (g := fun x : Vec d ↦ x i - z' i) (by fun_prop)) hmin (Pi.single i 1)
    have hdot (v : Vec d) : vecDot (Pi.single i 1) v = v i := by
      simp [vecDot, Pi.single_apply]
    simp only [hdot, Pi.sub_apply, Pi.single_eq_same, mul_assoc, ← pow_two] at h
    rw [integral_const_mul, ← hball, div_mul_eq_mul_div,
      div_eq_one_iff_eq (pow_pos hs _).ne'] at h
    linarith only [h]
  have hweight (i : Fin d) :
      ∫ x in cube z' L', ((s / 2) ^ 2 - (x i - z' i) ^ 2) = s ^ (d + 2) / 6 := by
    have hsq : Integrable (fun x : Vec d ↦ (x i - z' i) ^ 2) (volume.restrict (cube z' L')) :=
      (hmem (g := fun x : Vec d ↦ x i - z' i) (by fun_prop)).integrable_sq
    rw [integral_sub (integrable_const _) hsq, hmom, setIntegral_const, measureReal_def,
      readout_volume, ← hsdef, smul_eq_mul, pow_add]
    ring
  have hcont (i : Fin d) : Integrable (fun x : Vec d ↦
      (6 / s ^ (d + 2)) ^ 2 * ζ i ^ 2 * (s / 2) ^ 2 * ((s / 2) ^ 2 - (x i - z' i) ^ 2))
      (volume.restrict (cube z' L')) :=
    ((hmem (g := fun x : Vec d ↦ (s / 2) ^ 2 - (x i - z' i) ^ 2) (by fun_prop)).integrable
      one_le_two).const_mul _
  have hle : ∫ x in cube z' L', vecNormSq (readoutFlux z' L' ζ x) ≤
      ∫ x in cube z' L', ∑ i, (6 / s ^ (d + 2)) ^ 2 * ζ i ^ 2 * (s / 2) ^ 2 *
        ((s / 2) ^ 2 - (x i - z' i) ^ 2) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun x ↦ vecNormSq_nonneg _)
      (integrable_finsetSum _ fun i _ ↦ hcont i)
      (ae_restrict_of_forall_mem (hball ▸ measurableSet_ball) fun x hx ↦ ?_)
    dsimp only
    rw [readoutFlux_of_mem hx]
    unfold vecNormSq vecDot
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Pi.neg_apply, neg_mul_neg, ← pow_two, ← hsdef]
    rw [hball, Metric.mem_ball] at hx
    have h := (dist_le_pi_dist x z' i).trans hx.le
    rw [Real.dist_eq] at h
    have h0 : 0 ≤ (s / 2) ^ 2 - (x i - z' i) ^ 2 :=
      sub_nonneg.2 (sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2)
    have h1 : ((s / 2) ^ 2 - (x i - z' i) ^ 2) ^ 2 ≤
        (s / 2) ^ 2 * ((s / 2) ^ 2 - (x i - z' i) ^ 2) := by
      rw [pow_two ((s / 2) ^ 2 - _)]
      exact mul_le_mul_of_nonneg_right (sub_le_self _ (sq_nonneg _)) h0
    rw [mul_pow, mul_pow, mul_assoc _ ((s / 2) ^ 2)]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  refine hle.trans_eq ?_
  have hsum : ∑ i, ζ i ^ 2 = 1 := by simpa only [vecNormSq, vecDot, ← pow_two] using hζ
  have hterm (i : Fin d) : ∫ x in cube z' L', (6 / s ^ (d + 2)) ^ 2 * ζ i ^ 2 * (s / 2) ^ 2 *
      ((s / 2) ^ 2 - (x i - z' i) ^ 2) = 3 / 2 * (s ^ d)⁻¹ * ζ i ^ 2 := by
    rw [integral_const_mul, hweight, pow_add]
    field_simp
    ring
  rw [integral_finsetSum _ fun i _ ↦ hcont i]
  simp only [hterm, ← Finset.mul_sum, hsum, mul_one]

end AnomalousScaling.LocalStability
