module

public import AnomalousScaling.TwoLevel.Dipole.Energy
public import AnomalousScaling.Frozen.cube_isDomain
import AnomalousScaling.TwoLevel.Dipole.Harmonic
public import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestrictionZeroExtension
import Homogenization.Sobolev.H1.Algebra.H10Function

/-!
# Comparing the parent and child dipoles

For equation `e.two.theta` (09:507–512), subtract the zero extension of the
child dipole from the parent dipole. The difference is harmonic in the
child. Its global energy can be tested against the dipole density, because
the extension of the child dipole is orthogonal to the difference.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped Pointwise

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

private theorem dipole_test_extension {U W : Set (Vec d)} (hW : MeasurableSet W)
    (hWU : W ⊆ U) (v : H1Function U) (u : H10Function W) :
    ∫ x in U, vecDot (v.grad x)
        ((h10ExtendToSuperset u hW hWU).toH1Function.grad x) =
      ∫ x in W, vecDot (v.grad x) (u.toH1Function.grad x) := by
  have heq : (fun x ↦ vecDot (v.grad x)
      ((h10ExtendToSuperset u hW hWU).toH1Function.grad x)) =
      W.indicator (fun x ↦ vecDot (v.grad x) (u.toH1Function.grad x)) := by
    funext x
    by_cases hx : x ∈ W
    · simp [hx, h10ZeroExtensionGrad_of_mem]
    · simp [hx, h10ZeroExtensionGrad_of_not_mem, vecDot]
  rw [heq, setIntegral_indicator hW, Set.inter_eq_self_of_subset_right hWU]

/-- Energy of the zero-extended parent–child dipole difference. -/
theorem azDipole_child_difference_energy (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L' L m : ℤ, L' + 3 ≤ L → ∀ z z' : Vec d,
      ‖z' - z‖ ≤ (3 : ℝ) ^ (L - 2) / 2 →
      ∀ hWU : cube z L ⊆ openCubeSet (originCube d m),
      ∀ e : Vec d, vecNormSq e = 1 →
      ∀ (φ : H10Function (openCubeSet (originCube d m))) (φ₁ : H10Function (cube z L)),
        (∀ v : H10Function (openCubeSet (originCube d m)),
          ∫ x in openCubeSet (originCube d m),
              vecDot (φ.toH1Function.grad x) (v.toH1Function.grad x) =
            ∫ x in cube z' L',
              12 * (3 : ℝ) ^ (-(((d : ℤ) + 2) * L')) * vecDot e (x - z') * v x) →
        (∀ v : H10Function (cube z L),
          ∫ x in cube z L, vecDot (φ₁.toH1Function.grad x) (v.toH1Function.grad x) =
            ∫ x in cube z' L',
              12 * (3 : ℝ) ^ (-(((d : ℤ) + 2) * L')) * vecDot e (x - z') * v x) →
        let w := φ - h10ExtendToSuperset φ₁ (cube_isDomain z L).1.measurableSet hWU
        ∫ x in openCubeSet (originCube d m), vecNormSq (w.toH1Function.grad x) ≤
          C * (3 : ℝ) ^ (-((d : ℤ) * L)) := by
  obtain ⟨K, hK, hharm⟩ := azDipole_grad_sq_bound d
  refine ⟨9 / 4 * K * 3 ^ d, by positivity, ?_⟩
  intro L' L m hL z z' hzz hWU e he φ φ₁ hφ hφ₁ w
  let U := openCubeSet (originCube d m)
  let W := cube z L
  let V := cube z' L'
  let s : ℝ := 3 ^ L'
  let R : ℝ := 3 ^ (L - 1)
  let B := Metric.ball z' (R / 3)
  have hs : 0 < s := by positivity
  have hR : 0 < R := by positivity
  have hW : IsOpen W := (cube_isDomain z L).1
  have hB : B ⊆ W := by
    change Metric.ball z' (R / 3) ⊆ z +ᵥ openCubeSet (originCube d L)
    rw [azDipole_cube_eq_ball]
    apply Metric.ball_subset_ball'
    rw [dist_eq_norm]
    have hr : (3 : ℝ) ^ L = 3 ^ (L - 2) * 9 := by
      conv_lhs => rw [show L = (L - 2) + 2 by omega, zpow_add₀ (by norm_num)]
      norm_num
    have hr' : R = 3 ^ (L - 2) * 3 := by
      dsimp [R]
      rw [show L - 1 = (L - 2) + 1 by omega, zpow_add_one₀ (by norm_num)]
    rw [hr, hr']
    linarith [show (0 : ℝ) < 3 ^ (L - 2) by positivity]
  have hV : V = Metric.ball z' (s / 2) := azDipole_cube_eq_ball _ _
  have hVB' : V ⊆ Metric.ball z' (R / 6) := by
    rw [hV]
    apply Metric.ball_subset_ball
    have h : s * 3 ≤ R := by
      dsimp [s, R]
      rw [← zpow_add_one₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith
  have hVW : V ⊆ W := hVB'.trans ((Metric.ball_subset_ball (by linarith)).trans hB)
  let F := fun x : Vec d ↦ 12 / s ^ (d + 2) * vecDot e (x - z')
  have hp (v : H10Function U) :
      ∫ x in U, vecDot (φ.toH1Function.grad x) (v.toH1Function.grad x) =
        ∫ x in V, F x * v x := by
    simpa only [F, s, azDipole_coeff] using hφ v
  have hc (v : H10Function W) :
      ∫ x in W, vecDot (φ₁.toH1Function.grad x) (v.toH1Function.grad x) =
        ∫ x in V, F x * v x := by
    simpa only [F, s, azDipole_coeff] using hφ₁ v
  have hlocal (v : H10Function W) :
      ∫ x in W, vecDot (w.toH1Function.grad x) (v.toH1Function.grad x) = 0 := by
    have hgrad (x : Vec d) (hx : x ∈ W) :
        w.toH1Function.grad x = φ.toH1Function.grad x - φ₁.toH1Function.grad x := by
      change ((φ.toH1Function -
        (h10ExtendToSuperset φ₁ hW.measurableSet hWU).toH1Function).grad x) = _
      simp only [H1Function.sub_grad, h10ExtendToSuperset_grad,
        h10ZeroExtensionGrad_of_mem φ₁ hx]
    have h1 := hp (h10ExtendToSuperset v hW.measurableSet hWU)
    rw [dipole_test_extension] at h1
    have h2 : (∫ x in V, F x * (h10ExtendToSuperset v hW.measurableSet hWU) x) =
        ∫ x in V, F x * v x := by
      apply setIntegral_congr_fun (hV ▸ measurableSet_ball)
      intro x hx
      change F x * h10ZeroExtension v x = _
      rw [h10ZeroExtension_of_mem v (hVW hx)]
    rw [h2, ← hc v] at h1
    calc
      _ = ∫ x in W, (vecDot (φ.toH1Function.grad x) (v.toH1Function.grad x) -
          vecDot (φ₁.toH1Function.grad x) (v.toH1Function.grad x)) := by
        apply setIntegral_congr_fun hW.measurableSet
        intro x hx
        change vecDot (w.toH1Function.grad x) (v.toH1Function.grad x) = _
        rw [hgrad x hx, sub_eq_add_neg, vecDot_add_left, ← neg_one_smul ℝ (φ₁.toH1Function.grad x),
          vecDot_smul_left, neg_one_mul]
        rfl
      _ = 0 := by
        rw [integral_sub
          (integrableOn_vecDot_of_memVectorL2
            (φ.toH1Function.grad_memVectorL2.mono_measure (Measure.restrict_mono_set _ hWU))
            v.toH1Function.grad_memVectorL2)
          (integrableOn_vecDot_of_memVectorL2 φ₁.toH1Function.grad_memVectorL2
            v.toH1Function.grad_memVectorL2), h1, sub_self]
  have hBU : B ⊆ U := hB.trans hWU
  have hwB : Algsuperdiff.Section4.Support.IsWeaklyHarmonicOn B
      (w.toH1Function.restrict Metric.isOpen_ball hBU) := by
    intro v
    exact (dipole_test_extension measurableSet_ball hB
      (w.toH1Function.restrict hW hWU) v).symm.trans
      (hlocal (h10ExtendToSuperset v measurableSet_ball hB))
  let A := ∫ x in U, vecNormSq (w.toH1Function.grad x)
  have hA0 : 0 ≤ A := integral_nonneg fun x ↦ vecNormSq_nonneg _
  have hA : A = ∫ x in V, F x * w x := by
    rw [← hp w]
    have horth := hlocal φ₁
    have horthU := (dipole_test_extension hW.measurableSet hWU w.toH1Function φ₁).trans horth
    change (∫ x in U, vecNormSq (w.toH1Function.grad x)) =
      ∫ x in U, vecDot (φ.toH1Function.grad x) (w.toH1Function.grad x)
    have hgrad (x : Vec d) : φ.toH1Function.grad x = w.toH1Function.grad x +
        (h10ExtendToSuperset φ₁ hW.measurableSet hWU).toH1Function.grad x := by
      change _ = (φ.toH1Function - _).grad x + _
      rw [H1Function.sub_grad]
      exact (sub_add_cancel _ _).symm
    conv_rhs =>
      arg 2
      ext x
      rw [hgrad x, vecDot_comm, vecDot_add_right]
    change _ = ∫ x in openCubeSet (originCube d m), vecNormSq (w.toH1Function.grad x) +
      vecDot (w.toH1Function.grad x) ((h10ExtendToSuperset φ₁ hW.measurableSet hWU).toH1Function.grad x)
    rw [integral_add (azDipole_integrable_normSq w.toH1Function)
      (integrableOn_vecDot_of_memVectorL2 w.toH1Function.grad_memVectorL2
        (h10ExtendToSuperset φ₁ hW.measurableSet hWU).toH1Function.grad_memVectorL2), horthU, add_zero]
  have hBA : ∫ x in B, vecNormSq (w.toH1Function.grad x) ≤ A :=
    setIntegral_mono_set (azDipole_integrable_normSq _) (Filter.Eventually.of_forall
      fun x ↦ vecNormSq_nonneg _) (Filter.Eventually.of_forall hBU)
  have hsup : ∀ᵐ x ∂volume.restrict V,
      Real.sqrt (vecNormSq (w.toH1Function.grad x)) ≤ Real.sqrt (K / R ^ d * A) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hVB' (hharm z' R hR _ hwB)] with x hx
    apply Real.sqrt_le_sqrt
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hBA (by positivity))
    have hi (i : Fin d) : IntegrableOn (fun y ↦ w.toH1Function.grad y i ^ 2) B :=
      IntegrableOn.mono_set (t := U) (w.toH1Function.gradMemL2 i).integrable_sq hBU
    simp only [vecNormSq, vecDot, ← sq]
    rw [integral_finsetSum _ fun i _ ↦ hi i, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hx i
  have hL1 : ∫ x in V, Real.sqrt (vecNormSq (w.toH1Function.grad x)) ≤
      s ^ d * Real.sqrt (K / R ^ d * A) := by
    have : IsFiniteMeasure (volume.restrict V) :=
      isFiniteMeasure_restrict.mpr (hV ▸ measure_ball_lt_top.ne)
    refine (integral_mono_ae (((azDipole_memLp_norm w.toH1Function).mono_measure
      (Measure.restrict_mono_set volume (hVW.trans hWU))).integrable one_le_two)
      (integrable_const _) hsup).trans_eq ?_
    rw [setIntegral_const, hV, azDipole_volume_real_ball z' hs, smul_eq_mul]
  have hfin : A ≤ 3 / 2 * Real.sqrt (K / R ^ d * A) := by
    have hp := azDipole_abs_pairing_le hs (hV ▸ hVW.trans hWU) w he
    rw [← hV] at hp
    change |∫ x in V, F x * w x| ≤ _ at hp
    rw [← hA] at hp
    refine ((le_abs_self A).trans hp).trans
      ((mul_le_mul_of_nonneg_left hL1 (by positivity)).trans_eq ?_)
    field_simp
  have hE : A ≤ 9 / 4 * (K / R ^ d) := by
    by_cases h : A = 0
    · rw [h]
      positivity
    have hpos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm h)
    apply le_of_mul_le_mul_right _ hpos
    calc
      A * A = A ^ 2 := (sq A).symm
      _ ≤ (3 / 2 * Real.sqrt (K / R ^ d * A)) ^ 2 := pow_le_pow_left₀ hA0 hfin 2
      _ = (9 / 4 * (K / R ^ d)) * A := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        ring
  refine hE.trans_eq ?_
  rw [azDipole_zpow_neg, show R = 3 ^ L / 3 by
    dsimp [R]
    rw [zpow_sub₀ (by norm_num), zpow_one], div_pow]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring


end AnomalousScaling.TwoLevel
