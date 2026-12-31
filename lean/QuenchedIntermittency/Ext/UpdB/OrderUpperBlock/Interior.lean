module

public import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.Readout
public import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.Exports.LagrangianP2Reg
import AnomalousScaling.LocalStability.Reg.CampanatoReadout
import AnomalousScaling.Prelim.ShellLocal.Cube
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.B4.GradientOscillation
import AnomalousScaling.TwoLevel.ChainB.Oscillation
import AnomalousScaling.TwoLevel.ChainC.HarmonicSplit

/-! # Dirichlet solutions with a bounded right-hand side

A zero-trace solution of `-Δz = f` on `x + □_l` with `|f| ≤ M` has oscillation at
most `C 3^l M` on every concentric cube, with one constant for all of them. This is
the interior estimate for the outer shells in Step 5d(iii) of Section 11
(`sections/12-order.tex:206–208`); the constant does not see the depth of the
smaller cube.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section4.Provider.Schauder
open AnomalousScaling AnomalousScaling.TwoLevel

namespace QuenchedIntermittency.OrderBlock

variable {d : ℕ}

/-- The oscillation is at most the scaled distance to any constant. -/
theorem oscillation_le_sub_const {x : Vec d} {l : ℤ} {f : Vec d → ℝ} (c : ℝ)
    (hf : MemLp f 2 (volume.restrict (cube x l))) :
    cubeOscillation (cube x l) l f ≤
      (3 : ℝ) ^ (-l) * normalizedL2On (cube x l) (fun y ↦ f y - c) :=
  have hfin : volume (cube x l) ≠ ⊤ := (compare_cube_domain x l).2.2.1
  have : IsFiniteMeasure (volume.restrict (cube x l)) := isFiniteMeasure_restrict.2 hfin
  mul_le_mul_of_nonneg_left (normalizedL2On_sub_average_le_sub_const
    ((cube_isDomain x l).1.measure_pos volume (cube_isDomain x l).2.2) hfin
    (hf.integrable one_le_two) hf.integrable_sq c) (zpow_nonneg zero_le_three _)

/-- An essentially bounded gradient bounds the oscillation. -/
theorem exists_oscillation_le_grad (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Vec d) (v : ℤ) (u : H1Function (cube x v)) (K : ℝ), 0 ≤ K →
      (∀ᵐ p ∂volume.restrict (cube x v), vecNorm (u.grad p) ≤ K) →
      cubeOscillation (cube x v) v u.toFun ≤ C * K := by
  obtain ⟨C, hC, H⟩ := exists_twoRem_averagedOscillation_le_of_grad d
  refine ⟨C, hC, fun x v u K hK hu ↦ ?_⟩
  have h := H x v u hK (hu.mono fun p hp k ↦ (compare_abs_le_vecNorm _ k).trans hp)
    (cube_isDomain x v).1.measurableSet subset_rfl (v + 1)
  refine le_of_eq_of_le ?_ h
  have hcap {y : Vec d} (hy : y ∈ cube x v) : cube y (v + 1) ∩ cube x v = cube x v := by
    refine Set.inter_eq_right.2 fun p hp ↦ ?_
    rw [compare_mem_cube] at hy hp ⊢
    intro i
    have h₁ : p i - y i = (p i - x i) - (y i - x i) := by ring
    have h₂ : (3 : ℝ) ^ (v + 1) = 3 ^ v * 3 := zpow_add_one₀ three_ne_zero v
    have h₃ : (0 : ℝ) < 3 ^ v := zpow_pos three_pos v
    rw [h₁, h₂]
    linarith only [abs_sub (p i - x i) (y i - x i), hy i, hp i, h₃]
  have hvol := (isBox_cube x v).volume_toReal_pos
  rw [averagedOscillation, volumeAverage, setIntegral_congr_fun (cube_isDomain x v).1.measurableSet
    (g := fun _ ↦ cubeOscillation (cube x v) v u.toFun ^ 2) (fun y hy ↦ by
      simp only [hcap hy, min_eq_right (show v ≤ v + 1 by omega)]),
    setIntegral_const, smul_eq_mul, measureReal_def, inv_mul_cancel_left₀ hvol.ne',
    Real.sqrt_sq (oscillation_nonneg _ _ _)]

private theorem cube_eq_axis (x : Vec d) (l : ℤ) :
    cube x l = axisCube (fun i ↦ x i - (1 / 2 : ℝ) * (3 : ℝ) ^ l) ((3 : ℝ) ^ l) :=
  image_add_openCubeSet_eq_axisCube x l

/-- The oscillation of a Dirichlet solution with a right-hand side bounded by `M`, on
all concentric cubes at once. -/
theorem exists_bounded_rhs_oscillation (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (x : Vec d) (l : ℤ) (z : H10Function (cube x l)) (f : Vec d → ℝ) (M : ℝ),
      0 ≤ M → Continuous f → (∀ y ∈ cube x l, |f y| ≤ M) →
      (∀ φ : H10Function (cube x l),
        ∫ y in cube x l, vecDot (z.toH1Function.grad y) (φ.toH1Function.grad y) =
          ∫ y in cube x l, f y * φ.toH1Function.toFun y) →
      ∀ v ≤ l, cubeOscillation (cube x v) v z.toH1Function.toFun ≤ C * ((3 : ℝ) ^ l * M) := by
  obtain ⟨C₁, hC₁, hloc⟩ := Prelim.ShellLocal.exists_poissonGradient_local d
  obtain ⟨C₂, hC₂, hosc⟩ := exists_oscillation_le_grad d
  let c := schauderDirichletPoincareConst d * d
  let A := (C₁⁻¹) ^ (-(d : ℝ) / 2) * |c| + C₁⁻¹
  have hA : 0 ≤ A := by positivity
  refine ⟨1 + C₂ * (C₁ * A), le_add_of_nonneg_right (by positivity), ?_⟩
  intro x l z f M hM hf hfM hz v hv
  let W := cube x l
  let ρ : ℝ := (3 : ℝ) ^ l
  have hρ : 0 < ρ := zpow_pos three_pos _
  have hdom := compare_cube_domain x l
  have hvol : 0 < (volume W).toReal := (isBox_cube x l).volume_toReal_pos
  have hvolρ : (volume W).toReal = ρ ^ d := hdom.2.2.2
  have : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.2 hdom.2.2.1
  have hWm : MeasurableSet W := (cube_isDomain x l).1.measurableSet
  -- energy
  let N := normalizedL2On W (fun y ↦ vecNorm (z.toH1Function.grad y))
  have hN : 0 ≤ N := normalizedL2On_nonneg _ _
  have hval : normalizedL2On W z.toH1Function.toFun ≤ ρ * (|c| * N) := by
    have h := cube_dirichlet_value_bound z
    rw [zpow_neg, inv_mul_le_iff₀ hρ] at h
    exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self c) hN) hρ.le)
  have hzz := hz z
  have hNsq : N ^ 2 = volumeAverage W (fun y ↦ f y * z.toH1Function.toFun y) := by
    rw [normalizedL2On_sq, volumeAverage, volumeAverage, ← hzz]
    simp only [vecNorm_sq_eq_vecNormSq]
    rfl
  have hzN : volumeAverage W (fun y ↦ f y * z.toH1Function.toFun y) ≤
      M * normalizedL2On W z.toH1Function.toFun := by
    have hzL : MemLp (fun y ↦ |z.toH1Function.toFun y|) 2 (volume.restrict W) :=
      z.toH1Function.memL2.abs
    have hzi := hzL.integrable one_le_two
    have h₁ : volumeAverage W (fun y ↦ f y * z.toH1Function.toFun y) ≤
        M * volumeAverage W (fun y ↦ |z.toH1Function.toFun y|) := by
      rw [volumeAverage, volumeAverage, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) (inv_nonneg.2 hvol.le)
      rw [← integral_const_mul M (fun y ↦ |z.toH1Function.toFun y|)]
      refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun y ↦ abs_nonneg _) (hzi.const_mul M)
        ((ae_restrict_mem hWm).mono fun y hy ↦ ?_))
      change |f y * z.toH1Function.toFun y| ≤ M * |z.toH1Function.toFun y|
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hfM y hy) (abs_nonneg _)
    refine h₁.trans (mul_le_mul_of_nonneg_left ?_ hM)
    have h₂ := (le_abs_self _).trans
      (abs_volumeAverage_le_normalizedL2On hWm hvol hzi hzL.integrable_sq)
    simpa only [normalizedL2On, sq_abs] using h₂
  have hE : N ≤ |c| * (ρ * M) := by
    rcases hN.eq_or_lt with h | h
    · rw [← h]; positivity
    · refine le_of_mul_le_mul_left ?_ h
      calc N * N = N ^ 2 := (sq N).symm
        _ ≤ M * (ρ * (|c| * N)) := (hNsq.le.trans hzN).trans (mul_le_mul_of_nonneg_left hval hM)
        _ = _ := by ring
  -- the pointwise gradient bound
  have hpois : WeakPoissonEquationOn W z.toH1Function f := fun φ hφ hφc hφs ↦
    hz (H10Function.ofContDiff (cube_isDomain x l).1 hφ hφc hφs)
  have hloc' : ∀ U : Set (Vec d), U = axisCube (fun i ↦ x i - (1 / 2 : ℝ) * ρ) ρ →
      ∀ w : H10Function U, (∀ y ∈ U, |f y| ≤ M) → WeakPoissonEquationOn U w.toH1Function f →
      ∃ G : Vec d → Vec d, G =ᵐ[volume.restrict U] w.toH1Function.grad ∧
        ∀ y ∈ U, vecNorm (G y) ≤ C₁ * ((C₁⁻¹ * ρ) ^ (-(d : ℝ) / 2) *
          (eLpNorm (fun p ↦ HilbertVec.ofVec (w.toH1Function.grad p)) 2
            (volume.restrict U)).toReal + C₁⁻¹ * ρ * M) := by
    rintro _ rfl w hfU hw
    have hm : MeasurableSet (axisCube (fun i ↦ x i - (1 / 2 : ℝ) * ρ) ρ) :=
      (cube_eq_axis x l) ▸ hWm
    obtain ⟨G, -, hG, hGb⟩ := hloc _ ρ hρ w f M hf.aestronglyMeasurable
      ((ae_restrict_mem hm).mono hfU) hw
    refine ⟨G, hG, fun y hy ↦ ((hGb y hy (C₁⁻¹ * ρ) (by positivity) le_rfl).1).trans ?_⟩
    refine mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left ?_
      (by positivity)) _) hC₁.le
    refine ENNReal.toReal_mono ?_ (eLpNorm_mono_measure _
      (Measure.restrict_mono Set.inter_subset_left le_rfl))
    exact ((Lp.memLp w.toH1Function.gradToHilbertVectorL2).ae_eq
      w.toH1Function.coeFn_gradToHilbertVectorL2).eLpNorm_ne_top
  obtain ⟨G, hG, hGb⟩ := hloc' W (cube_eq_axis x l) z hfM hpois
  have hL2 : (eLpNorm (fun p ↦ HilbertVec.ofVec (z.toH1Function.grad p)) 2
      (volume.restrict W)).toReal = ρ ^ ((d : ℝ) / 2) * N := by
    have hmem : MemLp (fun p ↦ HilbertVec.ofVec (z.toH1Function.grad p)) 2 (volume.restrict W) :=
      (Lp.memLp z.toH1Function.gradToHilbertVectorL2).ae_eq
        z.toH1Function.coeFn_gradToHilbertVectorL2
    have h := toReal_eLpNorm_eq_sqrt_volume_mul_normalizedL2On hvol hmem.norm
    rw [eLpNorm_norm _ hmem.aestronglyMeasurable, hvolρ, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hρ.le,
      mul_one_div] at h
    exact h
  have hsup : ∀ y ∈ W, vecNorm (G y) ≤ C₁ * A * (ρ * M) := by
    intro y hy
    refine (hGb y hy).trans ?_
    rw [hL2, mul_assoc C₁]
    refine mul_le_mul_of_nonneg_left ?_ hC₁.le
    have h₁ : (C₁⁻¹ * ρ) ^ (-(d : ℝ) / 2) * ρ ^ ((d : ℝ) / 2) = (C₁⁻¹) ^ (-(d : ℝ) / 2) := by
      rw [Real.mul_rpow (by positivity) hρ.le, mul_assoc, ← Real.rpow_add hρ, neg_div,
        neg_add_cancel, Real.rpow_zero, mul_one]
    rw [← mul_assoc, h₁]
    dsimp only [A]
    have h₂ := mul_le_mul_of_nonneg_left hE (show 0 ≤ (C₁⁻¹) ^ (-(d : ℝ) / 2) by positivity)
    linarith only [h₂]
  have hsub : cube x v ⊆ W := compare_cube_mono x hv
  have h := hosc x v (z.toH1Function.restrict (cube_isDomain x v).1 hsub) (C₁ * A * (ρ * M))
    (by positivity) (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hG,
        ae_restrict_mem (cube_isDomain x v).1.measurableSet] with p hp hpv
      change vecNorm (z.toH1Function.grad p) ≤ _
      rw [← hp]
      exact hsup p (hsub hpv))
  refine h.trans ?_
  have hρM : 0 ≤ ρ * M := mul_nonneg hρ.le hM
  rw [one_add_mul, ← mul_assoc]
  exact le_add_of_nonneg_left hρM

end QuenchedIntermittency.OrderBlock
