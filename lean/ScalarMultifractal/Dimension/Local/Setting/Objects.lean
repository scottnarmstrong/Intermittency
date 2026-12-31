module

public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Prelim.Defs.Weighted
public import AnomalousScaling.Prelim.Pullback.Environment
public import AnomalousScaling.TwoLevel.Defs.ShellBand
public import IntermittentField.Frozen.Defs.energyTensor
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.Prelim.Pullback.Solution
import IntermittentField.Exponents.Projections.ShellBudget
import IntermittentField.Inviscid.Cell.Div

/-! # The energy tensor of a window and the size of the shells above it (Section 5.3)

Source: `sections/05-dimension.tex:82-93`. For the window `W = x + □_m` the matrix `J_W` has the
columns `∇F(W, e_k, 0; a_m)`, and `𝕐^{(W)}_Q = (ν/σ̄_m) ⨍_Q J_Wᵗ J_W`. It is the energy tensor of
*The intermittent field* with outer scale `m`, translated by `x`: for `x = 0` it is `energyTensor`,
and in general it is `energyTensor` of the translated cube in the translated environment. The number
`Z⁺_I` is AZ's size `skewSize` of the field `k_0 - k_{l+2}` on `W_I`, times `d^{3/2}`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section5.Support DivergenceFormProcess.Decay
open AnomalousScaling AnomalousScaling.TwoLevel IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise

namespace ScalarMultifractal.Dimension.Local

variable {d : ℕ}

/-- `J_W` for the window `W = x + □_m`: the matrix field whose `k`-th column is
`∇F(W, e_k, 0; a_m)`. -/
@[expose] noncomputable def windowGradMatrix [NeZero d] {ν : ℝ} (hν : 0 < ν) (x : Vec d) (m : ℤ)
    (ω : ℤ → ShellField d) : Vec d → Mat d :=
  fun y ↦ Matrix.of fun i k ↦ solutionGrad (cube x m) (cube_isDomain x m) (coeffField ν m ω)
    (coeffField_isUniformlyElliptic hν m ω (cube_isDomain x m).2.1) (Pi.single k 1) 0 y i

/-- `𝕐^{(W)}_Q = (ν/σ̄_m) ⨍_Q J_Wᵗ J_W` for the window `W = x + □_m` and a cube `Q ⊆ W`. -/
@[expose] noncomputable def windowEnergyTensor (M : ABKModel d) (x : Vec d) (m : ℤ)
    (Q : Set (Vec d)) (ω : ℤ → ShellField d) : Mat d :=
  haveI := neZero_of_model M
  (M.nu / sigmaBar M m) • volumeAverageMat Q fun y ↦
    (windowGradMatrix M.nu_pos x m ω y).transpose * windowGradMatrix M.nu_pos x m ω y

/-- `Z⁺_I = d^{3/2} 3^{-γ(l+2)} (3^{l+2} ‖∇q_I‖_{L^∞(W_I)} + 3^{2(l+2)} ‖∇²q_I‖_{L^∞(W_I)})` with
`q_I = k_0 - k_{l+2}` and `W_I = x + □_{l+2}`. -/
@[expose] noncomputable def upperShellSize (γ : ℝ) (x : Vec d) (l : ℤ) (ω : ℤ → ShellField d) : ℝ :=
  (d : ℝ) ^ (3 / 2 : ℝ) *
    (skewSize ((3 : ℝ) ^ (γ * ((l + 2 : ℤ) : ℝ))) (l + 2) (cube x (l + 2))
      (shellBand ω (l + 2) 0)).toReal

/-- For the centred window, `𝕐^{(W)}` is the energy tensor of *The intermittent field*. -/
theorem windowEnergyTensor_zero (M : ABKModel d) (m : ℤ) (Q : Set (Vec d))
    (ω : ℤ → ShellField d) : windowEnergyTensor M 0 m Q ω = energyTensor M m Q ω := rfl

/-- `tr 𝕐^{(W)}_Q = σ̄_m⁻¹ ∑_a ⨍_Q ν |∇F(W, e_a, 0; a_m)|²`. -/
theorem trace_windowEnergyTensor (M : ABKModel d) (x : Vec d) (m : ℤ) (Q : Set (Vec d))
    (ω : ℤ → ShellField d) :
    haveI := neZero_of_model M
    Matrix.trace (windowEnergyTensor M x m Q ω) =
      (sigmaBar M m)⁻¹ * ∑ a, volumeAverage Q fun y ↦
        M.nu * vecNormSq (solutionGrad (cube x m) (cube_isDomain x m) (coeffField M.nu m ω)
          (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain x m).2.1)
          (Pi.single a 1) 0 y) := by
  have := neZero_of_model M
  have hent (a : Fin d) : volumeAverageMat Q (fun y ↦ (windowGradMatrix M.nu_pos x m ω y).transpose *
      windowGradMatrix M.nu_pos x m ω y) a a = volumeAverage Q fun y ↦
        vecNormSq (solutionGrad (cube x m) (cube_isDomain x m) (coeffField M.nu m ω)
          (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain x m).2.1)
          (Pi.single a 1) 0 y) := rfl
  simp only [windowEnergyTensor, Matrix.trace, Matrix.diag, Matrix.smul_apply, smul_eq_mul, hent,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [volumeAverage, integral_const_mul]
  ring

/-- `tr 𝕐^{(W)}_Q ≥ 0`. -/
theorem trace_windowEnergyTensor_nonneg (M : ABKModel d) (x : Vec d) (m : ℤ) (Q : Set (Vec d))
    (ω : ℤ → ShellField d) : 0 ≤ Matrix.trace (windowEnergyTensor M x m Q ω) := by
  have := neZero_of_model M
  rw [trace_windowEnergyTensor]
  refine mul_nonneg (inv_nonneg.2 (Annealed.sigmaBar M m).2.le) (Finset.sum_nonneg fun a _ ↦ ?_)
  exact mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
    (integral_nonneg fun y ↦ mul_nonneg M.nu_pos.le (vecNormSq_nonneg _))

/-- The gradients of the window `x + □_m` are those of `□_m` in the translated environment. -/
private theorem windowGradMatrix_add_ae [NeZero d] {ν : ℝ} (hν : 0 < ν) (x : Vec d) (m : ℤ)
    (ω : ℤ → ShellField d) :
    ∀ᵐ y ∂volume.restrict (cube (0 : Vec d) m),
      windowGradMatrix hν x m ω (y + x) = windowGradMatrix hν 0 m (envPull 1 x ω) y := by
  have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hT : matTranspose (1 : Mat d) = 1 := Matrix.transpose_one
  have hone (u : Vec d) : matVecMul (1 : Mat d) u = u := Matrix.one_mulVec u
  have hV := cube_zero_eq_preimage_rotCube h1 x m
  have hUc := isOpenBoundedConvexDomain_rotCube h1 x m
  rw [compare_rotCube_one] at hV hUc
  have hU := cube_isDomain x m
  have hC := cube_isDomain (0 : Vec d) m
  have ha := coeffField_isUniformlyElliptic hν m ω hU.2.1
  have hb := coeffField_isUniformlyElliptic hν m (envPull 1 x ω) hC.2.1
  have hcoeff := rigidPull_coeffField h1 x ν m ω
  have hzero : ∀ᵐ y ∂volume.restrict (cube (0 : Vec d) m),
      (0 : VectorL2 (cube (0 : Vec d) m)) y =
        rigidPullVec 1 x (0 : VectorL2 (cube x m)) y := by
    filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict (cube (0 : Vec d) m)),
      (measurePreserving_cubeMotion h1 x hV).quasiMeasurePreserving.ae
        (Lp.coeFn_zero (Vec d) 2 (volume.restrict (cube x m)))] with y h2 h3
    rw [h2, rigidPullVec, h3]
    exact (Matrix.mulVec_zero (matTranspose (1 : Mat d))).symm
  have hk (k : Fin d) : ∀ᵐ y ∂volume.restrict (cube (0 : Vec d) m),
      solutionGrad (cube x m) hU (coeffField ν m ω) ha (Pi.single k 1) 0 (y + x) =
        solutionGrad (cube 0 m) hC (coeffField ν m (envPull 1 x ω)) hb (Pi.single k 1) 0 y := by
    have key (a : CoeffField d) (hab : rigidPull 1 x (coeffField ν m ω) = a)
        (ha' : IsUniformlyElliptic (cube (0 : Vec d) m) a) :
        ∀ᵐ y ∂volume.restrict (cube (0 : Vec d) m),
          solutionGrad (cube x m) hU (coeffField ν m ω) ha (Pi.single k 1) 0 (y + x) =
            solutionGrad (cube 0 m) hC a ha' (Pi.single k 1) 0 y := by
      subst hab
      have h := (solution_rigidPull h1 x hUc (isOpenBoundedConvexDomain_cube_zero m) hV hU hC ha
        ha' (Pi.single k 1) 0 0 hzero).2
      simp only [hT, hone] at h
      exact h.mono fun y hy ↦ hy.symm
    exact key _ hcoeff hb
  filter_upwards [ae_all_iff.2 hk] with y hy
  ext i k
  exact congrFun (hy k) i

/-- **Translation.** `𝕐^{(x + □_m)}` of the cube `x + Q` is the energy tensor of `Q ⊆ □_m` in the
environment translated by `x`. -/
theorem windowEnergyTensor_add (M : ABKModel d) (x q : Vec d) (m k : ℤ)
    (hQ : cube q k ⊆ cube 0 m) (ω : ℤ → ShellField d) :
    windowEnergyTensor M x m (cube (x + q) k) ω = energyTensor M m (cube q k) (envPull 1 x ω) := by
  have := neZero_of_model M
  have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hpre : cube q k = (fun y ↦ matVecMul 1 (y + x)) ⁻¹' cube (x + q) k := by
    rw [← preimage_rigid_rotCube h1 x q k, compare_rotCube_one]
  have hfun : (fun y : Vec d ↦ matVecMul 1 (y + x)) = fun y ↦ y + x :=
    funext fun y ↦ Matrix.one_mulVec _
  have hmp := measurePreserving_cubeMotion h1 x hpre
  rw [hfun] at hmp
  have hemb : MeasurableEmbedding fun y : Vec d ↦ y + x := measurableEmbedding_addRight x
  have hvol : volume (cube (x + q) k) = volume (cube q k) := by
    simpa only [Set.preimage_univ, Measure.restrict_apply_univ] using
      (hmp.measure_preimage_emb hemb Set.univ).symm
  rw [← windowEnergyTensor_zero]
  unfold windowEnergyTensor
  congr 1
  ext i j
  simp only [volumeAverageMat, volumeAverage, hvol]
  congr 1
  rw [← hmp.integral_comp hemb]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hQ
    (windowGradMatrix_add_ae M.nu_pos x m ω)] with y hy
  rw [hy]

/-- `Z⁺_I ≥ 0`. -/
theorem upperShellSize_nonneg (γ : ℝ) (x : Vec d) (l : ℤ) (ω : ℤ → ShellField d) :
    0 ≤ upperShellSize γ x l ω :=
  mul_nonneg (by positivity) ENNReal.toReal_nonneg

/-- The size `skewSize` in `Z⁺_I` is finite, so `Z⁺_I` is `d^{3/2}` times that size. -/
theorem ofReal_upperShellSize (γ : ℝ) (x : Vec d) {l : ℤ} (hl : l + 2 ≤ 0)
    (ω : ℤ → ShellField d) :
    skewSize ((3 : ℝ) ^ (γ * ((l + 2 : ℤ) : ℝ))) (l + 2) (cube x (l + 2)) (shellBand ω (l + 2) 0) ≠ ⊤ ∧
    ENNReal.ofReal (upperShellSize γ x l ω) = ENNReal.ofReal ((d : ℝ) ^ (3 / 2 : ℝ)) *
      skewSize ((3 : ℝ) ^ (γ * ((l + 2 : ℤ) : ℝ))) (l + 2) (cube x (l + 2))
        (shellBand ω (l + 2) 0) := by
  have hD := cube_isDomain x (l + 2)
  have hfin := ((exproj_skewSize_shellBand_le (σ := (3 : ℝ) ^ (γ * ((l + 2 : ℤ) : ℝ))) (by positivity) hl
    hD.1.measurableSet hD.2.1 (compare_cube_domain x (l + 2)).1.convex ω).trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hfin, ?_⟩
  rw [upperShellSize, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hfin]

/-- `|∇·q_I| ≤ √d 3^{-(1-γ)(l+2)} Z⁺_I` on `W_I`. -/
theorem norm_bandForcing_le [NeZero d] (γ : ℝ) (x : Vec d) {l : ℤ} (hl : l + 2 ≤ 0)
    (ω : ℤ → ShellField d) {y : Vec d} (hy : y ∈ cube x (l + 2)) :
    vecNorm (bandForcing ω 0 (l + 2) y) ≤
      Real.sqrt d * (3 : ℝ) ^ (-(l + 2)) * (3 : ℝ) ^ (γ * ((l + 2 : ℤ) : ℝ)) *
        upperShellSize γ x l ω := by
  have hK : ContDiff ℝ 2 (shellBand ω (l + 2) 0) :=
    contDiff_pi.2 fun i ↦ contDiff_pi.2 fun j ↦ contDiff_shellBand ω (l + 2) 0 i j
  have h := (ivcell_div_bounds hK (σ := (3 : ℝ) ^ (γ * ((l + 2 : ℤ) : ℝ))) (by positivity) (l + 2)
    (cube_isDomain x (l + 2)).1 (compare_cube_domain x (l + 2)).1.convex
    (ofReal_upperShellSize γ x hl ω).1).1 y hy
  have hdiv : matFieldDiv (shellBand ω (l + 2) 0) y = bandForcing ω 0 (l + 2) y := by
    funext j
    rw [matFieldDiv_apply, bandForcing, skewFieldDiv_apply]
  rw [hdiv] at h
  refine (show vecNorm _ = _ from rfl).trans_le (h.trans_eq ?_)
  have hd : (d : ℝ) ^ 2 = Real.sqrt d * (d : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (Nat.cast_pos.2 (NeZero.pos d)), ← Real.rpow_natCast]
    norm_num
  rw [upperShellSize, hd]
  ring

end ScalarMultifractal.Dimension.Local
