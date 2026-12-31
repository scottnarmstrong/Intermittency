module

public import AnomalousScaling.Weighted.Defs.ShellSums
public import AnomalousScaling.Root.Defs.Canonical
public import AnomalousScaling.Prelim.Defs.Response
public import AnomalousScaling.TwoLevel.Defs.ShellBand
public import AnomalousScaling.Weighted.TransferA.Deterministic
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Prelim.Perturb.Centering
import AnomalousScaling.Root.Defs.Stability
import AnomalousScaling.Root.Near.Radius
import Algsuperdiff.Section3.Provider.Stream.IncrementGauge
import Algsuperdiff.Section3.Provider.BadEvents.IncrementBridge

/-!
# The fields compared in the transfer of canonical errors

AZ `sections/08-weighted.tex:411` and `:437-439`: averages of skew fields, ellipticity of the
field of a canonical error on its cubes, and the constant matrix by which this field differs from
the field of the child.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField
open Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root AnomalousScaling.TwoLevel

variable {d : ℕ}

/-- The average of a field which is skew on a measurable set is skew. -/
theorem matTranspose_volumeAverageMat_of_skew {G : Set (Vec d)} (hG : MeasurableSet G)
    {K : Vec d → Mat d} (hK : ∀ y ∈ G, matTranspose (K y) = -K y) :
    matTranspose (volumeAverageMat G K) = -volumeAverageMat G K := by
  ext i j
  have h : volumeAverage G (fun y ↦ K y j i) = -volumeAverage G (fun y ↦ K y i j) := by
    unfold volumeAverage
    have e : Set.EqOn (fun y ↦ K y j i) (fun y ↦ -K y i j) G := fun y hy ↦
      show K y j i = -K y i j from congrFun (congrFun (hK y hy) i) j
    rw [setIntegral_congr_fun hG e, integral_neg, mul_neg]
  exact h

/-- `a_{c^◇_V} - H^◇_V` is continuous and its symmetric part is `ν Id`. -/
theorem continuous_symm_canonicalField [NeZero d] (ν : ℝ) (V : Window d) (cV : ℤ) (F : Flavor)
    (ω : ℤ → ShellField d) :
    Continuous (canonicalField ν V cV F ω) ∧
      ∀ y i j, canonicalField ν V cV F ω y i j + canonicalField ν V cV F ω y j i =
        2 * ν * (1 : Mat d) i j := by
  set c := F.cutoff V.scale cV with hc
  set H := volumeAverageMat V.bigCube
    (fun z ↦ coeffField ν c ω z - coeffField ν V.scale ω z) with hH
  have hHs : matTranspose H = -H := by
    refine matTranspose_volumeAverageMat_of_skew
      (rotCube_isDomain V.rot.2 V.centre _).1.measurableSet fun z _ ↦ ?_
    ext i j
    have h1 := coeffField_add_swap ν c ω z i j
    have h2 := coeffField_add_swap ν V.scale ω z i j
    change coeffField ν c ω z j i - coeffField ν V.scale ω z j i =
      -(coeffField ν c ω z i j - coeffField ν V.scale ω z i j)
    linarith only [h1, h2]
  refine ⟨(continuous_coeffField ν c ω).sub continuous_const, fun y i j ↦ ?_⟩
  have h1 := coeffField_add_swap ν c ω y i j
  have h2 : H j i = -H i j := congrFun (congrFun hHs i) j
  change coeffField ν c ω y i j - H i j + (coeffField ν c ω y j i - H j i) = _
  linarith only [h1, h2]

/-- A field `A + K - (K)_G`, where `A` has symmetric part `ν Id` and `K` is a perturbation of
the window, is uniformly elliptic on every cube whose closure lies in `Ω_V`. -/
theorem isUniformlyElliptic_add_perturbation [NeZero d] {ν : ℝ} (hν : 0 < ν) (V : Window d)
    {γ r : ℝ} {K : Vec d → Mat d} (hK : K ∈ V.perturbations γ r) {A : CoeffField d}
    (hAc : Continuous A) (hAs : ∀ y i j, A y i j + A y j i = 2 * ν * (1 : Mat d) i j)
    {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {x : Vec d} {l : ℤ}
    (hQ : closure (rotCube R x l) ⊆ V.nbhd (rhoC d + 3)) :
    IsUniformlyElliptic (rotCube R x l)
      (fun z ↦ A z + (K z - volumeAverageMat V.bigCube K)) := by
  have hGU : V.bigCube ⊆ V.nbhd (rhoC d + 3) := subset_closure.trans V.closure_bigCube_subset
  have hH : matTranspose (volumeAverageMat V.bigCube K) = -volumeAverageMat V.bigCube K :=
    matTranspose_volumeAverageMat_of_skew
      (rotCube_isDomain V.rot.2 V.centre _).1.measurableSet fun z hz ↦ hK.2.1 z (hGU hz)
  refine isUniformlyElliptic_rotCube_of_continuousOn hR hν ?_ fun y hy ↦ ?_
  · exact hAc.continuousOn.add (ContinuousOn.sub
      (fun y hy ↦ (hK.1 y (hQ hy)).continuousAt.continuousWithinAt) continuousOn_const)
  · ext i j
    have h1 := hAs y i j
    have h2 : K y j i = -K y i j := congrFun (congrFun (hK.2.1 y (hQ hy)) i) j
    have h3 : volumeAverageMat V.bigCube K j i = -volumeAverageMat V.bigCube K i j :=
      congrFun (congrFun hH i) j
    change (A y i j + (K y i j - volumeAverageMat V.bigCube K i j) +
      (A y j i + (K y j i - volumeAverageMat V.bigCube K j i))) / 2 = ν * (1 : Mat d) i j
    linarith only [h1, h2, h3]

/-- The field of a child `v` with cutoff `l`: `a_l - (a_l - a_{l_v})_{G_v}`. -/
theorem canonicalField_pl_eq (ν : ℝ) (v : Window d) (l : ℤ) (ω : ℤ → ShellField d) (z : Vec d) :
    canonicalField ν v l .pl ω z = coeffField ν l ω z -
      volumeAverageMat v.bigCube (shellBand ω v.scale l) := by
  have h : (fun y ↦ (coeffField ν l ω y - coeffField ν v.scale ω y : Mat d)) =
      shellBand ω v.scale l := funext fun y ↦ by
    rw [coeffField_eq_add_shellBand ν ω v.scale l y, add_sub_cancel_left]
  change coeffField ν l ω z - volumeAverageMat v.bigCube
    (fun y ↦ coeffField ν l ω y - coeffField ν v.scale ω y) = _
  rw [h]

/-- The average over `S ⊆ G_w` of a perturbation differs from its average over `G_w` by at most
the mean value bound on `Ω_w` (`08:439`). -/
theorem exists_norm_average_sub_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (γ ρ : ℝ), 0 ≤ ρ → ∀ (w : Window d) (K : Vec d → Mat d),
      K ∈ w.perturbations γ ρ → ∀ S : Set (Vec d), S ⊆ w.bigCube →
      0 < (volume S).toReal →
      ‖volumeAverageMat S K - volumeAverageMat w.bigCube K‖ ≤
        C * (3 : ℝ) ^ (γ * (w.scale : ℝ)) * ρ := by
  set A : ℝ := (2 * (rhoC d + 3) + 1) * Real.sqrt d with hA
  have hA0 : 0 < A := by
    have h1 : 0 < Real.sqrt d := Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_neZero d))
    have h2 : 0 ≤ rhoC d := by
      unfold rhoC rho2
      positivity
    exact mul_pos (by linarith only [h2]) h1
  refine ⟨d * A, mul_pos (Nat.cast_pos.2 (Nat.pos_of_neZero d)) hA0,
    fun γ ρ hρ w K hK S hS hvol ↦ ?_⟩
  set U := w.nbhd (rhoC d + 3) with hU
  have hskew := (skewSize_le_of_mem_perturbations (σ := 1) hρ one_pos hK).1
  have h3 : (0 : ℝ) < (3 : ℝ) ^ w.scale := zpow_pos three_pos _
  have hg : (0 : ℝ) < (3 : ℝ) ^ (γ * (w.scale : ℝ)) := Real.rpow_pos_of_pos three_pos _
  set D : ℝ := (3 : ℝ) ^ (γ * (w.scale : ℝ)) * ((3 : ℝ) ^ w.scale)⁻¹ * ρ with hDdef
  have hD0 : 0 ≤ D := mul_nonneg (mul_nonneg hg.le (inv_nonneg.2 h3.le)) hρ
  have hD : ∀ y ∈ U, matrixDerivativeNorm (fderiv ℝ K y) ≤ D := fun y hy ↦ by
    have h1 : ENNReal.ofReal ((3 : ℝ) ^ (-γ * (w.scale : ℝ))) *
        (ENNReal.ofReal ((3 : ℝ) ^ w.scale) *
          ENNReal.ofReal (matrixDerivativeNorm (fderiv ℝ K y))) ≤ ENNReal.ofReal ρ := by
      refine le_trans ?_ hK.2.2
      unfold Window.radius
      refine mul_le_mul_right (le_trans (mul_le_mul_right ?_ _) le_self_add) _
      exact le_iSup₂ (f := fun x (_ : x ∈ w.nbhd (rhoC d + 3)) ↦
        ENNReal.ofReal (matrixDerivativeNorm (fderiv ℝ K x))) y hy
    rw [← ENNReal.ofReal_mul h3.le, ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_three _),
      ENNReal.ofReal_le_ofReal_iff hρ, neg_mul, Real.rpow_neg zero_le_three,
      inv_mul_le_iff₀ hg] at h1
    rw [hDdef, mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ h3, mul_comm]
    exact h1
  have hdiam : ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ A * (3 : ℝ) ^ w.scale := fun x hx y hy ↦ by
    rw [dist_eq_norm]
    exact (norm_vec_le_vecNorm _).trans (rootNear_vecNorm_sub_le_of_mem_nbhd w hx hy)
  have hGU : w.bigCube ⊆ U := subset_closure.trans w.closure_bigCube_subset
  have hGo : IsOpen w.bigCube := (isOpenBoundedConvexDomain_rotCube w.rot.2 _ _).1
  have hGdom := rotCube_isDomain w.rot.2 w.centre (w.scale + cG d)
  have hGvol : 0 < (volume w.bigCube).toReal :=
    ENNReal.toReal_pos (hGo.measure_pos volume hGdom.2.2).ne' hGdom.2.1.measure_lt_top.ne
  have hc := (perturb_centering (rootNear_convex_nbhd w _) hGo.measurableSet hGvol hGU hskew
    (fun y hy ↦ (Algsuperdiff.Section3.Provider.BadEvents.frozen_matrixDerivativeNorm_eq _).trans_le
      (hD y hy)) hdiam).2
  have hSfin : volume S ≠ ∞ := fun h ↦ by simp [h] at hvol
  have hbound : ∀ x ∈ S, ‖K x - volumeAverageMat w.bigCube K‖ ≤ d * D * (A * (3 : ℝ) ^ w.scale) :=
    fun x hx ↦ hc x (hGU (hS hx))
  have hnn : 0 ≤ (d : ℝ) * D * (A * (3 : ℝ) ^ w.scale) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hD0) (mul_nonneg hA0.le h3.le)
  have heq : (d : ℝ) * D * (A * (3 : ℝ) ^ w.scale) =
      d * A * (3 : ℝ) ^ (γ * (w.scale : ℝ)) * ρ := by
    rw [hDdef]
    field_simp
  rw [← heq]
  refine (pi_norm_le_iff_of_nonneg hnn).2 fun i ↦ (pi_norm_le_iff_of_nonneg hnn).2 fun j ↦ ?_
  have hint := integrableOn_of_differentiableAt_nbhd w hK.1 hS i j
  have hval : (volumeAverageMat S K - volumeAverageMat w.bigCube K) i j =
      (volume S).toReal⁻¹ * ∫ x in S, (K x i j - volumeAverageMat w.bigCube K i j) := by
    have hcst : IntegrableOn (fun _ ↦ volumeAverageMat w.bigCube K i j) S volume :=
      integrableOn_const hSfin
    rw [integral_sub hint hcst, setIntegral_const, smul_eq_mul, mul_sub, measureReal_def,
      inv_mul_cancel_left₀ hvol.ne']
    rfl
  have hle : ‖∫ x in S, (K x i j - volumeAverageMat w.bigCube K i j)‖ ≤
      d * D * (A * (3 : ℝ) ^ w.scale) * (volume S).toReal := by
    refine norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.2 hSfin) fun x hx ↦ ?_
    exact ((norm_le_pi_norm ((K x - volumeAverageMat w.bigCube K) i) j).trans
      (norm_le_pi_norm (K x - volumeAverageMat w.bigCube K) i)).trans (hbound x hx)
  rw [hval, norm_mul, norm_inv, Real.norm_of_nonneg ENNReal.toReal_nonneg,
    inv_mul_le_iff₀ hvol, mul_comm (volume S).toReal]
  exact hle

end AnomalousScaling.Weighted
