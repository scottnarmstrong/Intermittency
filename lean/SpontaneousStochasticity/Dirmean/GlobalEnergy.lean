module

public import SpontaneousStochasticity.Interfaces.Dirmean
import SpontaneousStochasticity.Affine.Energy
import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport
import Homogenization.Ambient.ScalarMatrix
import Homogenization.CoarseGraining.ThetaEllipticity
import SpontaneousStochasticity.Affine.NormTransport
import SpontaneousStochasticity.Resolvent.Killed.Resolvent
public import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Localization

/-! # Energy of an affine-trace potential on its whole cube -/

public section

namespace SpontaneousStochasticity.Dirmean

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Algsuperdiff.Section4.Support Interfaces.Dirmean
open scoped ENNReal

private theorem dirichlet_energy_eq_flux {d : ℕ} {Q : Set (Vec d)}
    [IsFiniteMeasure (volumeMeasureOn Q)] {A : CoeffField d}
    {ν L : ℝ} (ha : IsEllipticFieldOn ν L Q A)
    (hs : ∀ x ∈ Q, symmPart (A x) = ν • (1 : Mat d))
    {w : H1Function Q} {e : Vec d} (hw : isDirichletCellPotential Q A e w) :
    ν * volumeAverage Q (fun x => vecNormSq (w.grad x)) =
      vecDot e (volumeAverageVec Q (fun x => matVecMul (A x) (w.grad x))) := by
  obtain ⟨⟨h, _, hgrad, W, _, hW⟩, hweak⟩ := hw
  let G := fun x => matVecMul (A x) (w.grad x)
  have hG : MemVectorL2 Q G := memVectorL2_matVecMul_of_isEllipticFieldOn ha w.grad_memVectorL2
  have ht : ∫ x in Q, vecDot (G x) (W.toH1Function.grad x) = 0 := by
    simpa only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] using hweak W
  have hsplit : (ν • (fun x => vecNormSq (w.grad x))) =ᵐ[volumeMeasureOn Q]
      fun x => vecDot (G x) e + vecDot (G x) (W.toH1Function.grad x) := by
    filter_upwards [ae_restrict_mem (measurableSet_of_isEllipticFieldOn ha)] with x hx
    have hg : vecDot (w.grad x) (G x) = ν * vecNormSq (w.grad x) := by
      change vecDot (w.grad x) (matVecMul (A x) (w.grad x)) = _
      rw [vecDot_matVecMul_self_eq_symmPart, hs x hx, matVecMul_smul_one,
        vecDot_smul_right, vecNormSq]
    change ν * vecNormSq (w.grad x) = _
    rw [← hg, vecDot_comm, hW x, hgrad x, vecDot_add_right]
  rw [← volumeAverage_smul, Homogenization.Book.Ch03.volumeAverage_eq_of_ae_eq hsplit]
  change ((volume Q).toReal⁻¹ *
    ∫ x in Q, (vecDot (G x) e + vecDot (G x) (W.toH1Function.grad x))) = _
  rw [integral_add
    (by
      change IntegrableOn (fun x => vecDot (G x) e) Q
      simpa only [vecDot_comm] using
        CorrectionFieldData.integrableOn_vecDot_const_left_of_memVectorL2 e hG)
    (integrableOn_vecDot_of_memVectorL2 hG W.toH1Function.grad_memVectorL2),
    ht, add_zero]
  change volumeAverage Q (fun x => vecDot (G x) e) = _
  rw [volumeAverage_vecDot_right G e
    (CorrectionFieldData.integrableOn_coord_of_memVectorL2 hG), vecDot_comm]
  rfl

/-- Squaring the normalized gradient energy recovers its quadratic average. -/
theorem dirichlet_blockEnergy_sq {d : ℕ} {Q : Set (Vec d)} {ν σ : ℝ}
    (hν : 0 ≤ ν) (hσ : 0 < σ) (w : H1Function Q) :
    σ * (Interfaces.Energy.blockNormalizedEnergy ν σ Q w.grad) ^ (2 : ℕ) =
      ν * volumeAverage Q (fun x => vecNormSq (w.grad x)) := by
  dsimp only [Interfaces.Common.blockNormalizedEnergy]
  rw [mul_pow, Real.sq_sqrt (div_nonneg hν hσ.le), ← mul_assoc, mul_div_cancel₀ _ hσ.ne',
    normalizedL2On_sq]
  simp only [HilbertVec.norm_sq_eq_vecDot, vecNormSq]

/-- Testing the weak equation by the zero-trace correction identifies the
normalized energy with the mean flux paired with the slope, as in line 428. -/
theorem dirichlet_normalized_energy_eq_flux {d : ℕ} {Q : Set (Vec d)}
    [IsFiniteMeasure (volumeMeasureOn Q)] {A : CoeffField d}
    {ν L σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ) (ha : IsEllipticFieldOn ν L Q A)
    (hs : ∀ x ∈ Q, symmPart (A x) = ν • (1 : Mat d))
    {w : H1Function Q} {e : Vec d} (hw : isDirichletCellPotential Q A e w) :
    σ * (Interfaces.Energy.blockNormalizedEnergy ν σ Q w.grad) ^ (2 : ℕ) =
      vecDot e (volumeAverageVec Q (fun x => matVecMul (A x) (w.grad x))) :=
  (dirichlet_blockEnergy_sq hν.le hσ w).trans (dirichlet_energy_eq_flux ha hs hw)


/-- Affine-trace energy is bounded by the top-cube upper ellipticity. -/
theorem dirichlet_energy_le_coarse {d : ℕ} [NeZero d]
    (T : Homogenization.TriadicCube d) (a : TriadicCoeffFamily d)
    {Q : Set (Vec d)} (hQ : (cubeDomain T : Set (Vec d)) = Q)
    {ν L : ℝ} (ha : IsEllipticFieldOn ν L Q (a.coeffOn T).toCoeffField)
    (hs : ∀ x ∈ Q, symmPart ((a.coeffOn T).toCoeffField x) = ν • (1 : Mat d))
    {w : H1Function Q} {e : Vec d} (he : ‖HilbertVec.ofVec e‖ = 1)
    (hw : isDirichletCellPotential Q (a.coeffOn T).toCoeffField e w) :
    ν * volumeAverage Q (fun x => vecNormSq (w.grad x)) ≤ LambdaSq T (1 / 32) (.finite 1) a := by
  subst Q
  obtain ⟨⟨h, _, hgrad, W, _, hW⟩, hweak⟩ := hw
  let v : Solution (cubeDomain T) (a.coeffOn T) := ⟨w, ⟨⟨w, rfl⟩, fun φ => by
    simpa only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] using hweak φ⟩⟩
  have hh (x : Vec d) : v.toH1.grad x = e + W.toH1Function.grad x := by
    change w.grad x = _
    rw [hW x, hgrad x]
  have henergy := Affine.affine_dirichlet_energy_le_bCoarse (cubeDomain T) (a.coeffOn T) v ha e W hh
  have hvalue : variationEnergyValue (cubeDomain T) (a.coeffOn T) v =
      ν * volumeAverage (cubeDomain T : Set (Vec d)) (fun x => vecNormSq (w.grad x)) := by
    rw [← volumeAverage_smul]
    apply Homogenization.Book.Ch03.volumeAverage_eq_of_ae_eq
    filter_upwards [ae_restrict_mem (cubeDomain T).measurableSet] with x hx
    change vecDot (w.grad x) (matVecMul (symmPart ((a.coeffOn T).toCoeffField x)) (w.grad x)) =
      ν * vecNormSq (w.grad x)
    rw [hs x hx, matVecMul_smul_one, vecDot_smul_right, vecNormSq]
  have hb := vecDot_matVecMul_le_matrixOperatorNorm_mul_vecNormSq_of_posSemidef
    (bCoarse_posDef (cubeDomain T) (a.coeffOn T)).posSemidef e
  have he' : vecNormSq e = 1 := by
    rw [vecNormSq, ← HilbertVec.norm_sq_eq_vecDot (HilbertVec.ofVec e), he, one_pow]
  rw [← matrixNorm_eq_matrixOperatorNorm, he', mul_one] at hb
  exact hvalue ▸ henergy.trans (hb.trans (oneCube_b_le_LambdaSq T a (by norm_num)
    (by norm_num [MultiscaleExponent.IsAdmissible])))

private theorem dirichlet_volume_toReal {d : ℕ} (z : Vec d) (j : ℤ) :
    (volume (openCube z ((3 : ℝ) ^ j))).toReal = ((3 : ℝ) ^ j) ^ d := by
  rw [ZeroTraceNegativeNorm.openCube_eq_translateSet_originCube, volume_translateSet_eq,
    Affine.affine_origin_volume_toReal]

/-- Restriction costs the square root of the side-volume ratio. -/
theorem dirichlet_energy_restrict {d : ℕ} {m k : ℤ} {z : Vec d} {ν σ : ℝ}
    : let U := openCube z ((3 : ℝ) ^ (m + 2))
    let Q := openCube (0 : Vec d) ((3 : ℝ) ^ (m + k + 2))
    ∀ (_hU : U ⊆ Q) (w : H1Function Q),
    Interfaces.Energy.blockNormalizedEnergy ν σ U w.grad ≤
      (3 : ℝ) ^ ((d : ℝ) * (k : ℝ) / 2) *
        Interfaces.Energy.blockNormalizedEnergy ν σ Q w.grad := by
  intro U Q hU w
  let f := fun x => ‖HilbertVec.ofVec (w.grad x)‖
  have hint : IntegrableOn (fun x => f x ^ 2) Q := by
    exact ((HilbertVec.ofVecL d).comp_memLp' w.grad_memVectorL2).integrable_norm_pow (by norm_num)
  have vQ := dirichlet_volume_toReal (0 : Vec d) (m + k + 2)
  have vU := dirichlet_volume_toReal z (m + 2)
  change (volume Q).toReal = _ at vQ
  change (volume U).toReal = _ at vU
  have hQvol : 0 < (volume Q).toReal := by
    rw [vQ]
    positivity
  have hUvol : 0 < (volume U).toReal := by
    rw [vU]
    positivity
  have h := normalizedL2On_le_of_subset hU hQvol hUvol hint
  have hratio : Real.sqrt ((volume Q).toReal / (volume U).toReal) =
      (3 : ℝ) ^ ((d : ℝ) * (k : ℝ) / 2) := by
    rw [vQ, vU, ← div_pow,
      ← zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0),
      show m + k + 2 - (m + 2) = k by omega,
      Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_intCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    ring
  rw [hratio] at h
  change Real.sqrt (ν / σ) * normalizedL2On U f ≤
    _ * (Real.sqrt (ν / σ) * normalizedL2On Q f)
  rw [mul_left_comm ((3 : ℝ) ^ ((d : ℝ) * (k : ℝ) / 2))]
  exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)


/-- In the stated dimension range, every eligible cell has scale gap at least three. -/
theorem dirichlet_scale_ge_three {d : ℕ} (hd : 2 ≤ d) {k : ℤ}
    (hk : dirichletCellMinScale d ≤ k) : 3 ≤ k := by
  have hd' : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hs : 1 < Real.sqrt (d : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) hd'
  have hl : 0 < Real.log (Real.sqrt (d : ℝ)) / Real.log 3 :=
    div_pos (Real.log_pos hs) (Real.log_pos (by norm_num))
  have hc : (0 : ℤ) < ⌈Real.log (Real.sqrt (d : ℝ)) / Real.log 3⌉ :=
    Int.lt_ceil.mpr (by simpa only [Int.cast_zero] using hl)
  dsimp only [dirichletCellMinScale] at hk
  omega

private theorem dirichlet_large_depth_factor {d : ℕ} {m k : ℤ} (hk : 3 ≤ k) {X : ℕ∞}
    (hX : (Int.toNat (m + k + 2 - m) : ℕ∞) ≤ max X 4) :
    ENNReal.ofReal ((3 : ℝ) ^ ((d : ℝ) * (k : ℝ) / 2)) ≤
      ⨆ q : ℕ, ⨆ _ : (q : ℕ∞) ≤ X, (3 : ℝ≥0∞) ^ ((d : ℝ) * (q : ℝ) / 2) := by
  rw [show m + k + 2 - m = k + 2 by omega] at hX
  have hn : (4 : ℕ) < (k + 2).toNat := by omega
  have h4 : (4 : ℕ∞) < ((k + 2).toNat : ℕ∞) := by exact_mod_cast hn
  have hq : (k.toNat : ℕ∞) ≤ X := by
    have hh : (k.toNat : ℕ∞) ≤ ((k + 2).toNat : ℕ∞) := by
      exact_mod_cast (show k.toNat ≤ (k + 2).toNat by omega)
    exact hh.trans ((le_max_iff.mp hX).resolve_right (not_le_of_gt h4))
  refine le_trans ?_ (le_iSup_of_le k.toNat (le_iSup_of_le hq le_rfl))
  rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 3),
    show ENNReal.ofReal (3 : ℝ) = 3 by norm_num,
    show (k.toNat : ℝ) = (k : ℝ) by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ k)]

/-- Whole-cube energy and its restriction on the large-depth branch of
sections/05-contraction.tex:428. -/
theorem dirichletMatrixMeanGlobalEnergy : dirichletMatrixMeanGlobalEnergyStmt := by
  intro d hd gamma cstar _ _ P hP ν m k hk n Q σ ω adjoint e he κ A w hw family Λ D
  have hd₂ : 2 ≤ d := by
    obtain ⟨hp, _, _, _, _, _⟩ := hP
    exact hp.dimension
  have hk₃ := dirichlet_scale_ge_three hd₂ hk
  let T := originCube d n
  have hQ : (cubeDomain T : Set (Vec d)) = Q := by
    dsimp only [T, Q]
    rw [cubeDomain_coe, ZeroTraceNegativeNorm.openCube_eq_translateSet_originCube, translateSet_zero]
  let hQconv : IsOpenBoundedConvexDomain Q := Resolvent.killed_openCube_domain 0 _
  let : IsFiniteMeasure (volumeMeasureOn Q) := hQconv.isBoundedDomain.isFiniteMeasure_restrict_volume
  let k₀ : C(Vec d, Mat d) := if adjoint then
    ⟨fun x => (κ x).transpose, κ.continuous.matrix_transpose⟩ else κ
  have hk₀ (x : Vec d) : (k₀ x).transpose = -k₀ x := by
    have h := Blocks.retainedShellSum_skew m ∅ ∅ ω x
    cases adjoint with
    | false => exact h
    | true =>
      change (κ x).transpose.transpose = -(κ x).transpose
      rw [Matrix.transpose_transpose, h, neg_neg]
  have hA : A = fun x => (ν : ℝ) • (1 : Mat d) + k₀ x := by
    funext x
    cases adjoint with
    | false => rfl
    | true =>
      change ((ν : ℝ) • (1 : Mat d) + κ x).transpose =
        (ν : ℝ) • (1 : Mat d) + (κ x).transpose
      rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one]
  have hfamily : (family.coeffOn T).toCoeffField = A := by
    rw [hA]
    funext x
    cases adjoint <;> change _ + _ = _ + _
    · change (ν : ℝ) • (1 : Mat d) + κ (x + 0) = (ν : ℝ) • (1 : Mat d) + κ x
      rw [add_zero]
    · change (ν : ℝ) • (1 : Mat d) + (κ (x + 0)).transpose =
          (ν : ℝ) • (1 : Mat d) + (κ x).transpose
      rw [add_zero]
  obtain ⟨L, ha⟩ := Resolvent.killed_exists_viscous_ellipticity hQconv ν.2 hk₀ k₀.continuous.continuousOn
  rw [← hA] at ha
  have hs : ∀ x ∈ Q, symmPart (A x) = (ν : ℝ) • (1 : Mat d) := by
    intro x _
    rw [hA]
    exact Resolvent.killed_viscous_symmPart (hk₀ x) ν
  have hσ : 0 < σ := (effectiveDiffusivity P hP m ν).2
  have hb : (ν : ℝ) * volumeAverage Q (fun x => vecNormSq (w.grad x)) ≤ Λ := by
    refine dirichlet_energy_le_coarse T family hQ (L := L) ?_ ?_ he ?_
    · rwa [hfamily]
    · simpa only [hfamily] using hs
    · simpa only [hfamily] using hw
  change _ ∧ D ^ (2 : ℕ) ≤ _ ∧ _
  have hDsq : σ * D ^ 2 = (ν : ℝ) * volumeAverage Q (fun x => vecNormSq (w.grad x)) :=
    dirichlet_blockEnergy_sq ν.2.le hσ w
  have hscaled : D ^ 2 ≤ σ⁻¹ * Λ := by
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hσ).mpr (by rw [mul_comm, hDsq]; exact hb)
  refine ⟨dirichlet_normalized_energy_eq_flux ν.2 hσ ha hs hw, hscaled, ?_⟩
  intro z hz α δ _ _ b0 X0 hκ _ X hX
  have hD : 0 ≤ D := mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg _ _)
  have hsqrt : D ≤ Real.sqrt (σ⁻¹ * Λ) :=
    (Real.sqrt_sq hD).symm.le.trans (Real.sqrt_le_sqrt hscaled)
  have hrest := dirichlet_energy_restrict (ν := ν) (σ := σ) (m := m) (k := k) hz w
  have hfac := dirichlet_large_depth_factor (d := d) (m := m) hk₃ (X := X) hX
  refine ENNReal.ofReal_le_ofReal (hrest.trans (mul_le_mul_of_nonneg_left hsqrt (by positivity))) |>.trans ?_
  rw [ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_left hfac _

end SpontaneousStochasticity.Dirmean
