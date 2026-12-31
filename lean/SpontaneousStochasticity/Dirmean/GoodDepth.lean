module

public import SpontaneousStochasticity.Interfaces.Dirmean
public import Algsuperdiff.Section4.Provider.ExcessDecay.SlopeStabilityEndpoints
import SpontaneousStochasticity.Dirmean.Descent
import SpontaneousStochasticity.Dirmean.Depth
import SpontaneousStochasticity.Dirmean.Potential
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Defect.CubeCarrier
import SpontaneousStochasticity.Fixed.BaseEnergy
import Homogenization.Book.Ch02.Theorems.HomogenizationError.Translation
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Localization
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepBoundaryHonest
import Algsuperdiff.Section4.Provider.ExcessDecay.CoarseMeanComparison

/-! # The Dirichlet energy estimate on the finite good-depth branch -/

public section

namespace SpontaneousStochasticity.Dirmean

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Frozen.Assumptions (ShellField)
open Interfaces.Dirmean Interfaces.Fixed

private theorem dirichlet_nested {d : ℕ} (z : Vec d) {i j : ℤ} (hij : i ≤ j) :
    openCube z ((3 : ℝ) ^ i) ⊆ openCube z ((3 : ℝ) ^ j) := by
  rw [Classical.openCube_eq_supBall z (zpow_pos (by norm_num) _),
    Classical.openCube_eq_supBall z (zpow_pos (by norm_num) _)]
  exact Metric.ball_subset_ball
    (div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hij) (by norm_num))

/-- The good-depth descent starts on the patch at scale (n − 1), contained
in the full Dirichlet cube by the cell's intersection condition. -/
theorem dirichlet_patch_top_subset {d : ℕ} {m k : ℤ} (hk : 3 ≤ k) {z : Vec d}
    (hz : (openCube z ((3 : ℝ) ^ m) ∩ openCube 0 ((2 / 3) * (3 : ℝ) ^ (m + k))).Nonempty) :
    openCube z ((3 : ℝ) ^ (m + k + 1)) ⊆ openCube 0 ((3 : ℝ) ^ (m + k + 2)) := by
  obtain ⟨y, hy, hy'⟩ := hz
  have ha := zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 3 by norm_num) (show m ≤ m + k by omega)
  have he₁ : (3 : ℝ) ^ (m + k + 1) = 3 ^ (m + k) * 3 := by
    rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one]
  have he₂ : (3 : ℝ) ^ (m + k + 2) = 3 ^ (m + k) * 9 := by
    rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num
  have hpos : (0 : ℝ) < (3 : ℝ) ^ (m + k) := by positivity
  intro x hx i hi
  have hyi := hy i hi
  have hyi' := hy' i hi
  have hxi := hx i hi
  change z i - (3 : ℝ) ^ m / 2 < y i ∧ y i < z i + (3 : ℝ) ^ m / 2 at hyi
  change 0 - (2 / 3 * (3 : ℝ) ^ (m + k)) / 2 < y i ∧
    y i < 0 + (2 / 3 * (3 : ℝ) ^ (m + k)) / 2 at hyi'
  change z i - (3 : ℝ) ^ (m + k + 1) / 2 < x i ∧
    x i < z i + (3 : ℝ) ^ (m + k + 1) / 2 at hxi
  change 0 - (3 : ℝ) ^ (m + k + 2) / 2 < x i ∧
    x i < 0 + (3 : ℝ) ^ (m + k + 2) / 2
  rw [he₁] at hxi
  rw [he₂]
  exact ⟨by linarith only [hyi.2, hyi'.1, hxi.1, ha, hpos],
    by linarith only [hyi.1, hyi'.2, hxi.2, ha, hpos]⟩

private theorem dirichlet_top_oscillation {d : ℕ} [NeZero d] {n : ℤ} {z : Vec d}
    {a : CoeffField d} {ν L : ℝ} (hν : 0 < ν)
    (ha : IsEllipticFieldOn ν L (openCube 0 ((3 : ℝ) ^ n)) a) {e : Vec d}
    (he : ‖HilbertVec.ofVec e‖ = 1)
    {w : H1Function (openCube 0 ((3 : ℝ) ^ n))} (hw : isDirichletCellPotential _ a e w)
    (hsub : openCube z ((3 : ℝ) ^ (n - 1)) ⊆ openCube 0 ((3 : ℝ) ^ n)) :
    oscillationScaled (n - 1) (openCube z ((3 : ℝ) ^ (n - 1))) w.toFun ≤ 3 * d := by
  let Q := openCube (0 : Vec d) ((3 : ℝ) ^ n)
  let U := openCube z ((3 : ℝ) ^ (n - 1))
  let C := (d : ℝ) * (3 : ℝ) ^ n
  let hQ := Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ n)
  let hU := Resolvent.killed_openCube_domain z ((3 : ℝ) ^ (n - 1))
  let : IsFiniteMeasure (volumeMeasureOn U) := hU.isFiniteMeasure_restrict_volume
  obtain ⟨⟨h, hf, _, ht⟩, hweak⟩ := hw
  have he' : vecNormSq e = 1 := by
    rw [vecNormSq, ← HilbertVec.norm_sq_eq_vecDot, he, one_pow]
  have hbd : ∀ᵐ x ∂volumeMeasureOn Q, |h.toFun x| ≤ C := by
    filter_upwards [ae_restrict_mem hQ.isOpen.measurableSet] with x hx
    rw [hf, vecDot]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have ht (i : Fin d) : |e i * x i| ≤ (3 : ℝ) ^ n := by
      have hei : |e i| ≤ 1 := by
        apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
        rw [sq_abs, one_pow, ← he']
        exact sq_apply_le_vecNormSq e i
      have hxi := hx i (Set.mem_univ _)
      change 0 - (3 : ℝ) ^ n / 2 < x i ∧ x i < 0 + (3 : ℝ) ^ n / 2 at hxi
      have hn : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
      have heq : |x i| ≤ (3 : ℝ) ^ n := abs_le.mpr
        ⟨by linarith only [hxi.1, hn], by linarith only [hxi.2, hn]⟩
      rw [abs_mul]
      exact (mul_le_mul hei heq (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    simpa only [C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) => ht i)
  have hwbd := dirichlet_abs_le_of_matched_trace hQ hν ha hweak ht hbd
  have hwU : MemLp w.toFun 2 (volumeMeasureOn U) :=
    w.memL2.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hvol := Classical.volume_openCube_side z (zpow_pos (show (0 : ℝ) < 3 by norm_num) (n - 1))
  have hpos : 0 < volume U := by
    change 0 < volume (openCube z ((3 : ℝ) ^ (n - 1)))
    rw [hvol]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hfin : volume U ≠ ⊤ := hvol.trans_ne ENNReal.ofReal_ne_top
  have hn := normalizedL2On_le_of_ae_abs_le hpos hfin (show 0 ≤ C by dsimp [C]; positivity)
    hwU (hwbd.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)))
  have hm := normalizedL2On_sub_average_le_sub_const hpos hfin (hwU.integrable one_le_two) hwU.integrable_sq 0
  simp only [sub_zero] at hm
  refine (mul_le_mul_of_nonneg_left (hm.trans hn) (zpow_pos (by norm_num) (-(n - 1))).le).trans_eq ?_
  dsimp only [C]
  rw [mul_left_comm, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0),
    show -(n - 1) + n = 1 by omega, zpow_one, mul_comm]

private theorem dirichlet_defect_transport {d : ℕ} [NeZero d] {P : ProbabilityMeasure (ShellSequence d)}
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : {v : ℝ // 0 < v}) (z : Vec d) (j : ℤ) (ω : ShellSequence d) (σ : Set.Ioi (0 : ℝ))
    {L : ℝ} (hL : (ν : ℝ) ≤ L)
    (ha : IsEllipticFieldOn ν L (openCube z ((3 : ℝ) ^ j))
      (fun x => (ν : ℝ) • (1 : Mat d) + κ ω x)) :
    Affine.openCubeAffineDefect ν.2 hL ha σ =
      Interfaces.Defect.fixedCutoffDefect (Defect.finiteRangeCoeffFamily hκ ν) σ j z ω := by
  let Q := originCube d j
  let A := Affine.centeredAffineCoeffFamily ν.2 hL ha
  let B := Defect.finiteRangeCoeffFamily hκ ν (ShellField.translateSequence z ω)
  have hz (R : TriadicCube d) : translateCube (0 : Fin d → ℤ) R = R := by
    cases R
    simp [translateCube]
  have hshift (n : ℕ) : descendantTranslationShift n (0 : Fin d → ℤ) = 0 := by
    ext i
    simp [descendantTranslationShift]
  change HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2) A (scalarMatrix σ) =
    HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2) B (scalarMatrix σ)
  have h := HomogenizationErrorOnCube_translateCube_of_normalizedBlockResponseMax
    A B 0 Q (1 / 32) .infinity (.finite 2) (scalarMatrix σ) (fun n R hR => by
      rw [hshift, hz]
      have hR' := openCubeSet_subset_of_mem_descendantsAtScale
        (sub_le_self Q.scale (Int.natCast_nonneg n)) hR
      have heq : CoeffOn.AEEq (A.coeffOn R) (B.coeffOn R) := by
        filter_upwards [A.restrictsTo_of_subset hR', ae_restrict_mem (measurableSet_openCubeSet R)]
          with x hAx hx
        calc
          (A.coeffOn R).toCoeffField x = (A.coeffOn Q).toCoeffField x := hAx
          _ = (ν : ℝ) • (1 : Mat d) + κ ω (x + z) :=
            Affine.centered_affine_coeff_apply ν.2 hL ha (hR' hx)
          _ = (B.coeffOn R).toCoeffField x :=
            ((Defect.finiteCutoff_shifted_openCube_carrier hκ ν j z ω).2 R x).symm
      unfold Homogenization.Book.Ch02.normalizedBlockResponseMax
        Homogenization.Book.Ch02.normalizedBlockResponseValueSet
      simp only [doubledResponseJ_eq_ofAEEq heq])
  simpa only [hz] using h

private theorem dirichlet_gamma_ge_one {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (a : TriadicCoeffFamily d) (σ : Set.Ioi (0 : ℝ)) :
    1 ≤ CoarseObservables.relativeCoarseEllipticity Q a (1 / 32) σ := by
  let x := (σ : ℝ)⁻¹ * LambdaSq Q (1 / 32) (.finite 1) a
  let y := (σ : ℝ) * (lambdaSq Q (1 / 32) (.finite 1) a)⁻¹
  have hx : 0 ≤ x := mul_nonneg (inv_nonneg.mpr σ.2.le)
    (LambdaSq_finite_nonneg Q a (by norm_num) (by norm_num))
  have hy : 0 ≤ y := mul_nonneg σ.2.le (inv_nonneg.mpr
    (lambdaSq_finite_nonneg Q a (by norm_num) (by norm_num)))
  have hxy : 1 ≤ x * y := by
    have h := one_le_ThetaRatio_of_pos Q a (s := 1 / 32) (t := 1 / 32) (by norm_num) (by norm_num)
    dsimp only [x, y]
    rw [mul_mul_mul_comm, inv_mul_cancel₀ σ.2.ne', one_mul]
    exact h
  change 1 ≤ x + y
  by_contra! h
  have hx₁ : x < 1 := lt_of_le_of_lt (le_add_of_nonneg_right hy) h
  have hy₁ : y ≤ 1 := (lt_of_le_of_lt (le_add_of_nonneg_left hx) h).le
  exact (not_lt_of_ge hxy) ((mul_le_of_le_one_right hx hy₁).trans_lt hx₁)

private theorem dirichlet_restrict_energy {d : ℕ} {z : Vec d} {m J : ℤ} {ν σ C : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (hC : 0 ≤ C) (hJ : m + 4 ≤ J)
    (u : H1Function (openCube z ((3 : ℝ) ^ (J - 1))))
    (hu : (ν / σ) * volumeAverage (openCube z ((3 : ℝ) ^ (J - 1)))
      (fun x => vecNormSq (u.grad x)) ≤ C ^ 2) :
    Interfaces.Energy.blockNormalizedEnergy ν σ (openCube z ((3 : ℝ) ^ (m + 2))) u.grad ≤
      C * (3 : ℝ) ^ ((d : ℝ) * ((J - m - 3 : ℤ) : ℝ) / 2) := by
  let Y := (J - m - 3).toNat
  have hy : (m + 2) + (Y : ℤ) + (1 : ℤ) - 1 = J - 1 := by dsimp only [Y]; omega
  let v := Homogenization.Book.Ch03.castH1Domain
    (congrArg (fun j : ℤ => openCube z ((3 : ℝ) ^ j)) hy.symm) u
  have hgrad : v.grad = u.grad := Homogenization.Book.Ch03.castH1Domain_grad _ _
  have hs₀ : (ν / σ) * volumeAverage (openCube z ((3 : ℝ) ^ (m + 2 + (Y : ℤ) + 1 - 1)))
      (fun x => vecNormSq (v.grad x)) ≤ C ^ 2 := by rw [hgrad, hy]; exact hu
  have h := Fixed.fixed_base_energy_restrict z (m + 2) Y 1 (by norm_num) hν.le hσ v hs₀
  rw [hgrad, Nat.sub_self, mul_zero, pow_zero, mul_one] at h
  let D := Interfaces.Energy.blockNormalizedEnergy ν σ (openCube z ((3 : ℝ) ^ (m + 2))) u.grad
  have hD₀ : 0 ≤ D := mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg _ _)
  have hD : D ^ 2 = (ν / σ) * volumeAverage (openCube z ((3 : ℝ) ^ (m + 2))) (fun x => vecNormSq (u.grad x)) := by
    dsimp only [D, Interfaces.Common.blockNormalizedEnergy]
    rw [mul_pow, Real.sq_sqrt (div_nonneg hν.le hσ.le), normalizedL2On_sq]
    simp only [HilbertVec.norm_sq_eq_vecDot, vecNormSq]
  have hR : 0 ≤ C * (3 : ℝ) ^ ((d : ℝ) * ((J - m - 3 : ℤ) : ℝ) / 2) := by positivity
  apply (sq_le_sq₀ hD₀ hR).mp
  rw [hD, div_mul_eq_mul_div, mul_pow, ← Real.rpow_natCast ((3 : ℝ) ^ ((d : ℝ) * ((J - m - 3 : ℤ) : ℝ) / 2)) 2,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), Nat.cast_ofNat,
    show (d : ℝ) * ((J - m - 3 : ℤ) : ℝ) / 2 * 2 = (d : ℝ) * ((J - m - 3 : ℤ) : ℝ) by ring]
  have hy' : (J - m - 3 : ℤ) = (Y : ℤ) := by dsimp only [Y]; omega
  rw [hy', Int.cast_natCast, ← Nat.cast_mul, Real.rpow_natCast]
  exact (div_le_iff₀ hσ).mpr h

/-- On the event of finite shifted depth (J ≤ n − 1), the affine-trace
potential has bounded scaled oscillation and the energy bound of line 426.
The field may be taken in either orientation by choosing the skew part. -/
theorem exists_dirichlet_good_depth_bound (d : ℕ) [NeZero d] {α δ : ℝ}
    (hα : 0 < α) (hδ : 0 < δ) :
    ∃ b₀ : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ {P : ProbabilityMeasure (ShellSequence d)} {κ : ShellSequence d → Vec d → Mat d}
        {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
        (ν σ : Set.Ioi (0 : ℝ)) (m k : ℤ) (_hk : 3 ≤ k)
        (ω : ShellSequence d) (z e : Vec d), ‖HilbertVec.ofVec e‖ = 1 →
      let n := m + k + 2
      let Q := fun j : ℤ => openCube z ((3 : ℝ) ^ j)
      let A : CoeffField d := fun x => (ν : ℝ) • (1 : Mat d) + κ ω x
      (openCube z ((3 : ℝ) ^ m) ∩ openCube 0 ((2 / 3) * (3 : ℝ) ^ (m + k))).Nonempty →
      ∀ (w : H1Function (openCube 0 ((3 : ℝ) ^ n))), isDirichletCellPotential _ A e w →
      ∀ X₀ : ℕ, isFixedCutoffDepth (Defect.finiteRangeCoeffFamily hκ ν) σ m α δ z ω X₀ →
      let X := X₀ + b₀
      let J := m + ((max X 4 : ℕ) : ℤ)
      J ≤ n - 1 →
      let Γ := CoarseObservables.relativeCoarseEllipticity (originCube d J)
        (Defect.finiteRangeCoeffFamily hκ ν (ShellField.translateSequence z ω)) (1 / 32) σ
      oscillationScaled J (Q J) w.toFun ≤ C ∧
      Interfaces.Energy.blockNormalizedEnergy ν σ (Q (m + 2)) w.grad ≤
        C * (3 : ℝ) ^ ((d : ℝ) * (X : ℝ) / 2) ∧
      Interfaces.Energy.blockNormalizedEnergy ν σ (Q (m + 2)) w.grad ≤
        C * (3 : ℝ) ^ ((d : ℝ) * (X : ℝ) / 2) * Γ := by
  obtain ⟨η, B, hη, _, hB, hdesc⟩ := exists_dirichlet_good_depth_descent d hα
  obtain ⟨b₀, _, hb₀⟩ := exists_dirichlet_shifted_depth_decay (d := d) hα hδ hη
  let C := B * (3 * d) * (3 : ℝ) ^ ((d : ℝ) / 2)
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  refine ⟨b₀, C, by dsimp only [C]; positivity, ?_⟩
  intro P κ ρ hκ ν σ m k hk ω z e he n Q A hz w hw X₀ hX X J hJ Γ
  let W := openCube (0 : Vec d) ((3 : ℝ) ^ n)
  have hW := Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ n)
  have hsub : Q (n - 1) ⊆ W := by
    simpa only [Q, W, n, show m + k + 2 - 1 = m + k + 1 by omega] using
      dirichlet_patch_top_subset hk hz
  obtain ⟨L, ha⟩ := Resolvent.killed_exists_viscous_ellipticity hW ν.2
    (hκ.2.2.1 ω) (hκ.2.1 ω).continuousOn
  have hzero : (0 : Vec d) ∈ W := by
    intro i _
    have hp : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
    change 0 - (3 : ℝ) ^ n / 2 < 0 ∧ (0 : ℝ) < 0 + (3 : ℝ) ^ n / 2
    constructor <;> linarith only [hp]
  have hL : (ν : ℝ) ≤ L := (ha.2 _ hzero).2.1
  let v := w.restrict (Resolvent.killed_openCube_domain z _).isOpen hsub
  have hv := isDivFormWeakSolutionOn_restrict
    (Resolvent.killed_openCube_domain z _).isOpen hsub hw.2
  have ha' (j : ℤ) (hj : j ≤ n - 1) : IsEllipticFieldOn ν L (Q j) A :=
    ha.mono (Resolvent.killed_openCube_domain z _).isOpen.measurableSet
      ((dirichlet_nested z hj).trans hsub)
  have hsmall (j : ℤ) (hj : J ≤ j) (hj' : j ≤ n - 1) :
      Affine.openCubeAffineDefect ν.2 hL (ha' j hj') σ ≤ η * (3 : ℝ) ^ (-α * ((j - J : ℤ) : ℝ)) := by
    rw [dirichlet_defect_transport hκ ν z j ω σ hL (ha' j hj')]
    have hm : m + (X₀ : ℤ) + (b₀ : ℤ) ≤ j := by dsimp only [J, X] at hj; omega
    refine (hb₀ (Defect.finiteRangeCoeffFamily hκ ν) σ m z ω X₀ hX j hm).trans ?_
    apply mul_le_mul_of_nonneg_left _ hη.le
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hα.le)
    exact_mod_cast (show j - J ≤ j - m - ((X₀ + b₀ : ℕ) : ℤ) by dsimp only [J, X]; omega)
  have hdet := hdesc z J (n - 1) hJ A ν L σ ν.2 hL σ.2 ha'
    (fun x _ => Resolvent.killed_viscous_symmPart (hκ.2.2.1 ω x) ν) hsmall v hv
  have hosc : oscillationScaled (n - 1) (Q (n - 1)) w.toFun ≤ 3 * d :=
    dirichlet_top_oscillation ν.2 ha he hw hsub
  have hbig : B * oscillationScaled (n - 1) (Q (n - 1)) w.toFun ≤ B * (3 * d) :=
    mul_le_mul_of_nonneg_left hosc hB.le
  have hJ' : m + 4 ≤ J := by dsimp only [J]; omega
  let v' := w.restrict (Resolvent.killed_openCube_domain z _).isOpen
    ((dirichlet_nested z (show J - 1 ≤ n - 1 by omega)).trans hsub)
  have hb : (ν / (σ : ℝ)) * volumeAverage (Q (J - 1)) (fun x => vecNormSq (v'.grad x)) ≤ (B * (3 * d)) ^ 2 :=
    hdet.2.trans (pow_le_pow_left₀ (mul_nonneg hB.le (oscillationScaled_nonneg _ _ _)) hbig 2)
  have hg := dirichlet_restrict_energy ν.2 σ.2 (by positivity : 0 ≤ B * (3 * (d : ℝ))) hJ' v' hb
  have h3 : 1 ≤ (3 : ℝ) ^ ((d : ℝ) / 2) := Real.one_le_rpow (by norm_num) (by positivity)
  have hC : B * (3 * d) ≤ C := le_mul_of_one_le_right (by positivity) h3
  have hexp : ((J - m - 3 : ℤ) : ℝ) ≤ (X : ℝ) + 1 := by
    have hi : J - m - 3 ≤ (X : ℤ) + 1 := by dsimp only [J]; omega
    exact_mod_cast hi
  refine ⟨hdet.1.trans (hbig.trans hC), ?_⟩
  have hp : (3 : ℝ) ^ ((d : ℝ) * ((J - m - 3 : ℤ) : ℝ) / 2) ≤
      (3 : ℝ) ^ ((d : ℝ) * ((X : ℝ) + 1) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hd.le) (by norm_num))
  have hfac : (B * (3 * d)) * (3 : ℝ) ^ ((d : ℝ) * ((X : ℝ) + 1) / 2) =
      C * (3 : ℝ) ^ ((d : ℝ) * (X : ℝ) / 2) := by
    rw [show (d : ℝ) * ((X : ℝ) + 1) / 2 = (d : ℝ) / 2 + (d : ℝ) * (X : ℝ) / 2 by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    exact (mul_assoc _ _ _).symm
  have henergy := hg.trans ((mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq hfac)
  exact ⟨henergy, henergy.trans (le_mul_of_one_le_right (by dsimp only [C]; positivity)
    (dirichlet_gamma_ge_one _ _ _))⟩

end SpontaneousStochasticity.Dirmean
