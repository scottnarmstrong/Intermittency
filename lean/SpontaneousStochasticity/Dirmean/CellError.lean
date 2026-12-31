module

public import SpontaneousStochasticity.Interfaces.Dirmean
import SpontaneousStochasticity.Dirmean.Bump
import SpontaneousStochasticity.Dirmean.LocalHolder
import SpontaneousStochasticity.Dirmean.PatchError
import SpontaneousStochasticity.Dirmean.PatchMoment
import SpontaneousStochasticity.Dirmean.PatchEnergy
import SpontaneousStochasticity.Dirmean.PatchTest
import SpontaneousStochasticity.Dirmean.PatchAverage
import SpontaneousStochasticity.Dirmean.GradientMeasurability
import SpontaneousStochasticity.Resolvent.Killed.Variational
import SpontaneousStochasticity.Classical.CubeGeometry
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import SpontaneousStochasticity.Dirmean.LocalPairing
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Summing the local pairing errors over one Dirichlet cell -/

public section

namespace SpontaneousStochasticity.Dirmean

open Homogenization MeasureTheory Interfaces.Dirmean Pairing PairingScaling
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

private theorem dirichlet_patch_subset_inner {d : ℕ} {m k : ℤ} (hk : 3 ≤ k) {z : Vec d}
    (hz : (openCube z ((3 : ℝ) ^ m) ∩ openCube 0 ((2 / 3) * (3 : ℝ) ^ (m + k))).Nonempty) :
    openCube z ((3 : ℝ) ^ (m + 2)) ⊆ openCube 0 ((3 : ℝ) ^ (m + k + 1)) := by
  obtain ⟨y, hy, hy'⟩ := hz
  have ha : (3 : ℝ) ^ m ≤ (3 : ℝ) ^ (m + k) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have he₁ : (3 : ℝ) ^ (m + 2) = 3 ^ m * 9 := by
    rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num
  have he₂ : (3 : ℝ) ^ (m + k + 1) = 3 ^ (m + k) * 3 := by
    rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one]
  have hscale : 9 * (3 : ℝ) ^ m ≤ (3 : ℝ) ^ (m + k) := by
    rw [mul_comm, ← he₁]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  intro x hx i hi
  have hyi := hy i hi
  have hyy := hy' i hi
  have hxi := hx i hi
  change z i - (3 : ℝ) ^ m / 2 < y i ∧ y i < z i + (3 : ℝ) ^ m / 2 at hyi
  change 0 - (2 / 3 * (3 : ℝ) ^ (m + k)) / 2 < y i ∧
    y i < 0 + (2 / 3 * (3 : ℝ) ^ (m + k)) / 2 at hyy
  change z i - (3 : ℝ) ^ (m + 2) / 2 < x i ∧ x i < z i + (3 : ℝ) ^ (m + 2) / 2 at hxi
  change 0 - (3 : ℝ) ^ (m + k + 1) / 2 < x i ∧ x i < 0 + (3 : ℝ) ^ (m + k + 1) / 2
  rw [he₁] at hxi
  rw [he₂]
  exact ⟨by linarith only [hyi.2, hyy.1, hxi.1, ha, hscale],
    by linarith only [hyi.1, hyy.2, hxi.2, ha, hscale]⟩

private theorem dirichlet_cell_volume_positive {d : ℕ} (z : Vec d) (j : ℤ) :
    0 < (volume (openCube z ((3 : ℝ) ^ j))).toReal := by
  rw [Classical.volume_openCube_side z (by positivity), ENNReal.toReal_ofReal (by positivity)]
  positivity

private theorem dirichlet_pair_space_integrable {d : ℕ} {Q V : Set (Vec d)} (hVQ : V ⊆ Q)
    (u v : H1Function Q) {φ : Vec d → ℝ} (hφ : Measurable φ) {B : ℝ} (hφB : ∀ x, ‖φ x‖ ≤ B) :
    IntegrableOn (fun x => φ x * vecDot (u.grad x) (v.grad x)) V :=
  ((integrableOn_vecDot_of_memVectorL2 u.grad_memVectorL2 v.grad_memVectorL2).mono_set hVQ).bdd_mul
    hφ.aestronglyMeasurable (Filter.Eventually.of_forall hφB)

/-- A signed cell pairing of a small solution with a solution of uniformly
bounded local energy is controlled by the interior L² energy moment. -/
theorem exists_dirichlet_cell_error_bound (d : ℕ) [NeZero d] (cstar Cψ B : ℝ)
    (hcstar : 0 < cstar) (hCψ : 0 < Cψ) (hB : 0 < B) (Creg : ℝ)
    (hreg : Interfaces.Common.isCutoffPairingRegularityConstant d cstar Creg) :
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ Creg * Real.sqrt γ₀ ≤ 1 / 4 ∧ 0 < C ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (ν : Set.Ioi (0 : ℝ)) (m k : ℤ), 3 ≤ k →
      let n := m + k + 2
      let Q := openCube (0 : Vec d) ((3 : ℝ) ^ n)
      let I := openCube (0 : Vec d) ((3 : ℝ) ^ (m + k + 1))
      let U := openCube (0 : Vec d) ((3 : ℝ) ^ (m + k))
      let W := openCube (0 : Vec d) ((2 / 3) * (3 : ℝ) ^ (m + k))
      let s := (effectiveDiffusivity P hP m ν : ℝ)
      let A := fun ω x => ν.1 • (1 : Mat d) + Blocks.retainedShellSum m ∅ ∅ ω x
      ∀ (adjoint : Bool) (u v : ShellSequence d → H1Function Q)
        (G H : ShellSequence d → HilbertVectorL2 Q),
        AEMeasurable G P.toMeasure → AEMeasurable H P.toMeasure →
        (∀ᵐ ω ∂P.toMeasure,
          (G ω : Vec d → HilbertVec d) =ᵐ[volumeMeasureOn Q] hilbertifyVecField (u ω).grad) →
        (∀ᵐ ω ∂P.toMeasure,
          (H ω : Vec d → HilbertVec d) =ᵐ[volumeMeasureOn Q] hilbertifyVecField (v ω).grad) →
        (∀ᵐ ω ∂P.toMeasure,
          IsDivFormWeakSolutionOn (fun x => Interfaces.Compare.comparisonOrient adjoint (A ω x)) Q (u ω) 0 ∧
          IsDivFormWeakSolutionOn (fun x => Interfaces.Compare.comparisonOrient (!adjoint) (A ω x)) Q (v ω) 0) →
        (∀ z : Vec d, (openCube z ((3 : ℝ) ^ m) ∩ W).Nonempty →
          ∃ Y : ShellSequence d → ℝ, AEStronglyMeasurable Y P.toMeasure ∧
            eLpNorm Y 8 P.toMeasure ≤ ENNReal.ofReal B ∧
            ∀ᵐ ω ∂P.toMeasure,
              Interfaces.Energy.blockNormalizedEnergy ν s (openCube z ((3 : ℝ) ^ (m + 2))) (v ω).grad ≤ Y ω) →
        ∀ (T : ℝ), 0 ≤ T →
          eLpNorm' (fun ω => Interfaces.Energy.blockNormalizedEnergy ν s I (u ω).grad) 2 P.toMeasure ≤
            ENNReal.ofReal T →
        ∀ ψ : Vec d → ℝ, isDirichletCellBump (m + k) Cψ ψ →
        let f := fun ω => ν.1 * volumeAverage U (fun x => ψ x * vecDot ((u ω).grad x) ((v ω).grad x))
        Integrable f P.toMeasure ∧ ENNReal.ofReal |(∫ ω, f ω ∂P.toMeasure)| ≤
          ENNReal.ofReal (C * T * s) * localPairingFourthMoment hP Creg m ν := by
  classical
  obtain ⟨γ₀, M, hγ₀, hγ₀', hβlim, hM, Hlocal⟩ :=
    exists_dirichlet_local_holder_prefactor d cstar hcstar Creg hreg
  obtain ⟨Cχ, hCχ, Hχ⟩ := exists_dirichlet_cell_bump d
  let L := 3 * Cψ * Cχ
  let b := M ^ (1 / 16 : ℝ) * (M ^ (1 / 16 : ℝ) * B)
  let c := Real.sqrt ((7 : ℝ) ^ d * (29 : ℝ) ^ d)
  let C := L * b * c
  have hL : 0 < L := by dsimp only [L]; positivity
  have hb : 0 < b := by dsimp only [b]; positivity
  have hc : 0 < c := by dsimp only [c]; positivity
  refine ⟨γ₀, C, hγ₀, hγ₀', hβlim, by dsimp only [C]; positivity, ?_⟩
  intro γ hγ hsmall P hP ν m k hk n Q I U W s A adjoint u v G H hG hH hg hh hsol Hv T hT hE ψ hψ f
  let β := Creg * Real.sqrt γ
  have hCreg : 0 ≤ Creg := by
    obtain ⟨_, _, _, _, _, h, _⟩ := hreg
    exact zero_le_one.trans h
  have hβ₀ : 0 ≤ β := mul_nonneg hCreg (Real.sqrt_nonneg _)
  have hβ : β < 1 / 2 :=
    ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsmall) hCreg).trans hβlim).trans_lt (by norm_num)
  have hs : 0 < s := (effectiveDiffusivity P hP m ν).2
  obtain ⟨χ, hχ⟩ := Hχ m
  obtain ⟨S, hS, hSc⟩ := exists_dirichlet_cell_patch_finset d hk
  let z (l : Fin d → ℤ) : Vec d := (3 : ℝ) ^ (m - 1) • fun i => (l i : ℝ)
  let V (l : Fin d → ℤ) := openCube (z l) ((3 : ℝ) ^ (m + 2))
  let J (l : Fin d → ℤ) := openCube (z l) ((3 : ℝ) ^ m)
  let φ (l : Fin d → ℤ) (x : Vec d) := ψ x * χ (x - z l)
  have hVI (l) (hl : l ∈ S) : V l ⊆ I := dirichlet_patch_subset_inner hk ((hS l).mp hl)
  have hIQ : I ⊆ Q := dirichlet_openCube_mono 0 (by omega)
  have hVQ (l) (hl : l ∈ S) := (hVI l hl).trans hIQ
  have hJV (l) : J l ⊆ V l := dirichlet_openCube_mono (z l) (by omega)
  let K := ((3 : ℝ) ^ k) ^ d
  have hK : 0 < K := by dsimp only [K]; positivity
  let D (l : Fin d → ℤ) (ω : ShellSequence d) := Interfaces.Energy.blockNormalizedEnergy ν s (V l) (u ω).grad
  let e (l : Fin d → ℤ) (ω : ShellSequence d) := ν.1 * volumeAverage (J l)
    (fun x => φ l x * vecDot ((u ω).grad x) ((v ω).grad x))
  let M₂ (l : Fin d → ℤ) := (∫⁻ ω, (ENNReal.ofReal |D l ω|) ^ (2 : ℝ) ∂P.toMeasure) ^ (1 / 2 : ℝ)
  have hD (l) (hl : l ∈ S) : AEMeasurable (D l) P.toMeasure := by
    let : IsFiniteMeasure (volumeMeasureOn (V l)) :=
      (Resolvent.killed_openCube_domain (z l) ((3 : ℝ) ^ (m + 2))).isFiniteMeasure_restrict_volume
    exact ae_dirichlet_energy_measurable (hVQ l hl) hG hg ν s
  have hvol : (volume I).toReal / (((3 : ℝ) ^ (m + 2)) ^ d) ≤ K := by
    have h := dirichlet_cube_volume_ratio (0 : Vec d) 0 (m + 2) (k - 1)
    rw [show m + 2 + (k - 1) = m + k + 1 by omega,
      Classical.volume_openCube_side (0 : Vec d) (r := (3 : ℝ) ^ (m + 2)) (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at h
    change (volume I).toReal = _ at h
    rw [h, mul_div_cancel_right₀ _ (by positivity)]
    exact pow_le_pow_left₀ (by positivity) (zpow_le_zpow_right₀ (by norm_num) (by omega)) _
  have hM₂ : ∑ l ∈ S, M₂ l ≤ ENNReal.ofReal (c * K * T) := by
    have h := dirichlet_sum_patch_moment S (mul_nonneg (by positivity : 0 ≤ (29 : ℝ) ^ d) hK.le)
      hT hD hE (Filter.Eventually.of_forall fun ω => ?_)
    · refine h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hT))
      have hc' : Real.sqrt ((S.card : ℝ) * ((29 : ℝ) ^ d * K)) ≤ c * K := by
        calc
          _ ≤ Real.sqrt (((7 : ℝ) ^ d * K) * ((29 : ℝ) ^ d * K)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hSc (by positivity))
          _ = c * K := by
            rw [show ((7 : ℝ) ^ d * K) * ((29 : ℝ) ^ d * K) =
              ((7 : ℝ) ^ d * (29 : ℝ) ^ d) * K ^ 2 by ring, Real.sqrt_mul (by positivity),
              Real.sqrt_sq hK.le]
      exact hc'
    · let u' := (u ω).restrict (Resolvent.killed_openCube_domain (0 : Vec d) _).isOpen hIQ
      have h := dirichlet_sum_patch_energy_sq S m (dirichlet_cell_volume_positive (0 : Vec d) _) u'
        ν.2.le hs hVI
      exact h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hvol (by positivity)) (sq_nonneg _))
  have hM₂t (l) (hl : l ∈ S) : M₂ l < ⊤ :=
    ((Finset.single_le_sum (f := M₂) (fun _ _ => zero_le) hl).trans hM₂).trans_lt ENNReal.ofReal_lt_top
  have hφB (l) (x) : ‖φ l x‖ ≤ Cψ * Cχ := by
    change ‖ψ x * χ (x - z l)‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (dirichlet_bump_pointwise hCψ.le hψ x).1
      (dirichlet_bump_pointwise hCχ.le hχ (x - z l)).1 (abs_nonneg _) hCψ.le
  have ht (l) := dirichlet_bump_product_test (by omega : 0 ≤ k) hCψ.le hCχ.le hψ hχ (z l)
  have hpatch (l) (hl : l ∈ S) : Integrable (e l) P.toMeasure ∧
      ENNReal.ofReal |(∫ ω, e l ω ∂P.toMeasure)| ≤
        (ENNReal.ofReal (L * s * b) * localPairingFourthMoment hP Creg m ν) * M₂ l := by
    have hV := Resolvent.killed_openCube_domain (z l) ((3 : ℝ) ^ (m + 2))
    let u' (ω) := (u ω).restrict hV.isOpen (hVQ l hl)
    let v' (ω) := (v ω).restrict hV.isOpen (hVQ l hl)
    let : IsFiniteMeasure (volumeMeasureOn (J l)) :=
      (Resolvent.killed_openCube_domain (z l) ((3 : ℝ) ^ m)).isFiniteMeasure_restrict_volume
    have hme : AEStronglyMeasurable (e l) P.toMeasure :=
      (aemeasurable_const.mul (ae_dirichlet_pairing_measurable ((hJV l).trans (hVQ l hl))
        hG hH hg hh (ht l).1.continuous.measurable (by positivity) (hφB l))).aestronglyMeasurable
    obtain ⟨R, hRm, hRn, hlocal⟩ := Hlocal γ hγ hsmall P hP ν m (z l)
    obtain ⟨Y, hYm, hYn, hYe⟩ := Hv (z l) ((hS l).mp hl)
    have hloc : ∀ᵐ ω ∂P.toMeasure, _ := hlocal.and (hsol.and hYe)
    have hh := dirichlet_patch_error hP Creg hβ₀ hβ ν m (z l) adjoint u' v' (φ l) L B M
      hL.le hB.le hM.le (ht l).1 (ht l).2.1 (ht l).2.2.1 (ht l).2.2.2 hme (hD l hl) (hM₂t l hl)
      R Y hRm.aemeasurable hYm hRn hYn (by
        filter_upwards [hloc] with ω ⟨⟨_, hR⟩, ⟨hu, hv⟩, hY⟩
        have hu' := isDivFormWeakSolutionOn_restrict hV.isOpen (hVQ l hl) hu
        have hv' := isDivFormWeakSolutionOn_restrict hV.isOpen (hVQ l hl) hv
        obtain ⟨a, ha, hNa⟩ := hR adjoint (u' ω) hu'
        obtain ⟨b, hb, hNb⟩ := hR (!adjoint) (v' ω) hv'
        exact ⟨hu', hv', a, b, ha, hb,
          hNa.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal (le_abs_self _)) _),
          hNb.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal (hY.trans (le_abs_self _))) _)⟩)
    refine ⟨hh.1, ?_⟩
    rw [show L * s * b = L * s * M ^ (1 / 16 : ℝ) * (M ^ (1 / 16 : ℝ) * B) by
      dsimp only [b]; ring]
    exact hh.2
  have hfe : f = fun ω => K⁻¹ * ∑ l ∈ S, e l ω := by
    funext ω
    have ha := dirichlet_patch_average S m k z ψ φ
      (fun x => vecDot ((u ω).grad x) ((v ω).grad x))
      (by
        intro x hx
        by_contra! hne
        have hw : x ∈ W := hψ.2.2.1 (subset_tsupport _ hne)
        apply hx
        intro i hi
        have hh := hw i hi
        change 0 - (2 / 3 * (3 : ℝ) ^ (m + k)) / 2 < x i ∧
          x i < 0 + (2 / 3 * (3 : ℝ) ^ (m + k)) / 2 at hh
        change 0 - (3 : ℝ) ^ (m + k) / 2 < x i ∧ x i < 0 + (3 : ℝ) ^ (m + k) / 2
        have hp : 0 < (3 : ℝ) ^ (m + k) := by positivity
        exact ⟨by linarith only [hh.1, hp], by linarith only [hh.2, hp]⟩)
      (fun l _ x hx => Function.notMem_support.mp fun hx' => hx ((ht l).2.2.1 (subset_tsupport _ hx')))
      (fun x => (dirichlet_bump_product_partition S hψ hχ (fun l => (hS l).mpr) x).symm)
      (fun l hl => dirichlet_pair_space_integrable ((hJV l).trans (hVQ l hl)) (u ω) (v ω)
        (ht l).1.continuous.measurable (hφB l))
    change ν.1 * volumeAverage U _ = K⁻¹ * ∑ l ∈ S, e l ω
    rw [ha, ← Finset.mul_sum]
    ring
  rw [hfe]
  refine ⟨(integrable_finsetSum S fun l hl => (hpatch l hl).1).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum S (fun l hl => (hpatch l hl).1), abs_mul,
    abs_of_nonneg (inv_nonneg.mpr hK.le), ENNReal.ofReal_mul (inv_nonneg.mpr hK.le)]
  calc
    _ ≤ ENNReal.ofReal K⁻¹ * (∑ l ∈ S, ENNReal.ofReal |(∫ ω, e l ω ∂P.toMeasure)|) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)) _
    _ ≤ ENNReal.ofReal K⁻¹ * ((ENNReal.ofReal (L * s * b) * localPairingFourthMoment hP Creg m ν) *
      ∑ l ∈ S, M₂ l) := by
      apply mul_le_mul_right
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun l hl => (hpatch l hl).2
    _ ≤ ENNReal.ofReal K⁻¹ * ((ENNReal.ofReal (L * s * b) * localPairingFourthMoment hP Creg m ν) *
      ENNReal.ofReal (c * K * T)) := mul_le_mul_right (mul_le_mul_right hM₂ _) _
    _ = _ := by
      rw [show ENNReal.ofReal K⁻¹ * ((ENNReal.ofReal (L * s * b) * localPairingFourthMoment hP Creg m ν) *
          ENNReal.ofReal (c * K * T)) =
          ((ENNReal.ofReal K⁻¹ * ENNReal.ofReal (L * s * b)) * ENNReal.ofReal (c * K * T)) *
            localPairingFourthMoment hP Creg m ν by ac_rfl,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hK.le), ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      dsimp only [C]
      field_simp

end SpontaneousStochasticity.Dirmean
