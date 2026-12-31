module

public import AnomalousScaling.LocalStability.Exact.Adjoint
public import AnomalousScaling.LocalStability.Defs.Quantities
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
import AnomalousScaling.LocalStability.Est.Diffusivity
import AnomalousScaling.LocalStability.Pairings.Energy
import AnomalousScaling.LocalStability.Pairings.Geometry
import AnomalousScaling.Prelim.Compare.OffGrid

/-!
# The energy bound for the far adjoint

Bounded overlap turns the Whitney sum into the energy in any containing neighbourhood.
The exact adjoint energies then give the deterministic cap in AZ
`sections/12-local-stability.tex:359`.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form Metric
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.LocalStability.Whitney
open scoped ENNReal

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

private theorem far_patchDiffusivity_nonneg (M : ABKModel d) (W' : Set (Vec d)) (L' : ℤ)
    (ω : ℤ → ShellField d) (x : Vec d)
    [Decidable (Cutoff.LowerTailGood ω ∧ x ∈ patch W' L')] :
    0 ≤ if Cutoff.LowerTailGood ω ∧ x ∈ patch W' L' then
      interpDiffusivity (sigmaBar M) (localScale W' L' x) else M.nu := by
  split_ifs
  · set t := localScale W' L' x
    have h₀ : 0 ≤ t - ⌊t⌋ := sub_nonneg.2 (Int.floor_le _)
    have h₁ : t - ⌊t⌋ ≤ 1 := by linarith only [Int.lt_floor_add_one t]
    unfold interpDiffusivity
    have heq : sigmaBar M ⌊t⌋ + (t - ⌊t⌋) * (sigmaBar M (⌊t⌋ + 1) - sigmaBar M ⌊t⌋) =
        (1 - (t - ⌊t⌋)) * sigmaBar M ⌊t⌋ + (t - ⌊t⌋) * sigmaBar M (⌊t⌋ + 1) := by ring
    rw [heq]
    exact add_nonneg
      (mul_nonneg (sub_nonneg.2 h₁) (Annealed.sigmaBar M ⌊t⌋).2.le)
      (mul_nonneg h₀ (Annealed.sigmaBar M (⌊t⌋ + 1)).2.le)
  · exact M.nu_pos.le

private theorem far_quadratic_nonneg (M : ABKModel d) (W' : Set (Vec d)) (L' L : ℤ)
    (ω : ℤ → ShellField d) (x v : Vec d) :
    0 ≤ vecDot v (matVecMul (patchCoeff M.nu (sigmaBar M) W' L' L ω x) v) := by
  classical
  rw [vecDot_patchCoeff]
  exact mul_nonneg (far_patchDiffusivity_nonneg M W' L' ω x) (vecNormSq_nonneg _)

/-- The weighted Whitney energy is controlled by the modified-field energy on any
measurable set containing the patch. -/
theorem exists_loc_farEnergySq_le_energy (d : ℕ) [NeZero d] {cstar : ℝ} (hc : 0 < cstar) :
    ∃ C γ₀ : ℝ, 0 ≤ C ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ (z' : Vec d) (L' L : ℤ) (ω : ℤ → ShellField d), Cutoff.LowerTailGood ω →
      ∀ (S : Set (Vec d)), patch (cube z' L') L' ⊆ S →
      ∀ D : Vec d → Vec d,
        let a := patchCoeff M.nu (sigmaBar M) (cube z' L') L' L ω
        let e := fun x ↦ vecDot (D x) (matVecMul (a x) (D x))
        IntegrableOn e S →
        farEnergySq (sigmaBar M) (cube z' L') L' D ≤
          ENNReal.ofReal (C * (sigmaBar M L' * (volume (cube z' L')).toReal) * ∫ x in S, e x) := by
  obtain ⟨K, hov⟩ := pairings_exists_tsum_lintegral_le d
  obtain ⟨_, γ₀, _, hγ₀, hpatch⟩ := exists_interpDiffusivity_patch_bounds d hc
  refine ⟨2 * K, γ₀, by positivity, hγ₀, ?_⟩
  intro γ M hM hγ z' L' L ω hω S hNS D a e he
  let W' := cube z' L'
  let N := patch W' L'
  let A := sigmaBar M L' * (volume W').toReal
  have hA : 0 ≤ A := mul_nonneg (Annealed.sigmaBar M L').2.le ENNReal.toReal_nonneg
  have he₀ (x : Vec d) : 0 ≤ e x := far_quadratic_nonneg M W' L' L ω x (D x)
  have hp (Q : whitneyCubes W' L') : dilatedCube 5 Q.1 ⊆ dilatedCube 9 Q.1 :=
    dilatedCube_mono Q.1 (by norm_num)
  have hlow (Q : whitneyCubes W' L') (x : Vec d) (hx : x ∈ dilatedCube 5 Q.1) :
      sigmaBar M (Q.1.scale + 2) * vecNormSq (D x) ≤ 2 * e x := by
    classical
    have hx9 := hp Q hx
    rw [show (9 : ℝ) = 3 ^ (2 : ℤ) by norm_num, dilatedCube_zpow_eq_cube] at hx9
    have hxN := ((locEst_localScale Q.2).1 x hx9).1
    have h := (((hpatch γ M hM hγ W' L' Q.1 Q.2).1 x hx9).2).1
    change _ ≤ 2 * vecDot (D x) (matVecMul (a x) (D x))
    rw [vecDot_patchCoeff, ite_eq_left ⟨hω, hxN⟩, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀' two_pos).1 h) (vecNormSq_nonneg _)
  have hterm (Q : whitneyCubes W' L') :
      ENNReal.ofReal (cubeVolume Q.1) *
        (⨍⁻ x in dilatedCube 5 Q.1,
          ENNReal.ofReal (sigmaBar M (Q.1.scale + 2) * vecNormSq (D x)) ∂volume) ≤
      2 * ∫⁻ x in dilatedCube 5 Q.1, ENNReal.ofReal (e x) := by
    have hv (Q : TriadicCube d) : (volume (openCubeSet Q)).toReal = cubeVolume Q := by
      have hh := dilatedCube_zpow_eq_cube Q 0
      rw [zpow_zero, dilatedCube_one, add_zero, ← compare_rotCube_one] at hh
      rw [hh, volume_toReal_rotCube (one_mem _)]
      rfl
    have hsub : openCubeSet Q.1 ⊆ dilatedCube 5 Q.1 :=
      dilatedCube_one Q.1 ▸ dilatedCube_mono Q.1 (by norm_num)
    have hvol : ENNReal.ofReal (cubeVolume Q.1) ≤ volume (dilatedCube 5 Q.1) := by
      rw [← hv, ENNReal.ofReal_toReal]
      · exact measure_mono hsub
      · exact (measure_mono hsub).trans_lt measure_ball_lt_top |>.ne
    have hmass₀ : volume (dilatedCube 5 Q.1) ≠ 0 :=
      ne_of_gt ((ENNReal.ofReal_pos.2 (cubeVolume_pos Q.1)).trans_le hvol)
    rw [setLAverage_eq, div_eq_mul_inv, mul_comm _ (volume (dilatedCube 5 Q.1))⁻¹, ← mul_assoc]
    have hfactor : ENNReal.ofReal (cubeVolume Q.1) * (volume (dilatedCube 5 Q.1))⁻¹ ≤ 1 :=
      (mul_le_mul_left hvol _).trans_eq (ENNReal.mul_inv_cancel hmass₀ measure_ball_lt_top.ne)
    refine (mul_le_of_le_one_left zero_le hfactor).trans ?_
    rw [← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
    refine setLIntegral_mono' (measurableSet_ball : MeasurableSet (dilatedCube 5 Q.1)) ?_
    intro x hx
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
    exact ENNReal.ofReal_le_ofReal (hlow Q x hx)
  have hsum := (ENNReal.tsum_le_tsum hterm).trans_eq ENNReal.tsum_mul_left
  have hloc := hov W' L' 5 (by norm_num) (fun x ↦ ENNReal.ofReal (e x))
    (he.mono_set hNS).aemeasurable.ennreal_ofReal
  have hmono : (∫⁻ x in N, ENNReal.ofReal (e x)) ≤ ∫⁻ x in S, ENNReal.ofReal (e x) :=
    lintegral_mono' (Measure.restrict_mono hNS le_rfl) le_rfl
  change ENNReal.ofReal A * _ ≤ _
  refine (mul_le_mul_right (hsum.trans (mul_le_mul_right (hloc.trans
    (mul_le_mul_right hmono _)) _)) _).trans_eq ?_
  rw [← ofReal_integral_eq_lintegral_ofReal he (ae_of_all _ he₀),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg K), ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_mul hA]
  congr 1
  ring

/-- The uniform cap on the far-adjoint energy from the two adjoint equations (AZ
`sections/12-local-stability.tex:359`). -/
theorem exists_loc_far_energy_cap (d : ℕ) [NeZero d] {cstar : ℝ} (hc : 0 < cstar) :
    ∃ C γ₀ : ℝ, 0 ≤ C ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ {z z' x₀ : Vec d} {L' L m : ℤ},
        (∃ c > 0, ∀ l, c ≤ sigmaBar M l) → (∃ B, ∀ l ≤ L' + 1, sigmaBar M l ≤ B) →
        L' ≤ L → cube z' L' ⊆ cube z L → cube z L ⊆ cube x₀ m →
        patch (cube z' L') L' ⊆ cube z L →
        ∀ {ω : ℤ → ShellField d}, Cutoff.LowerTailGood ω → ∀ {ζ : Vec d},
        Book.Ch02.vecNorm ζ = 1 →
        ∀ (φ : ZeroTraceSobolev (cube z L)) (φp : ZeroTraceSobolev (cube x₀ m)),
        (∀ t : ZeroTraceSobolev (cube z L),
          ∫ x in cube z L, vecDot (matVecMul
              (matTranspose (patchCoeff M.nu (sigmaBar M) (cube z' L') L' L ω x))
              (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ) x))
            (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient t) x) =
            ∫ x in cube z L, readoutDensity z' L' ζ x * ZeroTraceSobolev.toL2 t x) →
        (∀ t : ZeroTraceSobolev (cube x₀ m),
          ∫ x in cube x₀ m, vecDot (matVecMul
              (matTranspose (patchCoeffFine M.nu (sigmaBar M) (cube z' L') L' L m ω x))
              (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φp) x))
            (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient t) x) =
            ∫ x in cube x₀ m, readoutDensity z' L' ζ x * ZeroTraceSobolev.toL2 t x) →
        farEnergySq (sigmaBar M) (cube z' L') L' (fun x ↦
          hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φp) x -
            hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ) x) ≤ ENNReal.ofReal C := by
  obtain ⟨K, γ₀, hK, hγ₀, hfar⟩ := exists_loc_farEnergySq_le_energy d hc
  refine ⟨8 * K, γ₀, by positivity, hγ₀, ?_⟩
  intro γ M hM hγ z z' x₀ L' L m hlo hhi hL h₁ h₂ hpatch ω hω ζ hζ φ φp hφ hφp
  obtain ⟨he₁, he₂, htotal⟩ :=
    loc_exact_energy M.nu_pos hlo hhi hL h₁ h₂ hω hζ φ φp hφ hφp
  let W := cube z L
  let U := cube x₀ m
  let W' := cube z' L'
  let a := patchCoeff M.nu (sigmaBar M) W' L' L ω
  let ap := patchCoeffFine M.nu (sigmaBar M) W' L' L m ω
  let D₁ : Vec d → Vec d := hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ)
  let D₂ : Vec d → Vec d := hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φp)
  let D : Vec d → Vec d := fun x ↦ D₂ x - D₁ x
  let q (x v : Vec d) := vecDot v (matVecMul (a x) v)
  let A := sigmaBar M L' * (volume W').toReal
  have hA : 0 < A := mul_pos (Annealed.sigmaBar M L').2 (by
    rw [show (volume W').toReal = ((3 : ℝ) ^ L') ^ d by
      rw [show W' = cube z' L' from rfl, ← compare_rotCube_one, volume_toReal_rotCube (one_mem _)]]
    positivity)
  have he₂' : IntegrableOn (fun x ↦ q x (D₂ x)) U := by
    refine he₂.congr ?_
    exact ae_of_all _ fun x ↦ vecDot_patchCoeffFine (D₂ x)
  have hD₁ : MemLp D₁ 2 (volume.restrict W) := Lp.memLp _
  have hD₂ : MemLp D₂ 2 (volume.restrict U) := Lp.memLp _
  have hD : MemLp D 2 (volume.restrict W) :=
    (hD₂.mono_measure (Measure.restrict_mono h₂ le_rfl)).sub hD₁
  have ha := isUniformlyElliptic_patchCoeff M.nu_pos hlo hhi (cube_isDomain z L).2.1
    (W' := W') (L := L) (ω := ω)
  have he : IntegrableOn (fun x ↦ q x (D x)) W := by
    have hh := integrable_vecDot_matVecMul ha.1 hD hD
    exact hh.congr (ae_of_all _ fun x ↦ vecDot_comm _ _)
  have hq (x : Vec d) : q x (D x) ≤ 2 * q x (D₁ x) + 2 * q x (D₂ x) := by
    classical
    let s := if Cutoff.LowerTailGood ω ∧ x ∈ patch W' L' then
      interpDiffusivity (sigmaBar M) (localScale W' L' x) else M.nu
    have hqeq (v : Vec d) : q x v = s * vecNormSq v := vecDot_patchCoeff v
    have hs : 0 ≤ s := far_patchDiffusivity_nonneg M W' L' ω x
    simp only [hqeq]
    rw [mul_left_comm 2 s, mul_left_comm 2 s, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hs
    unfold vecNormSq vecDot
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    change (D₂ x i - D₁ x i) * (D₂ x i - D₁ x i) ≤
      2 * (D₁ x i * D₁ x i) + 2 * (D₂ x i * D₂ x i)
    nlinarith only [sq_nonneg (D₁ x i + D₂ x i)]
  have he₂mono : (∫ x in W, q x (D₂ x)) ≤ ∫ x in U, q x (D₂ x) :=
    setIntegral_mono_set he₂' (ae_of_all _ fun x ↦ far_quadratic_nonneg M W' L' L ω x _)
      (ae_of_all _ h₂)
  have hen : (∫ x in W, q x (D x)) ≤ 8 * A⁻¹ := by
    have h := setIntegral_mono he ((he₁.const_mul 2).add ((he₂'.mono_set h₂).const_mul 2)) hq
    change (∫ x in W, q x (D x)) ≤ ∫ x in W, 2 * q x (D₁ x) + 2 * q x (D₂ x) at h
    change IntegrableOn (fun x ↦ q x (D₁ x)) W at he₁
    rw [integral_add (he₁.const_mul 2) ((he₂'.mono_set h₂).const_mul 2),
      integral_const_mul, integral_const_mul] at h
    have hcongr : (∫ x in U, q x (D₂ x)) =
        ∫ x in U, vecDot (D₂ x) (matVecMul (ap x) (D₂ x)) :=
      integral_congr_ae (ae_of_all _ fun x ↦ (vecDot_patchCoeffFine (D₂ x)).symm)
    change (∫ x in W, q x (D₁ x)) +
      (∫ x in U, vecDot (D₂ x) (matVecMul (ap x) (D₂ x))) ≤ 4 * A⁻¹ at htotal
    rw [hcongr] at he₂mono
    linarith only [h, he₂mono, htotal]
  refine (hfar γ M hM hγ z' L' L ω hω W hpatch D he).trans (ENNReal.ofReal_le_ofReal ?_)
  change K * A * (∫ x in W, q x (D x)) ≤ 8 * K
  calc
    _ ≤ K * A * (8 * A⁻¹) := mul_le_mul_of_nonneg_left hen (by positivity)
    _ = _ := by field_simp

end AnomalousScaling.LocalStability
