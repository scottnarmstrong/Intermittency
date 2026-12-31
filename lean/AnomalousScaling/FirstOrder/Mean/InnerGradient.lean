module

public import AnomalousScaling.Prelim.Defs.Size
public import AnomalousScaling.Prelim.Defs.Error
public import Algsuperdiff.Section4.Support.Dirichlet
import AnomalousScaling.Fresh.Inner.Cells
import AnomalousScaling.Prelim.Compare.Caccioppoli
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogDet.Energy
import AnomalousScaling.Prelim.HomogDet.Identities
import AnomalousScaling.Prelim.Shared.Ellipticity
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction

/-!
# Deterministic estimate for the mean gradient on the central inner cube

The pointwise inequality of AZ Lemma `l.fo.mean` (source `sections/13-first-order.tex:488–489`).
The forcing index is in the range from Appendix A, where in particular it is at most `1/8`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

private theorem mean_top_le_besov (s : ℝ) (R : Mat d) (x : Vec d) (l : ℤ)
    (F : Vec d → Vec d) :
    ENNReal.ofReal ((3 : ℝ) ^ (s * l) * vecNorm (volumeAverageVec (rotCube R x l) F)) ≤
      besovNegSeminorm s R x l F := by
  unfold besovNegSeminorm
  refine le_trans ?_ (ENNReal.rpow_le_rpow (ENNReal.le_tsum 0) (by norm_num))
  simp only [Nat.cast_zero, sub_zero, AnomalousScaling.Fresh.cellIndex_self_eq_singleton, Set.ncard_singleton,
    Nat.cast_one, div_one, finsum_mem_singleton, Pi.zero_apply, Int.cast_zero,
    show (fun _ : Fin d ↦ (0 : ℝ)) = 0 from rfl, smul_zero, add_zero]
  have hscale : (3 : ℝ) ^ (2 * s * (l : ℝ)) = ((3 : ℝ) ^ (s * (l : ℝ))) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul three_pos.le]
    congr 1
    push_cast
    ring
  rw [← vecNorm_sq_eq_vecNormSq, ← ENNReal.ofReal_mul (by positivity), hscale,
    ← mul_pow, ENNReal.ofReal_pow (mul_nonneg (by positivity) (vecNorm_nonneg _)),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private theorem mean_gradient_energy (d : ℕ) [NeZero d] {s : ℝ} (hs : 0 < s) (hs8 : s ≤ 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : Mat d), R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ (x : Vec d) (l : ℤ) (a : CoeffField d), IsUniformlyElliptic (rotCube R x l) a →
      ∀ ν : ℝ, 0 < ν →
        (∀ᵐ y ∂volume.restrict (rotCube R x l), symmPart (a y) = ν • (1 : Mat d)) →
      ∀ σ : ℝ, 0 < σ → ∀ g : Vec d → Vec d, MemVectorL2 (rotCube R x l) g →
      fracSeminorm s (rotCube R x l) g ≠ ∞ →
      ∀ u : H1Function (rotCube R x l), IsDivFormWeakSolutionOn a (rotCube R x l) u g →
        vecNorm (volumeAverageVec (rotCube R x l) u.grad) ≤
          C * (1 + homogErrorS (s / 8) R x l a σ) *
            ((Real.sqrt σ)⁻¹ * (Real.sqrt ν * Real.sqrt (volumeAverage (rotCube R x l)
              fun y ↦ vecNormSq (u.grad y)))) +
          C * (1 + homogErrorS (s / 8) R x l a σ) ^ 2 *
            (σ⁻¹ * ((3 : ℝ) ^ (s * l) * (fracSeminorm s (rotCube R x l) g).toReal)) := by
  obtain ⟨K, hK, H⟩ := exists_coarsePoincare_forced_rotCube d
  let C₁ := 2 * K * s ^ (-(3 / 2) : ℝ)
  let C₂ := 4 * K * s ^ (-3 : ℝ)
  have hc₁ : 0 < C₁ := by dsimp [C₁]; positivity
  have hc₂ : 0 < C₂ := by dsimp [C₂]; positivity
  refine ⟨max C₁ C₂, hc₁.trans_le (le_max_left _ _),
    fun R hR x l a ha ν hν hsym σ hσ g hg hfin u hu ↦ ?_⟩
  let V := rotCube R x l
  let E := homogErrorS (s / 8) R x l a σ
  have hE0 : 0 ≤ E := homogErrorS_nonneg (by linarith only [hs]) ..
  let lam := lowerEllipticity (s / 2) (.finite 2) R x l a
  obtain ⟨F, hF⟩ := exists_isFamilyOn_rigidPull hR ha
  have hadm : (Ch02.MultiscaleExponent.finite 2).IsAdmissible := by
    norm_num [Ch02.MultiscaleExponent.IsAdmissible]
  have hlam : 0 < lam := by
    dsimp only [lam]
    rw [lowerEllipticity_eq hF]
    exact lambdaSq_pos _ _ (by linarith only [hs]) hadm
  have hLam : 0 ≤ upperEllipticity (s / 2) (.finite 2) R x l a := by
    rw [upperEllipticity_eq hF]
    exact LambdaSq_nonneg _ _ (by linarith only [hs]) hadm
  have h₀ : σ * lam⁻¹ ≤ 4 * (1 + E) ^ 2 := by
    have h := AnomalousScaling.LocalStability.ellipticity_le_of_homogErrorS (r := s / 8) (τ := s / 2)
      (q := 2) (by linarith only [hs]) hσ (.inl ⟨rfl, by linarith only [hs]⟩) R x l a
    exact (le_add_of_nonneg_left (mul_nonneg (inv_nonneg.2 hσ.le) hLam)).trans h
  have h₁ : lam⁻¹ ≤ 4 * (1 + E) ^ 2 * σ⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hσ, mul_comm]
    exact h₀
  have h₂ : lam ^ (-(1 / 2) : ℝ) ≤ 2 * (1 + E) * (Real.sqrt σ)⁻¹ := by
    rw [Real.rpow_neg hlam.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv]
    refine (Real.sqrt_le_sqrt h₁).trans_eq ?_
    have he : 0 ≤ 2 * (1 + E) := by positivity
    rw [show 4 * (1 + E) ^ 2 = (2 * (1 + E)) ^ 2 by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq he, Real.sqrt_inv]
  let X := Real.sqrt ν * Real.sqrt (volumeAverage V fun y ↦ vecNormSq (u.grad y))
  let G := (3 : ℝ) ^ (s * l) * (fracSeminorm s V g).toReal
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have henergy : Real.sqrt (volumeAverage V fun y ↦ vecDot (u.grad y) (matVecMul (a y) (u.grad y))) =
      X := by
    rw [compare_average_energy hsym u.grad, Real.sqrt_mul hν.le]
  have h := (mean_top_le_besov s R x l u.grad).trans
    (H R hR x l a ha s hs (by linarith only [hs8]) g hg hfin u hu).1
  rw [henergy] at h
  have hp : (0 : ℝ) < (3 : ℝ) ^ (s * l) := by positivity
  have h' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
  have havg : vecNorm (volumeAverageVec V u.grad) ≤
      K * s ^ (-(3 / 2) : ℝ) * lam ^ (-(1 / 2) : ℝ) * X +
      K * s ^ (-3 : ℝ) * lam⁻¹ * G := le_of_mul_le_mul_left h' hp
  refine havg.trans (add_le_add ?_ ?_)
  · calc
      _ ≤ K * s ^ (-(3 / 2) : ℝ) * (2 * (1 + E) * (Real.sqrt σ)⁻¹) * X :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (by positivity)) hX
      _ = C₁ * (1 + E) * ((Real.sqrt σ)⁻¹ * X) := by dsimp [C₁]; ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · calc
      _ ≤ K * s ^ (-3 : ℝ) * (4 * (1 + E) ^ 2 * σ⁻¹) * G :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by positivity)) hG
      _ = C₂ * (1 + E) ^ 2 * (σ⁻¹ * G) := by dsimp [C₂]; ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- The deterministic inner-cube estimate in Lemma `l.fo.mean`. The diffusivity at scale `l`
is the comparator, and the bound is formulated in extended reals for a possibly infinite size. -/
theorem exists_mean_gradient_inner_le (d : ℕ) [NeZero d] {s : ℝ} (hs : 0 < s) (hs8 : s ≤ 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : Mat d), R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ (x : Vec d) (l : ℤ) (a : CoeffField d), IsUniformlyElliptic (rotCube R x l) a →
      ∀ ν : ℝ, 0 < ν →
        (∀ᵐ y ∂volume.restrict (rotCube R x l), symmPart (a y) = ν • (1 : Mat d)) →
      ∀ (σbar : ℤ → ℝ), 0 < σbar l → ∀ Cδ : ℝ, 1 ≤ Cδ →
      ∀ g : Vec d → Vec d, MemVectorL2 (rotCube R x l) g →
      ∀ u : H1Function (rotCube R x l), IsDivFormWeakSolutionOn a (rotCube R x l) u g →
        ENNReal.ofReal (vecNorm (volumeAverageVec (rotCube R x (l - 2)) u.grad)) ≤
          ENNReal.ofReal (C * (1 + homogErrorS (s / 8) R x l a (σbar l)) ^ 7) *
            normalizedSize σbar Cδ l (rotCube R x l) u.toFun g := by
  obtain ⟨Cm, hCm, Hm⟩ := mean_gradient_energy d hs hs8
  obtain ⟨Ce, hCe, He⟩ := exists_compare_caccioppoli d hs hs8
  obtain ⟨Ch, hCh, Hh⟩ := fracSeminorm_le_holderHalfSeminorm d
  refine ⟨2 * Cm * Ce * (1 + Ch) + 4 * Cm * Ch, by positivity,
    fun R hR x l a ha ν hν hsym σbar hσ Cδ hδ g hg u hu ↦ ?_⟩
  let V := rotCube R x l
  let I := rotCube R x (l - 2)
  let σ := σbar l
  let E := homogErrorS (s / 8) R x l a σ
  have hspos : 0 < s / 8 := by linarith only [hs]
  have hE : 0 ≤ E := homogErrorS_nonneg hspos ..
  have h1E : 1 ≤ 1 + E := le_add_of_nonneg_right hE
  let Δ := sizeDelta σbar l V g
  let O := cubeOscillation V l u.toFun
  have hO : 0 ≤ O := mul_nonneg (zpow_nonneg three_pos.le _) (Real.sqrt_nonneg _)
  have hδ0 : 0 < Cδ := zero_lt_one.trans_le hδ
  by_cases hfin : Δ = ∞
  · have hnot : ENNReal.ofReal Cδ ≠ 0 := (ENNReal.ofReal_pos.2 hδ0).ne'
    rw [normalizedSize, show sizeDelta σbar l V g = ∞ from hfin,
      ENNReal.mul_top hnot, add_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  have hz : (0 : Fin d → ℤ) ∈ cellIndex d (l - 2) l := by
    change (3 : ℝ) ^ (l - 2) • (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) ∈
      openCubeSet (originCube d l)
    simp only [Pi.zero_apply, Int.cast_zero, show (fun _ : Fin d ↦ (0 : ℝ)) = 0 from rfl, smul_zero,
      mem_openCubeSet_originCube_iff]
    intro i
    have hp : (0 : ℝ) < (3 : ℝ) ^ l := by positivity
    constructor <;> linarith
  have hsub : I ⊆ V := by
    simpa only [Nat.cast_ofNat, Pi.zero_apply, Int.cast_zero,
      show (fun _ : Fin d ↦ (0 : ℝ)) = 0 from rfl, smul_zero, add_zero]
      using rotCube_subcube_subset R x (n := 2) hz
  have hEI : homogErrorS (s / 8) R x (l - 2) a σ ≤ 2 * E := by
    have h := homogErrorS_subcube_le hR ha hspos hσ 2 hz
    simp only [Nat.cast_ofNat, Pi.zero_apply, Int.cast_zero,
      show (fun _ : Fin d ↦ (0 : ℝ)) = 0 from rfl, smul_zero, add_zero] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hE)
    calc
      _ ≤ (3 : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hs8])
      _ ≤ 2 := by rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_iff.2 (by norm_num)
  have hΔ (k : ℤ) (hk : k ≤ l) (hV : rotCube R x k ⊆ V) :
      fracSeminorm s (rotCube R x k) g ≠ ∞ ∧
      σ⁻¹ * ((3 : ℝ) ^ (s * k) * (fracSeminorm s (rotCube R x k) g).toReal) ≤ Ch * Δ.toReal := by
    let A := σ⁻¹ * (3 : ℝ) ^ (s * (k : ℝ))
    have hA : 0 < A := by dsimp [A]; positivity
    have h := Hh s ⟨hs, hs8.trans (by norm_num)⟩ R hR x k g
    have hscaled := calc
      ENNReal.ofReal A * fracSeminorm s (rotCube R x k) g ≤
          ENNReal.ofReal A * (ENNReal.ofReal (Ch * (3 : ℝ) ^ ((1 / 2 - s) * (k : ℝ))) *
            holderHalfSeminorm (rotCube R x k) g) := mul_le_mul' le_rfl h
      _ ≤ ENNReal.ofReal Ch * Δ := by
        dsimp only [Δ, sizeDelta]
        simp only [← mul_assoc, ← ENNReal.ofReal_mul hA.le, ← ENNReal.ofReal_mul hCh.le]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (holderHalfSeminorm_mono hV g)
        calc
          _ = Ch * (σ⁻¹ * (3 : ℝ) ^ ((k : ℝ) / 2)) := by
            dsimp [A]
            rw [show (k : ℝ) / 2 = s * k + (1 / 2 - s) * k by ring, Real.rpow_add three_pos]
            ring
          _ ≤ Ch * (σ⁻¹ * (3 : ℝ) ^ ((l : ℝ) / 2)) := by
            apply mul_le_mul_of_nonneg_left _ hCh.le
            apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hσ.le)
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            exact div_le_div_of_nonneg_right (by exact_mod_cast hk) (by norm_num)
          _ = _ := by dsimp [σ]; ring
    have htop : (ENNReal.ofReal A * fracSeminorm s (rotCube R x k) g) ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hscaled
    refine ⟨fun hk' ↦ htop (hk' ▸ ENNReal.mul_top (ENNReal.ofReal_pos.2 hA).ne'), ?_⟩
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hscaled
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hA.le,
      ENNReal.toReal_ofReal hCh.le] at hh
    simpa only [A, mul_assoc] using hh
  have hGV := hΔ l le_rfl (Set.Subset.rfl : V ⊆ V)
  have hGI := hΔ (l - 2) (by omega) hsub
  have hIo := (rotCube_isDomain hR x (l - 2)).1
  let uI := u.restrict hIo hsub
  have hsol := Algsuperdiff.Section4.Provider.ExcessDecay.isDivFormWeakSolutionOn_restrict hIo hsub hu
  have hgI : MemVectorL2 I g := hg.mono_measure (Measure.restrict_mono hsub le_rfl)
  let X := (Real.sqrt σ)⁻¹ * (Real.sqrt ν * Real.sqrt (volumeAverage I fun y ↦ vecNormSq (u.grad y)))
  have hX0 : 0 ≤ X := by dsimp [X]; positivity
  have hX : X ≤ Ce * (1 + E) ^ 6 * (O + Ch * Δ.toReal) := by
    refine (He R hR x l a ha ν hν hsym σ hσ g hg hGV.1 u hu x (fun j ↦ ?_)).trans ?_
    · rw [sub_self, abs_zero]; positivity
    · exact mul_le_mul_of_nonneg_left (add_le_add_right hGV.2 O) (by positivity)
  have hM := Hm R hR x (l - 2) a (compare_isUniformlyElliptic_mono ha hsub) ν hν
    (ae_restrict_of_ae_restrict_of_subset hsub hsym) σ hσ g hgI hGI.1 uI hsol
  change vecNorm (volumeAverageVec I u.grad) ≤ _ at hM
  have hInner : 1 + homogErrorS (s / 8) R x (l - 2) a σ ≤ 2 * (1 + E) := by
    linarith only [hEI]
  have hnon : 0 ≤ 1 + homogErrorS (s / 8) R x (l - 2) a σ :=
    add_nonneg zero_le_one (homogErrorS_nonneg hspos ..)
  have hB := calc
    vecNorm (volumeAverageVec I u.grad) ≤
        Cm * (2 * (1 + E)) * (Ce * (1 + E) ^ 6 * (O + Ch * Δ.toReal)) +
        Cm * (2 * (1 + E)) ^ 2 * (Ch * Δ.toReal) := by
      refine hM.trans (add_le_add ?_ ?_)
      · exact mul_le_mul (mul_le_mul_of_nonneg_left hInner hCm.le) hX hX0 (by positivity)
      · exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnon hInner 2) hCm.le)
          hGI.2 (by positivity) (by positivity)
    _ = (2 * Cm * Ce) * (1 + E) ^ 7 * (O + Ch * Δ.toReal) +
        (4 * Cm * Ch) * (1 + E) ^ 2 * Δ.toReal := by ring
    _ ≤ (2 * Cm * Ce * (1 + Ch) + 4 * Cm * Ch) * (1 + E) ^ 7 *
        (O + Cδ * Δ.toReal) := by
      rw [add_mul, add_mul]
      refine add_le_add ?_ ?_
      · calc
          _ ≤ (2 * Cm * Ce) * (1 + E) ^ 7 * ((1 + Ch) * (O + Cδ * Δ.toReal)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hΔ' : Δ.toReal ≤ O + Cδ * Δ.toReal :=
              (le_mul_of_one_le_left ENNReal.toReal_nonneg hδ).trans (le_add_of_nonneg_left hO)
            have hO' : O ≤ O + Cδ * Δ.toReal := le_add_of_nonneg_right (by positivity)
            rw [add_mul, one_mul]
            exact add_le_add hO' (mul_le_mul_of_nonneg_left hΔ' hCh.le)
          _ = _ := by ring
      · have hΔ' : Δ.toReal ≤ O + Cδ * Δ.toReal :=
          (le_mul_of_one_le_left ENNReal.toReal_nonneg hδ).trans (le_add_of_nonneg_left hO)
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1E (show (2 : ℕ) ≤ 7 by decide))
            (by positivity)) hΔ' ENNReal.toReal_nonneg (by positivity)
  refine (ENNReal.ofReal_le_ofReal hB).trans_eq ?_
  rw [normalizedSize, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add hO (by positivity),
    ENNReal.ofReal_mul hδ0.le, ENNReal.ofReal_toReal hfin]

end AnomalousScaling.FirstOrder
