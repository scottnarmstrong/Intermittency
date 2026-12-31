module

public import AnomalousScaling.Root.Moments.Centre
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import Algsuperdiff.Section3.Annealed.RunningDiffusivity.Definition
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import AnomalousScaling.Root.Moments.Infrared
import AnomalousScaling.Root.Moments.Levels
import AnomalousScaling.Root.Moments.Ultraviolet
import AnomalousScaling.Common.Range.Arithmetic
import Algsuperdiff.Section3.Provider.Orlicz.TwoTermCalculus
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Moments of the error near a root

AZ Lemma l.root.moments, sections/07-root.tex:229–258. The constants controlling
the moment order are chosen before the range parameter and its threshold.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Root

private theorem rootMoment_from_square {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ≥0∞} (hX : Measurable X)
    {q r C γ D : ℝ} (hqr : q ≤ 2 * r) (hrq : r ≤ q) (hr : 0 ≤ r)
    (hC : 0 ≤ C) (hγ : 0 ≤ γ) (hD : 0 ≤ D)
    (hSq : eLpNorm (fun ω ↦ X ω ^ 2) (ENNReal.ofReal r) μ ≤
      ENNReal.ofReal (C * r * γ * (D ^ 2 + γ))) :
    eLpNorm X (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (Real.sqrt C * Real.sqrt (q * γ) * (D + Real.sqrt γ)) := by
  have he (z : ℝ≥0∞) : z ^ (2 : ℝ) = z ^ (2 : ℕ) := ENNReal.rpow_natCast z 2
  have hpow : eLpNorm (fun ω ↦ X ω ^ 2) (ENNReal.ofReal r) μ =
      eLpNorm X (ENNReal.ofReal (2 * r)) μ ^ 2 := by
    simpa only [enorm_eq_self, he, ← ENNReal.ofReal_mul hr, mul_comm r (2 : ℝ)] using
      eLpNorm_enorm_rpow (μ := μ) (p := ENNReal.ofReal r) X hX.aestronglyMeasurable
        (by norm_num : (0 : ℝ) < 2)
  rw [hpow] at hSq
  let T := Real.sqrt C * Real.sqrt (q * γ) * (D + Real.sqrt γ)
  have hq : 0 ≤ q := hr.trans hrq
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hbound : C * r * γ * (D ^ 2 + γ) ≤ T ^ 2 := by
    have hprod := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrq hC) hγ
    have hcross : 0 ≤ 2 * D * Real.sqrt γ := by positivity
    have hpoly : D ^ 2 + γ ≤ (D + Real.sqrt γ) ^ 2 := by
      nlinarith only [Real.sq_sqrt hγ, hcross]
    dsimp only [T]
    rw [mul_pow, mul_pow, Real.sq_sqrt hC, Real.sq_sqrt (mul_nonneg hq hγ), ← mul_assoc C]
    exact mul_le_mul hprod hpoly (by positivity) (by positivity)
  have h := hSq.trans (ENNReal.ofReal_le_ofReal hbound)
  rw [ENNReal.ofReal_pow hT] at h
  have hroot := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
  simp only [← he, ENNReal.rpow_rpow_inv (by norm_num : (2 : ℝ) ≠ 0)] at hroot
  exact (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hqr)).trans hroot

private theorem rootMoment_order {A γ q r : ℝ} {d N t h : ℕ}
    (hA : 0 < A) (hγ : 0 < γ) (hh : 1 ≤ h) (ht : t ≤ N * h + 10)
    (hrq : r ≤ q) (hqγ : q * γ ≤ (4 * A)⁻¹)
    (hhγ : γ * h ≤ (4 * A * (d + 1) * (N + 10))⁻¹) :
    2 * (r + d * t) ≤ (A * γ)⁻¹ := by
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have ht' : (t : ℝ) ≤ (N + 10) * (h : ℝ) := by
    have he : (t : ℝ) ≤ (N : ℝ) * h + 10 := by exact_mod_cast ht
    linarith only [he, hh']
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hg : (d : ℝ) * t * γ ≤ (4 * A)⁻¹ := by
    calc
      _ ≤ ((d : ℝ) + 1) * ((N : ℝ) + 10) * (γ * h) := by
        have he := mul_le_mul_of_nonneg_right
          (mul_le_mul (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)) ht'
            (Nat.cast_nonneg _) (by positivity : 0 ≤ (d : ℝ) + 1)) hγ.le
        convert he using 1
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hhγ (by positivity)).trans_eq (by field_simp)
  have hrγ := (mul_le_mul_of_nonneg_right hrq hγ.le).trans hqγ
  rw [← one_div, le_div_iff₀ (mul_pos hA hγ)]
  have he := mul_le_mul_of_nonneg_left (add_le_add hrγ hg) (show 0 ≤ 2 * A by positivity)
  have hx : (2 * A) * ((4 * A)⁻¹ + (4 * A)⁻¹) = 1 := by field_simp; ring
  rw [hx] at he
  convert he using 1
  ring

/-- **l.root.moments** (07:229–234), for the reference index s₀ and scale span N_* fixed
in the data ordering of Appendix A. The moment is the extended nonnegative L^q norm. -/
theorem l_root_moments (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ Chom₀ : ℝ, 8 ≤ Chom₀ ∧ ∀ Chom : ℝ, Chom₀ ≤ Chom →
      ∀ (Nstar : ℕ) (s₀ : ℝ), s₀ ∈ Set.Ioc 0 (1 / 32) →
      ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
        ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ : ℝ, γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
          ∀ (γ p : ℝ), (γ, p) ∈ admissibleRange κ c γ₀ →
            ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
              ∀ (R : Mat d), R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
                ∀ (x : Vec d) (i L : ℤ), i - L ≤ (Nstar : ℤ) * blockLength κ γ + 10 →
                  ∀ s ∈ Set.Icc s₀ (1 / 4), ∀ q ∈ Set.Icc 1 (c₀ / γ),
                    let t := max (0 : ℝ) ((i : ℝ) - L)
                    let c_s := min s (2 * Chom * Real.log 3)⁻¹
                    eLpNorm (fun ω ↦ ENNReal.ofReal (homogErrorS s R x i
                      (fun z ↦ coeffField M.nu L ω z - rootCutoffShift M.nu R x i L ω)
                      (Annealed.sigmaBar M (min i L)))) (ENNReal.ofReal q) M.P.toMeasure ≤
                      ENNReal.ofReal (C * Real.sqrt (q * γ) *
                        ((1 + t) * (3 : ℝ) ^ (-c_s * t) + Real.sqrt γ)) := by
  obtain ⟨Chom₀, AI, γI, hChom₀, hAI, hγI, hir⟩ := rootMoment_infrared_sq d cstar hcstar.1
  refine ⟨Chom₀, hChom₀, fun Chom hChom Nstar s₀ hs₀ ↦ ?_⟩
  obtain ⟨CI, hCI, hIR⟩ := hir s₀ hs₀.1 hs₀.2
  obtain ⟨CU, AU, γU, hCU, hAU, hγU, hUV⟩ :=
    rootMoment_ultraviolet d hd cstar hcstar.1 hs₀.1 hs₀.2
  let A := max AI AU
  have hA := hAI.trans (le_max_left AI AU)
  have hA0 := zero_lt_one.trans_le hA
  let C := max CU (Real.sqrt CI)
  let c₀ := (4 * A)⁻¹
  have hc₀ : c₀ ∈ Set.Ioc 0 1 := ⟨by dsimp only [c₀]; positivity,
    inv_le_one_of_one_le₀ (by linarith only [hA] : 1 ≤ 4 * A)⟩
  obtain ⟨δ, hδ, hδtop, hδγ⟩ := Range.exists_block_length_threshold hκ.1 0
    (by norm_num : (0 : ℝ) < 1) 1
    (show 0 < (4 * A * ((d : ℝ) + 1) * ((Nstar : ℝ) + 10))⁻¹ by positivity)
  let γ₀ := min δ (min γI (min γU (min (s₀ / 16) (2 * A)⁻¹)))
  have hγ₀ : γ₀ ∈ Set.Ioc 0 (1 / 256) :=
    ⟨lt_min hδ (lt_min hγI.1 (lt_min hγU.1 (lt_min (div_pos hs₀.1 (by norm_num))
      (inv_pos.mpr (by positivity))))), (min_le_left _ _).trans hδtop⟩
  refine ⟨C, c₀, hCU.trans (le_max_left _ _), hc₀, fun c _ ↦ ⟨γ₀, hγ₀, ?_⟩⟩
  intro γ p hRange M hM hrot R hR x i L hiL s hs q hq t cs
  have hγ : 0 < γ := hRange.1
  have hγmax : γ ≤ γ₀ := hRange.2.1
  have hqγ : q * γ ≤ c₀ := (le_div_iff₀ hγ).1 hq.2
  have hγA : γ ≤ (2 * A)⁻¹ := hγmax.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  rcases le_or_gt i L with hi | hi
  · have hγU' := hγmax.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
    have hAUγ : q ≤ (AU * γ)⁻¹ := by
      rw [← one_div, le_div_iff₀ (mul_pos (zero_lt_one.trans_le hAU) hγ), ← mul_left_comm]
      calc
        _ ≤ A * c₀ := mul_le_mul (le_max_right _ _) hqγ (mul_nonneg (zero_le_one.trans hq.1) hγ.le) hA0.le
        _ ≤ 1 := by dsimp only [c₀]; rw [mul_inv_le_iff₀ (by positivity)]; linarith only [hA]
    have h := hUV γ M hM hrot hγU' i L hi s hs R hR x q hq.1 hAUγ
    rw [min_eq_left hi]
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have ht : t = 0 := max_eq_left (sub_nonpos.mpr (Int.cast_le.mpr hi))
    rw [ht, mul_zero, Real.rpow_zero, add_zero, one_mul]
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)).trans
      (le_mul_of_one_le_right (by positivity : 0 ≤ C * Real.sqrt (q * γ))
        (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
  · let n := (i - L).toNat
    have hn : i - (n : ℤ) = L := by dsimp only [n]; omega
    have ht : t = (n : ℝ) := by
      dsimp only [t, n]
      rw [max_eq_right (sub_nonneg.mpr (Int.cast_le.mpr hi.le)), ← Int.cast_sub, ← Int.cast_natCast,
        Int.toNat_of_nonneg (by omega)]
    let h := (blockLength κ γ).toNat
    have hnon : 0 ≤ blockLength κ γ :=
      Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _))
    have hh : (h : ℤ) = blockLength κ γ := Int.toNat_of_nonneg hnon
    have hh4 := Range.four_le_block_length hγ (hγmax.trans hγ₀.2) hκ.1 hh
    have hspan : n ≤ Nstar * h + 10 := by
      have hh' : (n : ℤ) ≤ (Nstar : ℤ) * h + 10 := by rw [hh]; omega
      exact_mod_cast hh'
    have hγδ := hγmax.trans (min_le_left _ _)
    have hweight := (hδγ γ hγ hγδ h hh).2
    rw [Real.rpow_one, Real.rpow_one] at hweight
    let r := max 1 (q / 2)
    have hr : 1 ≤ r := le_max_left _ _
    have hrq : r ≤ q := max_le hq.1 (by linarith only [hq.1])
    have hqr : q ≤ 2 * r := by
      have := le_max_right 1 (q / 2)
      linarith only [this]
    have hcap := rootMoment_order hA0 hγ (show 1 ≤ h by omega) hspan hrq hqγ hweight
    have hcapI := hcap.trans (inv_anti₀ (mul_pos (zero_lt_one.trans_le hAI) hγ)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hγ.le))
    have hγI' := hγmax.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hγs : 16 * γ ≤ s₀ := by
      have h := hγmax.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
      linarith only [h]
    have hγIcap : AI * γ ≤ 1 / 2 := by
      calc
        _ ≤ A * (2 * A)⁻¹ := mul_le_mul (le_max_left _ _) hγA hγ.le hA0.le
        _ = _ := by field_simp [hA0.ne']; exact div_self hA0.ne'
    have h := hIR γ M hM hrot hγI' hγs hγIcap i n s hs R hR x r hr hcapI
    let σ : ℝ := Annealed.sigmaBar M L
    let X (ω : Cutoff.ShellSeq d) := ENNReal.ofReal
      (homogErrorS s R x i (coeffField M.nu L ω).toFun σ)
    let cs₀ := min s (2 * Chom₀ * Real.log 3)⁻¹
    let D := (1 + (n : ℝ)) * (3 : ℝ) ^ (-cs₀ * n)
    have hDsq : D ^ 2 = (1 + (n : ℝ)) ^ 2 * (3 : ℝ) ^ (-2 * cs₀ * n) := by
      dsimp only [D]
      rw [mul_pow, ← Real.rpow_natCast ((3 : ℝ) ^ (-cs₀ * (n : ℝ))) 2, ← Real.rpow_mul three_pos.le]
      congr 2
      ring
    have hX : Measurable X := ENNReal.measurable_ofReal.comp
      (measurable_rootHomogError M hR x i L (hs₀.1.trans_le hs.1)
        (Provider.Orlicz.sigmaBar_pos M L))
    have hSq : eLpNorm (fun ω ↦ X ω ^ 2) (ENNReal.ofReal r) M.P.toMeasure ≤
        ENNReal.ofReal (CI * r * γ * (D ^ 2 + γ)) := by
      dsimp only at h
      rw [hn] at h
      rw [hDsq]
      exact h
    have hm := rootMoment_from_square hX hqr hrq (zero_le_one.trans hr)
      (zero_le_one.trans hCI) hγ.le (by dsimp only [D]; positivity) hSq
    have ho : (fun ω ↦ ENNReal.ofReal (homogErrorS s R x i
        (fun z ↦ coeffField M.nu L ω z - rootCutoffShift M.nu R x i L ω) σ)) = X := by
      funext ω
      dsimp only [rootCutoffShift, X]
      rw [ite_eq_right (not_le.mpr hi)]
      simp only [sub_zero]
    have hcs : cs ≤ cs₀ := min_le_min le_rfl (inv_anti₀
      (mul_pos (by linarith only [hChom₀]) (Real.log_pos (by norm_num))) (by gcongr))
    have hD : D ≤ (1 + (n : ℝ)) * (3 : ℝ) ^ (-cs * n) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right (neg_le_neg hcs) (Nat.cast_nonneg _))) (by positivity)
    rw [min_eq_right hi.le, ho, ht]
    exact hm.trans (ENNReal.ofReal_le_ofReal (mul_le_mul
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
      (add_le_add_left hD _) (by dsimp only [D]; positivity)
      (mul_nonneg (hCU.trans' zero_le_one |>.trans (le_max_left _ _)) (Real.sqrt_nonneg _))))

end AnomalousScaling.Root
