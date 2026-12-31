module

public import AnomalousScaling.Prelim.CountGeo.Variables
public import AnomalousScaling.Frozen.Defs.sigmaBar
import AnomalousScaling.Root.Defs.Sigma
import AnomalousScaling.Prelim.Count.Perturbation
import AnomalousScaling.Prelim.CountGeo.ShellBounds
import AnomalousScaling.Prelim.CountGeo.Summation
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Perturb.CubeResponse
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import Algsuperdiff.Section5.Support.SmallGammaRpow

/-!
# Whitney bound for the path error

The two local variables dominate the bad-scale event in
AZ, `sections/05-preliminaries.tex:263–272`.
-/

public section

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling

theorem count_combine_perturbations
    {C K F u v a E B J D J' : ℝ} (hC : 0 < C) (hK : 1 ≤ K) (hF : 1 ≤ F)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 ≤ a) (hu' : u ≤ 1) (hv' : v ≤ 1) (ha' : a ≤ 1)
    (hE : 0 ≤ E) (hB : 0 ≤ B) (hJ : 0 ≤ J) (hD : 0 ≤ D) (hJ' : 0 ≤ J')
    (hEu : E ≤ F * u) (hBv : B ≤ K * F * v)
    (hJB : Real.sqrt J ≤ C * (1 + E + B) ^ 2 * (E + B))
    (hD' : D ≤ K * F ^ 2 * (v + a))
    (hshift : Real.sqrt J' ≤ 2 * (Real.sqrt J + D * Real.sqrt (1 + J))) :
    J' ≤ (3 * (2 * ((1 + 2 * K) * (C * (2 + K) ^ 2 * K) + K)) ^ 2) *
      (u ^ 2 + v ^ 2 + a ^ 2) * F ^ 12 := by
  let A := C * (2 + K) ^ 2 * K
  have hK₀ := zero_le_one.trans hK
  have hF₀ := zero_le_one.trans hF
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hEB : E + B ≤ K * F * (u + v) := by
    have hh := le_mul_of_one_le_left (mul_nonneg hF₀ hu) hK
    nlinarith only [hEu, hBv, hh]
  have hbase : 1 + E + B ≤ (2 + K) * F := by
    have h₁ := hEu.trans (mul_le_of_le_one_right hF₀ hu')
    have h₂ := hBv.trans (mul_le_of_le_one_right (mul_nonneg hK₀ hF₀) hv')
    linarith only [h₁, h₂, hF]
  have hroot : Real.sqrt J ≤ A * F ^ 3 * (u + v) := calc
    _ ≤ C * ((2 + K) * F) ^ 2 * (K * F * (u + v)) := hJB.trans (by gcongr)
    _ = _ := by dsimp [A]; ring
  have hroot' : Real.sqrt (1 + J) ≤ 1 + Real.sqrt J := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [add_sq, Real.sq_sqrt hJ]
    linarith only [Real.sqrt_nonneg J]
  have hD₁ : D ≤ 2 * K * F ^ 2 := hD'.trans (by
    linarith only [mul_le_mul_of_nonneg_left (add_le_add hv' ha')
      (show 0 ≤ K * F ^ 2 by positivity)])
  have hcoef : 1 + D ≤ (1 + 2 * K) * F ^ 2 := by
    linarith only [hD₁, one_le_pow₀ (n := 2) hF]
  have hR : Real.sqrt J' ≤ 2 * ((1 + 2 * K) * A + K) * (u + v + a) * F ^ 6 := by
    have h₁ : (1 + D) * Real.sqrt J ≤ ((1 + 2 * K) * A) * (u + v + a) * F ^ 6 := calc
      _ ≤ ((1 + 2 * K) * F ^ 2) * (A * F ^ 3 * (u + v)) := by gcongr
      _ = ((1 + 2 * K) * A) * (u + v) * F ^ 5 := by ring
      _ ≤ _ := mul_le_mul
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ha) (by positivity))
        (pow_le_pow_right₀ hF (show 5 ≤ 6 by decide)) (by positivity) (by positivity)
    have h₂ : D ≤ K * (u + v + a) * F ^ 6 := hD'.trans (calc
      _ = K * (v + a) * F ^ 2 := by ring
      _ ≤ _ := mul_le_mul
        (mul_le_mul_of_nonneg_left (show v + a ≤ u + v + a by linarith only [hu]) hK₀)
        (pow_le_pow_right₀ hF (show 2 ≤ 6 by decide)) (by positivity) (by positivity))
    calc
      _ ≤ 2 * (Real.sqrt J + D * (1 + Real.sqrt J)) := hshift.trans (by gcongr)
      _ = 2 * ((1 + D) * Real.sqrt J + D) := by ring
      _ ≤ _ := by linarith only [h₁, h₂, show
          ((1 + 2 * K) * A) * (u + v + a) * F ^ 6 + K * (u + v + a) * F ^ 6 =
          ((1 + 2 * K) * A + K) * (u + v + a) * F ^ 6 by ring]
  rw [← Real.sq_sqrt hJ']
  refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) hR 2).trans ?_
  have hsq : (u + v + a) ^ 2 ≤ 3 * (u ^ 2 + v ^ 2 + a ^ 2) := by
    nlinarith only [sq_nonneg (u - v), sq_nonneg (u - a), sq_nonneg (v - a)]
  calc
    _ = (2 * ((1 + 2 * K) * A + K)) ^ 2 * (u + v + a) ^ 2 * F ^ 12 := by ring
    _ ≤ (2 * ((1 + 2 * K) * A + K)) ^ 2 * (3 * (u ^ 2 + v ^ 2 + a ^ 2)) * F ^ 12 := by
      gcongr
    _ = _ := by change _ = (3 * (2 * ((1 + 2 * K) * A + K)) ^ 2) * _ * _; ring

theorem count_amplitude_small (t : ℝ) (ht : 0 < t) :
    ∃ δ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ δ → Real.sqrt γ * (1 + |Real.log γ|) ≤ t := by
  obtain ⟨δ₀, hδ₀, h₀⟩ := Algsuperdiff.Section5.Support.exists_sqrt_mul_abs_log_rpow_le
    (K := 1) (q := 0) (eps := t / 2) (by norm_num) (by norm_num) (by positivity)
  obtain ⟨δ₁, hδ₁, h₁⟩ := Algsuperdiff.Section5.Support.exists_sqrt_mul_abs_log_rpow_le
    (K := 1) (q := 1) (eps := t / 2) (by norm_num) (by norm_num) (by positivity)
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun γ hγ hδ ↦ ?_⟩
  have ha := h₀ γ hγ (hδ.trans (min_le_left ..))
  have hb := h₁ γ hγ (hδ.trans (min_le_right ..))
  change 1 * (Real.sqrt γ * (|Real.log γ| ^ (0 : ℝ))) ≤ t / 2 at ha
  change 1 * (Real.sqrt γ * (|Real.log γ| ^ (1 : ℝ))) ≤ t / 2 at hb
  rw [Real.rpow_zero, mul_one, one_mul] at ha
  rw [Real.rpow_one, one_mul] at hb
  rw [mul_add, mul_one]
  linarith only [ha, hb]

private theorem count_amplitude_compare {γ : ℝ} (hγ : 0 < γ)
    (hsmall : Real.sqrt γ * (1 + |Real.log γ|) ≤ 1) :
    γ * (1 + |Real.log γ| ^ 2) ≤ Real.sqrt γ * (1 + |Real.log γ|) := by
  have h := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ Real.sqrt γ * (1 + |Real.log γ|) by positivity)
  rw [← pow_two, mul_pow, Real.sq_sqrt hγ.le] at h
  nlinarith only [h, mul_nonneg hγ.le (abs_nonneg (Real.log γ))]

private theorem count_diffusivity_s (d : ℕ) {cstar s : ℝ} (hcstar : 0 < cstar)
    (hs : 0 < s) (hs8 : s ≤ 1 / 8) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ s ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
        ∀ l' l : ℤ, l' ≤ l →
          (sigmaBar M (l' - 2))⁻¹ ≤ C * Real.sqrt γ * (3 : ℝ) ^ (-(γ * (l' : ℝ))) ∧
          1 / 2 ≤ sigmaBar M l / sigmaBar M (l' - 2) ∧
          |sigmaBar M l / sigmaBar M (l' - 2) - 1| ≤
            C * (3 : ℝ) ^ (s * ((l : ℝ) - l')) * (γ * (1 + |Real.log γ| ^ 2)) := by
  obtain ⟨Cr, δ, hCr, hδ, hr⟩ := Root.sigmaBar_root_bounds d hcstar
  let c := s / 2
  let B := (c * Real.log 3)⁻¹
  let C := max 1 (max (6 * (Real.sqrt cstar)⁻¹) (Cr * (B + 1) * (3 : ℝ) ^ (2 * s)))
  have hc : 0 < c := half_pos hs
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨C, min δ c, le_max_left .., lt_min hδ hc,
    (min_le_right ..).trans (by dsimp [c]; linarith only [hs]), ?_⟩
  intro γ M hM hγδ a l hal
  have hγ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hγc := hγδ.trans (min_le_right δ c)
  have hb : a - 2 ≤ l := by omega
  have h := hr M hM.2.1 (hM.1 ▸ hγδ.trans (min_le_left δ c)) (a - 2) l hb
  rw [hM.1] at h
  have hσ : 0 < sigmaBar M (a - 2) := (Annealed.sigmaBar M _).2
  have hinv := (le_div_iff₀ (Real.rpow_pos_of_pos three_pos _)).2 h.1
  change (sigmaBar M (a - 2))⁻¹ ≤ _ at hinv
  rw [div_eq_mul_inv, ← Real.rpow_neg three_pos.le, Int.cast_sub, Int.cast_ofNat,
    show -(γ * ((a : ℝ) - 2)) = 2 * γ + -(γ * (a : ℝ)) by ring,
    Real.rpow_add three_pos] at hinv
  have h3 : (3 : ℝ) ^ (2 * γ) ≤ 3 := by
    calc
      _ ≤ (3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by dsimp [c] at hγc; linarith only [hγc, hs8])
      _ = 3 := Real.rpow_one 3
  refine ⟨hinv.trans ?_, (le_div_iff₀ hσ).2 (by have hh := h.2.1; change sigmaBar M (a - 2) ≤ 2 * sigmaBar M l at hh; linarith only [hh]), ?_⟩
  · calc
      _ ≤ (2 * (Real.sqrt cstar)⁻¹ * Real.sqrt γ) * (3 * (3 : ℝ) ^ (-(γ * (a : ℝ)))) := by gcongr
      _ = (6 * (Real.sqrt cstar)⁻¹) * Real.sqrt γ * (3 : ℝ) ^ (-(γ * (a : ℝ))) := by ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right 1 _)) (Real.sqrt_nonneg _))
          (Real.rpow_nonneg (by norm_num) _)
  let Δ := (l : ℝ) - ((a - 2 : ℤ) : ℝ)
  let L := |Real.log γ| ^ 2
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr (by exact_mod_cast hb)
  have hE : 1 ≤ (3 : ℝ) ^ (c * Δ) := Real.one_le_rpow (by norm_num) (by positivity)
  have hx : Δ ≤ B * (3 : ℝ) ^ (c * Δ) := by
    have hh := Real.add_one_le_exp (Real.log 3 * (c * Δ))
    rw [← Real.rpow_def_of_pos three_pos] at hh
    dsimp only [B]
    rw [← div_eq_inv_mul, le_div_iff₀ (mul_pos hc hlog)]
    nlinarith only [hh]
  have hL : L ≤ L * (3 : ℝ) ^ (c * Δ) := le_mul_of_one_le_right (sq_nonneg _) hE
  have hgrow : (3 : ℝ) ^ (c * Δ) * (3 : ℝ) ^ (γ * Δ) ≤
      (3 : ℝ) ^ (2 * s) * (3 : ℝ) ^ (s * ((l : ℝ) - a)) := by
    rw [← Real.rpow_add three_pos, ← Real.rpow_add three_pos]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hΔeq : Δ = (l : ℝ) - a + 2 := by dsimp only [Δ]; push_cast; ring
    calc
      _ ≤ (2 * c) * Δ := by linarith only [mul_le_mul_of_nonneg_right hγc hΔ]
      _ = _ := by rw [hΔeq]; dsimp only [c]; ring
  have hdiff : |sigmaBar M l / sigmaBar M (a - 2) - 1| ≤
      Cr * γ * (Δ + L) * (3 : ℝ) ^ (γ * Δ) :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans h.2.2.2
  calc
    _ ≤ Cr * γ * ((B + L) * (3 : ℝ) ^ (c * Δ)) * (3 : ℝ) ^ (γ * Δ) := by
      refine hdiff.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (zero_le_one.trans hCr) hγ.le)) (Real.rpow_nonneg (by norm_num) _))
      rw [add_mul]
      exact add_le_add hx hL
    _ = Cr * γ * (B + L) * ((3 : ℝ) ^ (c * Δ) * (3 : ℝ) ^ (γ * Δ)) := by ring
    _ ≤ Cr * γ * ((B + 1) * (1 + L)) * ((3 : ℝ) ^ (2 * s) *
        (3 : ℝ) ^ (s * ((l : ℝ) - a))) := by
      gcongr
      nlinarith only [mul_nonneg hB (sq_nonneg |Real.log γ|)]
    _ = (Cr * (B + 1) * (3 : ℝ) ^ (2 * s)) *
        (3 : ℝ) ^ (s * ((l : ℝ) - a)) * (γ * (1 + L)) := by ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right 1 _)) (Real.rpow_nonneg (by norm_num) _)) (by positivity)

/-- The stopped-cube and path bounds of AZ 05:267 at independent column and output indices,
using the comparator estimate (7.3) as in *Quenched intermittency*, Step 5c. -/
theorem pre_count_whitney_error_s (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    (cstar : ℝ) (hcstar : 0 < cstar) (Cd : ℝ) (hCd : 100 ≤ Cd)
    (s e : ℝ) (hs : 0 < s) (hs8 : s ≤ 1 / 8) (h12 : 12 * s ≤ 1 / 2)
    (he : 0 < e) (hse : 12 * s < 2 * e) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
        ∀ᵐ ω ∂M.P.toMeasure, ∀ (T : Finset ℤ) (x : Vec d) (l m : ℤ), l ≤ m →
          countXiS s Cd M.nu (sigmaBar M) T ω x l ≤ 1 → countPsiS s γ T ω x l ≤ 1 →
          let U := cube (pathCentre T l x) l
          let b : CoeffField d := fun y ↦ coeffField M.nu m ω y -
            volumeAverageMat U (fun z ↦ coeffField M.nu m ω z - coeffField M.nu l ω z)
          let A := (countXiS s Cd M.nu (sigmaBar M) T ω x l).toReal +
            (countPsiS s γ T ω x l).toReal + (γ * (1 + |Real.log γ| ^ 2)) ^ 2
          (∀ ι ≤ l, ∀ l' : ℤ, ∀ y ∈ whitneyCentres Cd T x ι l', cube y l' ⊆ U →
            coarseJ (cube y l') b (sigmaBar M l) ≤
              C * A * (3 : ℝ) ^ (12 * s * ((l : ℝ) - l'))) ∧
          homogErrorS e 1 (pathCentre T l x) l b (sigmaBar M l) ^ 2 ≤ C * A := by
  obtain ⟨Cr, δr, hCr, hδr, hδrs, hr⟩ := count_diffusivity_s d hcstar hs hs8
  obtain ⟨Cs, hCs, hshell⟩ := pre_count_shell_bounds_s d s hs (hs8.trans (by norm_num))
  obtain ⟨Cp, hCp, hp⟩ := pre_count_centered_perturbation_s hd s hs hs8
  obtain ⟨Cw, hCw, hw⟩ := pre_count_error_le_of_whitney_s d Cd hCd e (12 * s) he h12 hse
  obtain ⟨δa, hδa, hsmall⟩ := count_amplitude_small 1 one_pos
  let K := Cs * Cr
  let C₀ := 3 * (2 * ((1 + 2 * K) * (Cp * (2 + K) ^ 2 * K) + K)) ^ 2
  let C := max 1 (Cw * C₀)
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le hCs hCr
  have hCrK : Cr ≤ K := le_mul_of_one_le_left (zero_le_one.trans hCr) hCs
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hC₀C : C₀ ≤ C := (le_mul_of_one_le_left hC₀ hCw).trans (le_max_right ..)
  refine ⟨C, min δr δa, le_max_left .., lt_min hδr hδa, ?_⟩
  intro γ M hM hδ
  have hγ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hγr := hδ.trans (min_le_left δr δa)
  have hγs : γ ≤ s := hγr.trans hδrs
  have hσ (k : ℤ) : 0 < sigmaBar M k := (Annealed.sigmaBar M k).2
  filter_upwards [Cutoff.ae_lowerTailGood M] with ω hω T x l m hlm hX hP U b A
  have hXfin : countXiS s Cd M.nu (sigmaBar M) T ω x l ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top hX
  have hPfin : countPsiS s γ T ω x l ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hP
  let u := Real.sqrt (countXiS s Cd M.nu (sigmaBar M) T ω x l).toReal
  let v := Real.sqrt (countPsiS s γ T ω x l).toReal
  let a := γ * (1 + |Real.log γ| ^ 2)
  have ham := hsmall γ hγ (hδ.trans (min_le_right δr δa))
  have hale := count_amplitude_compare hγ
  have hau : a ≤ 1 := (hale ham).trans ham
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hu' : u ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hX))
  have hv' : v ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hP))
  have hA : u ^ 2 + v ^ 2 + a ^ 2 = A := by
    dsimp only [u, v, a, A]
    rw [Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg]
  have hA₀ : 0 ≤ A := by rw [← hA]; positivity
  have hvs : countPsiS s γ T ω x l ^ (1 / 2 : ℝ) = ENNReal.ofReal v := by
    rw [show v = Real.sqrt (countPsiS s γ T ω x l).toReal from rfl, Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num), ENNReal.ofReal_toReal hPfin]
  have hR : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hshift (y : Vec d) (l' : ℤ) (hl' : l' ≤ l) :
      b = fun z ↦ coeffField M.nu (l' - 2) ω z +
        (countK ω l' m z - volumeAverageMat (cube y l') (countK ω l' m)) +
        countH ω (cube y l') U l' l m :=
    funext (coeffField_sub_average_eq hω _ (by lia) hlm (pathCentre T l x) y l l')
  have hk (y : Vec d) (l' : ℤ) : IsSkewW2Infty (rotCube 1 y l') (countK ω l' m) := by
    rw [compare_rotCube_one]
    exact isSkewW2Infty_countK ω l' m y l'
  have hb (y : Vec d) (l' : ℤ) := hp hR
    (coeffField_isUniformlyElliptic M.nu_pos (l' - 2) ω (rotCube_isDomain hR y l').2.1)
    (hk y l') (hσ (l' - 2))
  have hcube : ∀ ι ≤ l, ∀ l' : ℤ, ∀ y ∈ whitneyCentres Cd T x ι l', cube y l' ⊆ U →
      coarseJ (cube y l') b (sigmaBar M l) ≤
        C₀ * A * (3 : ℝ) ^ (12 * s * ((l : ℝ) - l')) := by
    intro ι hι l' y hy hyU
    have hl' : l' ≤ l := by
      have := add_five_le_of_mem_whitneyCentres hCd hy
      lia
    let F := (3 : ℝ) ^ (s * ((l : ℝ) - l'))
    have hlr : (l' : ℝ) ≤ l := by exact_mod_cast hl'
    have hF : 1 ≤ F := Real.one_le_rpow (by norm_num)
      (mul_nonneg hs.le (sub_nonneg.mpr hlr))
    have hF₀ := zero_le_one.trans hF
    let σ := sigmaBar M (l' - 2)
    let σ' := sigmaBar M l
    let E := homogErrorS s 1 y l' (coeffField M.nu (l' - 2) ω) σ
    let B := (skewSize σ l' (cube y l') (countK ω l' m)).toReal
    let H := countH ω (cube y l') U l' l m
    let b₀ : CoeffField d := fun z ↦ coeffField M.nu (l' - 2) ω z +
      (countK ω l' m z - volumeAverageMat (cube y l') (countK ω l' m))
    have hE : 0 ≤ E := homogErrorS_nonneg hs _ _ _ _ _
    have hEu : E ≤ F * u := by
      have h := ofReal_homogErrorS_sq_le_countXiS s hCd M.nu (sigmaBar M) T ω x hι hy
      change ENNReal.ofReal (E ^ 2) ≤ ENNReal.ofReal F * countXiS s Cd M.nu (sigmaBar M) T ω x l at h
      rw [← ENNReal.ofReal_toReal hXfin, ← ENNReal.ofReal_mul hF₀] at h
      have hu2 : u ^ 2 = (countXiS s Cd M.nu (sigmaBar M) T ω x l).toReal :=
        Real.sq_sqrt ENNReal.toReal_nonneg
      have hsquare := ENNReal.ofReal_le_ofReal_iff (p := E ^ 2) (by positivity :
        0 ≤ F * (countXiS s Cd M.nu (sigmaBar M) T ω x l).toReal)
      apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
      rw [mul_pow]
      exact (hsquare.mp h).trans (by rw [← hu2]; gcongr; exact le_self_pow₀ hF (by decide))
    obtain ⟨hinv, hratio, hdiff⟩ := hr γ M hM hγr l' l hl'
    obtain ⟨hB, hH⟩ := hshell γ hγs T ω x y l l' m hl' hyU σ Cr (hσ _) hinv
    have hBv : B ≤ K * F * v := by
      change skewSize σ l' (cube y l') (countK ω l' m) ≤ ENNReal.ofReal (K * F) *
        countPsiS s γ T ω x l ^ (1 / 2 : ℝ) at hB
      rw [hvs, ← ENNReal.ofReal_mul (by positivity)] at hB
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hB
    have hF2 : (3 : ℝ) ^ (2 * (s) * ((l : ℝ) - l')) = F ^ 2 := by
      dsimp only [F]
      rw [← Real.rpow_natCast, ← Real.rpow_mul three_pos.le]
      congr 1
      push_cast
      ring
    change ENNReal.ofReal (σ⁻¹ * matrixNorm H) ≤
      ENNReal.ofReal (K * (3 : ℝ) ^ (2 * (s) * ((l : ℝ) - l'))) *
        countPsiS s γ T ω x l ^ (1 / 2 : ℝ) at hH
    rw [hvs, hF2, ← ENNReal.ofReal_mul (by positivity)] at hH
    have hH' : σ⁻¹ * matrixOperatorNorm H ≤ K * F ^ 2 * v := by
      rw [← matrixNorm_eq_matrixOperatorNorm]
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hH
    let D := |σ' / σ - 1| + σ⁻¹ * matrixOperatorNorm H
    have hD : 0 ≤ D := add_nonneg (abs_nonneg _) (mul_nonneg
      (inv_nonneg.2 (hσ _).le) (matrixOperatorNorm_nonneg _))
    have hD' : D ≤ K * F ^ 2 * (v + a) := by
      have hdiff' : |σ' / σ - 1| ≤ K * F ^ 2 * a := hdiff.trans (by
        gcongr
        exact le_self_pow₀ hF (by decide))
      calc
        _ ≤ K * F ^ 2 * a + K * F ^ 2 * v := add_le_add hdiff' hH'
        _ = _ := by ring
    have hb₀ : IsUniformlyElliptic (rotCube 1 y l') b₀ := by
      simpa only [compare_rotCube_one] using (hb y l').1
    have hj : Real.sqrt (coarseJ (rotCube 1 y l') b₀ σ) ≤ Cp * (1 + E + B) ^ 2 * (E + B) := by
      simpa only [compare_rotCube_one] using (hb y l').2
    have hconst := coarseJ_sqrt_add_constant_skew hR hb₀ (matTranspose_countH ω (cube y l') U l' l m)
      (hσ (l' - 2)) (hσ l)
    change Real.sqrt (coarseJ (rotCube 1 y l') (fun z ↦ b₀ z + H) σ') ≤ _ at hconst
    rw [show (fun z ↦ b₀ z + H) = b from (hshift y l' hl').symm] at hconst
    have hfactor : Real.sqrt σ / Real.sqrt σ' ≤ 2 := by
      rw [div_le_iff₀ (Real.sqrt_pos.2 (hσ l))]
      have hs' := (le_div_iff₀ (hσ (l' - 2))).1 hratio
      change 1 / 2 * σ ≤ σ' at hs'
      calc
        _ ≤ Real.sqrt (4 * σ') := Real.sqrt_le_sqrt (by linarith only [hs', (hσ l).le])
        _ = _ := by rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
    have hJ : 0 ≤ coarseJ (rotCube 1 y l') b₀ σ := coarseJ_nonneg ..
    have hJ' : 0 ≤ coarseJ (rotCube 1 y l') b σ' := coarseJ_nonneg ..
    have hconst' := hconst.trans (mul_le_mul_of_nonneg_right hfactor
      (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hD (Real.sqrt_nonneg _))))
    have h := count_combine_perturbations hCp hK hF hu hv ha hu' hv' hau hE
      (show 0 ≤ B from ENNReal.toReal_nonneg) hJ hD hJ' hEu hBv hj hD' hconst'
    rw [compare_rotCube_one, hA] at h
    convert h using 2
    dsimp only [F]
    rw [← Real.rpow_natCast, ← Real.rpow_mul three_pos.le]
    congr 1
    push_cast
    ring
  refine ⟨fun ι hι l' y hy hsub ↦ (hcube ι hι l' y hy hsub).trans (by gcongr), ?_⟩
  have hbU : IsUniformlyElliptic (rotCube 1 (pathCentre T l x) l) b := by
    rw [hshift (pathCentre T l x) l le_rfl]
    have hb₀ := (hb (pathCentre T l x) l).1
    rw [compare_rotCube_one] at hb₀
    rw [compare_rotCube_one]
    exact @IsUniformlyElliptic.add_constant_skew d _ _ hb₀
      (isFiniteMeasure_restrict.2 ((cube_isDomain (pathCentre T l x) l).2.1.measure_lt_top).ne)
      _ (matTranspose_countH ω U U l l m)
  have h := hw T x l 1 hR b hbU (sigmaBar M l) (hσ l) (C₀ * A) (by positivity)
    (by simpa only [compare_rotCube_one] using hcube)
  rw [← mul_assoc] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right (le_max_right 1 (Cw * C₀)) hA₀)
  exact h'

/-- On the lower-tail good set the stopped-cube response and path error obey
the two bounds in AZ 05:267. -/
theorem pre_count_whitney_error (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    (cstar : ℝ) (hcstar : 0 < cstar) (Cd : ℝ) (hCd : 100 ≤ Cd) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
        ∀ᵐ ω ∂M.P.toMeasure, ∀ (T : Finset ℤ) (x : Vec d) (l m : ℤ), l ≤ m →
          countXi Cd M.nu (sigmaBar M) T ω x l ≤ 1 → countPsi γ T ω x l ≤ 1 →
          let U := cube (pathCentre T l x) l
          let b : CoeffField d := fun y ↦ coeffField M.nu m ω y -
            volumeAverageMat U (fun z ↦ coeffField M.nu m ω z - coeffField M.nu l ω z)
          let A := (countXi Cd M.nu (sigmaBar M) T ω x l).toReal +
            (countPsi γ T ω x l).toReal + γ * (1 + |Real.log γ|) ^ 2
          (∀ ι ≤ l, ∀ l' : ℤ, ∀ y ∈ whitneyCentres Cd T x ι l', cube y l' ⊆ U →
            coarseJ (cube y l') b (sigmaBar M l) ≤
              C * A * (3 : ℝ) ^ (12 / 256 * ((l : ℝ) - l'))) ∧
          pathError M.nu (sigmaBar M) T 1 ω x l m ^ 2 ≤ C * A := by
  obtain ⟨C, δ, hC, hδ, h⟩ := pre_count_whitney_error_s d hd cstar hcstar Cd hCd
    (1 / 256) (1 / 32) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨τ, hτ, ham⟩ := count_amplitude_small 1 one_pos
  refine ⟨C, min δ τ, hC, lt_min hδ hτ, ?_⟩
  intro γ M hM hγ
  have hγp := hM.1 ▸ M.shellPrefix.gamma_pos
  have hsmall := ham γ hγp (hγ.trans (min_le_right ..))
  have hsquare := pow_le_pow_left₀ (by positivity) (count_amplitude_compare hγp hsmall) 2
  rw [mul_pow (Real.sqrt γ), Real.sq_sqrt hγp.le] at hsquare
  filter_upwards [h γ M hM (hγ.trans (min_le_left ..))] with ω hω T x l m hlm hX hP U b A
  obtain ⟨hc, hp⟩ := hω T x l m hlm hX hP
  have hA : (countXi Cd M.nu (sigmaBar M) T ω x l).toReal +
      (countPsi γ T ω x l).toReal + (γ * (1 + |Real.log γ| ^ 2)) ^ 2 ≤ A :=
    add_le_add_right hsquare _
  refine ⟨fun ι hι l' y hy hyU ↦ (hc ι hι l' y hy hyU).trans ?_, ?_⟩
  · have heq : (12 : ℝ) * (1 / 256) = 12 / 256 := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA (zero_le_one.trans hC))
      (Real.rpow_nonneg (by norm_num) _)
  · rw [pathError, compare_rotCube_one]
    exact hp.trans (mul_le_mul_of_nonneg_left hA (zero_le_one.trans hC))

/-- The almost-sure inclusion of the bad-scale events in AZ 05:271. -/
theorem pre_count_bad_scale_event (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    (cstar : ℝ) (hcstar : 0 < cstar) (ε : ℝ) (hε : 0 < ε)
    (Cd : ℝ) (hCd : 100 ≤ Cd) :
    ∃ t₀ γ₀ : ℝ, t₀ ∈ Set.Ioc 0 1 ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
        ∀ᵐ ω ∂M.P.toMeasure, ∀ (T : Finset ℤ) (x : Vec d) (l : ℤ),
          (∃ m ≥ l, ε < pathError M.nu (sigmaBar M) T 1 ω x l m) →
          ENNReal.ofReal t₀ < countXi Cd M.nu (sigmaBar M) T ω x l ∨
            ENNReal.ofReal t₀ < countPsi γ T ω x l := by
  obtain ⟨C, δ, hC, hδ, hw⟩ := pre_count_whitney_error d hd cstar hcstar Cd hCd
  have hCp : 0 < C := zero_lt_one.trans_le hC
  let t₀ := min 1 (ε ^ 2 / (4 * C))
  have ht₀ : 0 < t₀ := lt_min one_pos (by positivity)
  have ht₁ : t₀ ≤ 1 := min_le_left ..
  let a₀ := ε / Real.sqrt (2 * C)
  have ha₀ : 0 < a₀ := by dsimp [a₀]; positivity
  obtain ⟨τ, hτ, hsmall⟩ := count_amplitude_small a₀ ha₀
  refine ⟨t₀, min δ τ, ⟨ht₀, ht₁⟩, lt_min hδ hτ, ?_⟩
  intro γ M hM hγ
  have hγp := hM.1 ▸ M.shellPrefix.gamma_pos
  have hlog := hsmall γ hγp (hγ.trans (min_le_right δ τ))
  have hlog' := pow_le_pow_left₀ (by positivity : 0 ≤ Real.sqrt γ * (1 + |Real.log γ|)) hlog 2
  rw [mul_pow, Real.sq_sqrt hγp.le, show a₀ ^ 2 = ε ^ 2 / (2 * C) by
    dsimp only [a₀]
    rw [div_pow, Real.sq_sqrt (by positivity)]] at hlog'
  have htC : C * (2 * t₀ + γ * (1 + |Real.log γ|) ^ 2) ≤ ε ^ 2 := calc
    _ ≤ C * (2 * (ε ^ 2 / (4 * C)) + ε ^ 2 / (2 * C)) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (min_le_right 1 _) (by norm_num)) hlog') hCp.le
    _ = _ := by field_simp [hCp.ne']; ring
  filter_upwards [hw γ M hM (hγ.trans (min_le_left δ τ))] with ω hω T x l
  rintro ⟨m, hm, hbad⟩
  by_contra! h
  have htE : ENNReal.ofReal t₀ ≤ 1 := ENNReal.ofReal_le_one.2 ht₁
  have hX := ENNReal.toReal_le_of_le_ofReal ht₀.le h.1
  have hP := ENNReal.toReal_le_of_le_ofReal ht₀.le h.2
  have hh := (hω T x l m hm (h.1.trans htE) (h.2.trans htE)).2
  have hsq := pow_lt_pow_left₀ hbad hε.le (show 2 ≠ 0 by decide)
  have hsum : (countXi Cd M.nu (sigmaBar M) T ω x l).toReal +
      (countPsi γ T ω x l).toReal ≤ 2 * t₀ := by linarith only [hX, hP]
  exact (not_lt_of_ge (hh.trans ((mul_le_mul_of_nonneg_left
    (add_le_add_left hsum _) hCp.le).trans htC))) hsq

end AnomalousScaling
