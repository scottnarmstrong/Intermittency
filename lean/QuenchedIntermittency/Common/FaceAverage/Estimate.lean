module

public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.Prelim.Defs.Error
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import IntermittentField.Zero.Comparison.Scale
import SpontaneousStochasticity.Classical.CubeGeometry
import QuenchedIntermittency.Common.FaceAverage.Dyadic
import QuenchedIntermittency.Common.FaceAverage.GradientLimit
import QuenchedIntermittency.Common.FaceAverage.Increment
import QuenchedIntermittency.Common.FaceAverage.Slabs
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# An interior gradient average from fractional and (L^2) control

Proposition 10.3, Step 5 of `08-separation.tex`, by dyadic summation of strip integrals.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Section4.Support Filter Set
open scoped ENNReal Topology

namespace QuenchedIntermittency.FaceAverage

variable {d : ℕ}

private theorem slide_subset_ball {R ρ a : ℝ} (ha : |a| ≤ ρ) (i : Fin d) :
    translateSet (a • basisVec i) (Metric.ball (0 : Vec d) R) ⊆ Metric.ball 0 (R + ρ) := by
  rintro _ ⟨x, hx, rfl⟩
  have hn : ‖basisVec i‖ = 1 := by
    classical
    rw [basisVec, Pi.norm_single, norm_one]
  rw [Metric.mem_ball, dist_eq_norm, sub_zero] at hx ⊢
  exact (norm_add_le _ _).trans_lt (by rw [norm_smul, hn, mul_one, Real.norm_eq_abs]; linarith)

private theorem slope_dyadic_identity {U Q : Set (Vec d)} {f : Vec d → ℝ}
    (hf : IntegrableOn f U) (i : Fin d) {t : ℝ} (ht : 0 < t)
    (hQ : Q ⊆ U) (h₁ : translateSet (t • basisVec i) Q ⊆ U)
    (h₂ : translateSet ((2 * t) • basisVec i) Q ⊆ U) :
    let F (a : ℝ) := ∫ x in Q, f (x + a • basisVec i)
    let w (x : Vec d) := f (x + t • basisVec i) - f x
    (2 * t)⁻¹ * (F (2 * t) - F 0) - t⁻¹ * (F t - F 0) =
      (2 * t)⁻¹ * ((∫ x in Q, w (x + t • basisVec i)) - ∫ x in Q, w x) := by
  intro F w
  have hi {a : ℝ} (ha : translateSet (a • basisVec i) Q ⊆ U) :
      IntegrableOn (fun x ↦ f (x + a • basisVec i)) Q :=
    ((measurePreserving_addRight_restrict_translateSet _ _).integrable_comp_emb
      (Homeomorph.addRight (a • basisVec i)).measurableEmbedding).mpr (hf.mono_set ha)
  have he : (fun x ↦ w (x + t • basisVec i)) =
      fun x ↦ f (x + (2 * t) • basisVec i) - f (x + t • basisVec i) := by
    funext x
    simp only [w, two_mul, add_smul, add_assoc]
  rw [he, integral_sub (hi h₂) (hi h₁)]
  change _ = (2 * t)⁻¹ *
    ((F (2 * t) - F t) - ∫ x in Q, (f (x + t • basisVec i) - f x))
  rw [integral_sub (hi h₁) (hf.mono_set hQ)]
  simp only [F, zero_smul, add_zero]
  field_simp
  ring

variable [NeZero d]
private theorem cell_integral_bound {R s : ℝ} (hR : 0 < R) (hR' : R < 1 / 2) (hs : 1 / 2 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : H1Function (SpontaneousStochasticity.openCube (0 : Vec d) 1)) (i : Fin d),
      let U := SpontaneousStochasticity.openCube (0 : Vec d) 1
      let A := normalizedL2On U u.toFun
      let L := ∫ x in Metric.ball (0 : Vec d) R, u.grad x i
      (A = 0 → L = 0) ∧
        ∀ H : ℝ, 0 ≤ H → fracSeminorm s U (fun x ↦ Pi.single (0 : Fin d) (u.toFun x)) ≤ ENNReal.ofReal H →
          |L| ≤ C * A ^ (1 - 1 / (2 * s)) * (H + A) ^ (1 / (2 * s)) := by
  let ρ := (1 / 2 - R) / 4
  let U := SpontaneousStochasticity.openCube (0 : Vec d) 1
  let Q := Metric.ball (0 : Vec d) R
  let W := Metric.ball (0 : Vec d) (R + ρ)
  have hρ : 0 < ρ := by dsimp [ρ]; linarith only [hR']
  have hu : U = Metric.ball (0 : Vec d) (1 / 2) :=
    SpontaneousStochasticity.Classical.openCube_eq_supBall _ (by norm_num)
  have hvol : volume U = 1 := by rw [hu, Real.volume_pi_ball _ (by norm_num)]; norm_num
  have hQW : Q ⊆ W := Metric.ball_subset_ball (le_add_of_nonneg_right hρ.le)
  have hWU : W ⊆ U := by rw [hu]; exact Metric.ball_subset_ball (by dsimp [ρ]; linarith)
  have hshift (i : Fin d) {t : ℝ} (ht : |t| ≤ ρ) : translateSet (t • basisVec i) Q ⊆ W :=
    slide_subset_ball ht i
  have hlarge (i : Fin d) {t : ℝ} (ht : |t| ≤ 2 * ρ) : translateSet (t • basisVec i) Q ⊆ U :=
    (slide_subset_ball ht i).trans (by rw [hu]; exact Metric.ball_subset_ball (by dsimp [ρ]; linarith))
  obtain ⟨K, hK, hinc⟩ := qigrowD_translation_eLpNorm (d := d) (s := s) (by linarith only [hs])
  let b := (1 / 2 : ℝ) ^ (s - 1 / 2)
  have hb : b < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith only [hs])
  obtain ⟨C, hC, hopt⟩ := qigrowD_optimize_width hs hρ (by norm_num : (0 : ℝ) < 4)
    (div_nonneg (by positivity : 0 ≤ 2 * K) (sub_nonneg.mpr hb.le))
  refine ⟨C, hC, ?_⟩
  intro u i U' A L
  let F (t : ℝ) := ∫ x in Q, u.toFun (x + t • basisVec i)
  let D (t : ℝ) := t⁻¹ * (F t - F 0)
  have hD : Tendsto D (𝓝[>] 0) (𝓝 L) := by
    have H := qigrowD_setIntegral_shift_hasDerivAt (by norm_num : (0 : ℝ) < 1) u
      (Q := Q) measurableSet_ball Metric.isBounded_ball i hρ
      (fun t ht ↦ (hshift i (by simpa only [Real.dist_eq, sub_zero] using (Metric.mem_ball.mp ht).le)).trans hWU)
    simpa only [D, F, zero_add, smul_eq_mul] using H.tendsto_slope_zero_right
  have hA : 0 ≤ A := normalizedL2On_nonneg _ _
  have hnorm : eLpNorm u.toFun 2 (volume.restrict U) = ENNReal.ofReal A := by
    rw [← ENNReal.ofReal_toReal u.memL2.eLpNorm_lt_top.ne,
      toReal_eLpNorm_eq_sqrt_volume_mul_normalizedL2On (by rw [hvol]; norm_num) u.memL2,
      hvol, ENNReal.toReal_one, Real.sqrt_one, one_mul]
  have hbase (t : ℝ) (ht : 0 < t) (htr : t ≤ ρ) : |D t| ≤ 4 * t ^ (-(1 / 2 : ℝ)) * A := by
    have h := qigrowD_integral_slide_bound hR ht i (le_of_eq hu)
      (hQW.trans hWU) ((hshift i ((abs_of_pos ht).symm ▸ htr)).trans hWU) u.memL2 hA hnorm.le
    rw [show D t = t⁻¹ * ((∫ x in Q, u.toFun (x + t • basisVec i)) - ∫ x in Q, u.toFun x) by
      simp only [D, F, zero_smul, add_zero], abs_mul, abs_of_nonneg (inv_nonneg.mpr ht.le)]
    exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr ht.le)).trans_eq (by
      rw [show t⁻¹ * (4 * Real.sqrt t * A) = 4 * (t ^ (1 / 2 : ℝ) / t ^ (1 : ℝ)) * A by
        rw [Real.rpow_one, ← Real.sqrt_eq_rpow, div_eq_mul_inv]; ring, ← Real.rpow_sub ht]
      norm_num)
  have hzero (hA₀ : A = 0) : L = 0 := by
    have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    have hr : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≤ ρ := mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hρ)
    apply abs_eq_zero.mp
    apply le_antisymm (le_of_tendsto hD.abs ?_) (abs_nonneg L)
    filter_upwards [hp, hr] with t ht htr
    simpa only [hA₀, mul_zero] using hbase t ht htr
  refine ⟨hzero, fun H hH hfrac ↦ ?_⟩
  rcases eq_or_lt_of_le hA with hzeroA | hposA
  · rw [hzero hzeroA.symm, abs_zero]
    positivity
  apply hopt hposA hH
  intro t ht htr
  have hstep (a : ℝ) (ha : 0 < a) (har : a ≤ ρ) : |D (2 * a) - D a| ≤
      (2 * K * H) * a ^ (s - 1 / 2) := by
    let w (x : Vec d) := u.toFun (x + a • basisVec i) - u.toFun x
    have hn : ‖a • basisVec i‖ ≤ a := by
      classical
      rw [norm_smul, basisVec, Pi.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_of_pos ha]
    have hbuf (x : Vec d) (hx : x ∈ W) : Metric.ball x (2 * a) ⊆ U := by
      intro y hy
      rw [Metric.mem_ball] at hx hy
      rw [hu, Metric.mem_ball]
      exact (dist_triangle y x 0).trans_lt (by dsimp [ρ] at hx har; linarith)
    obtain ⟨hw, hwN⟩ := hinc hvol measurableSet_ball ha hn hbuf u.memL2
    have hwB : eLpNorm w 2 (volume.restrict W) ≤ ENNReal.ofReal (K * a ^ s * H) :=
      (hwN.trans (mul_le_mul' le_rfl hfrac)).trans_eq (ENNReal.ofReal_mul (by positivity)).symm
    have hp := hshift i ((abs_of_pos ha).symm ▸ har)
    have hslab := qigrowD_integral_slide_bound hR ha i (hWU.trans hu.subset) hQW hp hw (by positivity) hwB
    let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 (by rw [hvol]; norm_num)
    have hin := slope_dyadic_identity (u.memL2.integrable (by norm_num)) i ha
      (hQW.trans hWU) (hp.trans hWU)
      (hlarge i ((abs_of_pos (by positivity : 0 < 2 * a)).symm ▸ (by linarith only [har])))
    change D (2 * a) - D a = _ at hin
    rw [hin, abs_mul, abs_of_nonneg (inv_nonneg.mpr (by positivity))]
    refine (mul_le_mul_of_nonneg_left hslab (inv_nonneg.mpr (by positivity))).trans_eq ?_
    rw [show (2 * a)⁻¹ * (4 * Real.sqrt a * (K * a ^ s * H)) =
      (2 * K * H) * (a ^ (s + 1 / 2) / a ^ (1 : ℝ)) by
        rw [Real.rpow_one, Real.rpow_add ha, ← Real.sqrt_eq_rpow, div_eq_mul_inv, mul_inv_rev]; ring,
      ← Real.rpow_sub ha, show s + 1 / 2 - 1 = s - 1 / 2 by ring]
  refine (qigrowD_dyadic_bound (by linarith only [hs]) (by positivity) hD hstep ht htr).trans ?_
  refine add_le_add (hbase t ht htr) ?_
  change (2 * K * H) * t ^ (s - 1 / 2) / (1 - b) ≤ _
  exact le_of_eq (by ring)

/-- The weak gradient average on an interior triadic cube is controlled by an interpolation
of the normalized `L²` size and fractional seminorm on the unit cube. -/
theorem qigrowD_face_average (d : ℕ) [NeZero d] (q : ℤ) (s : ℝ)
    (hs : 1 / 2 < s) (_hs' : s < 1) (hq : q < 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : H1Function (rotCube (1 : Mat d) 0 0),
      let A := normalizedL2On (rotCube (1 : Mat d) 0 0) v.toFun
      let H := fracSeminorm s (rotCube (1 : Mat d) 0 0)
        (fun x ↦ Pi.single (0 : Fin d) (v.toFun x))
      ENNReal.ofReal (vecNorm (volumeAverageVec (rotCube (1 : Mat d) 0 q) v.grad)) ≤
        ENNReal.ofReal (C * A ^ (1 - 1 / (2 * s))) * (H + ENNReal.ofReal A) ^ (1 / (2 * s)) := by
  let R : ℝ := (3 : ℝ) ^ q / 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hR' : R < 1 / 2 := div_lt_div_of_pos_right (zpow_lt_one_of_neg₀ (by norm_num) hq) (by norm_num)
  let Q : Set (Vec d) := rotCube (1 : Mat d) 0 q
  have hQ : Q = Metric.ball (0 : Vec d) R :=
    (compare_rotCube_one 0 q).trans (IntermittentField.zcomp_cube_eq_ball 0 q)
  have hU : rotCube (1 : Mat d) 0 0 = SpontaneousStochasticity.openCube 0 1 := by
    rw [compare_rotCube_one, IntermittentField.zcomp_cube_eq_ball,
      SpontaneousStochasticity.Classical.openCube_eq_supBall _ (by norm_num)]
    norm_num
  have hv : 0 < (volume Q).toReal := by
    rw [hQ, Real.volume_pi_ball _ hR, Fintype.card_fin, ENNReal.toReal_ofReal (by positivity)]
    positivity
  obtain ⟨B, hB, hbound⟩ := cell_integral_bound (d := d) hR hR' hs
  let C := (d : ℝ) * (volume Q).toReal⁻¹ * B
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  rw [hU]
  intro v A H
  have hc (i : Fin d) := hbound v i
  have hA : 0 ≤ A := normalizedL2On_nonneg _ _
  have hα : 0 < 1 / (2 * s) := div_pos zero_lt_one (by linarith only [hs])
  rcases eq_or_lt_of_le hA with hzero | hpos
  · have hh : volumeAverageVec Q v.grad = 0 := by
      funext i
      change (volume Q).toReal⁻¹ * (∫ x in Q, v.grad x i) = 0
      rw [hQ, (hc i).1 hzero.symm, mul_zero]
    simp [Q, hh, vecNorm]
  by_cases htop : H = ∞
  · have hp : ENNReal.ofReal (C * A ^ (1 - 1 / (2 * s))) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    rw [htop, top_add, ENNReal.top_rpow_of_pos hα, ENNReal.mul_top hp]
    exact le_top
  rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hA,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hα.le, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change vecNorm (volumeAverageVec Q v.grad) ≤ _
  refine (AnomalousScaling.TwoLevel.chain_vecNorm_le_sum _).trans ?_
  calc
    _ ≤ ∑ _i : Fin d, (volume Q).toReal⁻¹ *
        (B * A ^ (1 - 1 / (2 * s)) * (H.toReal + A) ^ (1 / (2 * s))) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      change |(volume Q).toReal⁻¹ * ∫ x in Q, v.grad x i| ≤ _
      rw [abs_mul, abs_of_nonneg (by positivity), hQ]
      exact mul_le_mul_of_nonneg_left ((hc i).2 H.toReal ENNReal.toReal_nonneg
        (ENNReal.ofReal_toReal htop).ge) (by positivity)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, C]; ring
end QuenchedIntermittency.FaceAverage
