module

public import SpontaneousStochasticity.Interfaces.Blocksetup
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Perturb.HolderCalculus
import Algsuperdiff.Section4.Provider.Homogenization.HomCGFinalGagliardo
import Algsuperdiff.Section5.Provider.DivergenceContraction
import Algsuperdiff.Section5.Support.BallAverageRepresentative

/-! # Hölder and fractional seminorms of the centered skew load -/

public section

namespace SpontaneousStochasticity.Blocksetup

open Homogenization MeasureTheory Pairing Set Interfaces.Blocksetup
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open Algsuperdiff.Section5.Support Algsuperdiff.Section5.Provider
open scoped ENNReal Matrix.Norms.Elementwise

private theorem forcing_pointwise_le_essSup {d : ℕ} {U : Set (Vec d)} (hU : IsOpen U)
    {f : Vec d → ℝ} (hf : ContinuousOn f U) (hn : ∀ x ∈ U, 0 ≤ f x)
    (hfin : eLpNorm f ∞ (volume.restrict U) ≠ ⊤) :
    ∀ x ∈ U, f x ≤ (eLpNorm f ∞ (volume.restrict U)).toReal := by
  let A := (eLpNorm f ∞ (volume.restrict U)).toReal
  have ha : ∀ᵐ x ∂volume.restrict U, f x - A + |f x - A| = 0 := by
    filter_upwards [ae_restrict_mem hU.measurableSet,
      ae_le_eLpNormEssSup (f := f) (μ := volume.restrict U)] with x hx h
    rw [← eLpNorm_exponent_top (hf.aestronglyMeasurable hU.measurableSet),
      Real.enorm_eq_ofReal (hn x hx)] at h
    have hle : f x ≤ A := by
      simpa only [ENNReal.toReal_ofReal (hn x hx)] using ENNReal.toReal_mono hfin h
    rw [abs_of_nonpos (sub_nonpos.mpr hle), add_neg_cancel]
  intro x hx
  have hc : ContinuousOn (fun y => f y - A) U := hf.sub continuousOn_const
  have he := Measure.eqOn_open_of_ae_eq ha hU (hc.add hc.abs) continuousOn_const hx
  change f x - A + |f x - A| = 0 at he
  linarith only [he, abs_nonneg (f x - A)]

private theorem forcing_divergence_bounds {d : ℕ} {U : Set (Vec d)} (hU : IsOpen U)
    (hc : Convex ℝ U) {H : Vec d → Mat d} (hH : ContDiffOn ℝ 2 H U) :
    let A := eLpNorm (fun x => ShellField.matrixDerivativeNorm (fderiv ℝ H x)) ∞
      (volume.restrict U)
    let B := eLpNorm (fun x => ShellField.matrixSecondDerivativeNorm (fderiv ℝ (fderiv ℝ H) x))
      ∞ (volume.restrict U)
    A ≠ ⊤ → B ≠ ⊤ →
    (∀ x ∈ U, ‖blockColumnDivergence H x‖ ≤ (d : ℝ) ^ 2 * A.toReal) ∧
    (∀ x ∈ U, ∀ y ∈ U, ‖blockColumnDivergence H x - blockColumnDivergence H y‖ ≤
      (d : ℝ) ^ 2 * B.toReal * ‖x - y‖) := by
  intro A B hA hB
  have hD : ContDiffOn ℝ 1 (fderiv ℝ H) U := hH.fderiv_of_isOpen hU (by norm_num)
  have hg := forcing_pointwise_le_essSup hU
    (ShellField.matrixDerivativeNorm_continuous.comp_continuousOn hD.continuousOn)
    (fun _ _ => ShellField.matrixDerivativeNorm_nonneg _) hA
  have hh := forcing_pointwise_le_essSup hU
    (ShellField.matrixSecondDerivativeNorm_continuous.comp_continuousOn
      (hD.continuousOn_fderiv_of_isOpen hU le_rfl))
    (fun _ _ => ShellField.matrixSecondDerivativeNorm_nonneg _) hB
  have hderiv (x : Vec d) (hx : x ∈ U) : HasFDerivAt H (fderiv ℝ H x) x :=
    ((hH.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
  have hdiff (x : Vec d) (hx : x ∈ U) :
      HasFDerivWithinAt (fderiv ℝ H) (fderiv ℝ (fderiv ℝ H) x) U x :=
    ((hD.contDiffAt (hU.mem_nhds hx)).differentiableAt
      (by norm_num)).hasFDerivAt.hasFDerivWithinAt
  have hbound (x : Vec d) (hx : x ∈ U) :
      ‖fderiv ℝ (fderiv ℝ H) x‖ ≤ (d : ℝ) * B.toReal :=
    (norm_le_dim_mul_matrixSecondDerivativeNorm _).trans
      (mul_le_mul_of_nonneg_left (hh x hx) (Nat.cast_nonneg _))
  constructor
  · intro x hx
    change ‖matFieldDiv H x‖ ≤ _
    exact (norm_matFieldDiv_le (hderiv x hx)).trans (by
      rw [pow_two, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((norm_le_dim_mul_matrixDerivativeNorm _).trans
          (mul_le_mul_of_nonneg_left (hg x hx) (Nat.cast_nonneg _))) (Nat.cast_nonneg _))
  · intro x hx y hy
    change ‖matFieldDiv H x - matFieldDiv H y‖ ≤ _
    refine (norm_matFieldDiv_sub_le (hderiv x hx) (hderiv y hy)).trans ?_
    rw [pow_two, mul_assoc (d : ℝ) (d : ℝ), mul_assoc (d : ℝ) ((d : ℝ) * B.toReal)]
    exact mul_le_mul_of_nonneg_left
      (hc.norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff hbound hy hx)
      (Nat.cast_nonneg _)

private theorem forcing_norm_sub_le_side {d : ℕ} {z x y : Vec d} {r : ℝ} (hr : 0 < r)
    (hx : x ∈ openCube z r) (hy : y ∈ openCube z r) : ‖x - y‖ ≤ r := by
  rw [Classical.openCube_eq_supBall z hr, Metric.mem_ball] at hx hy
  rw [← dist_eq_norm]
  linarith only [dist_triangle_right x y z, hx, hy]

private theorem forcing_power_downgrade {t r α θ : ℝ} (ht : 0 ≤ t) (hrt : t ≤ r)
    (hθ : 0 < θ) (hα : θ ≤ α) : t ^ α ≤ r ^ (α - θ) * t ^ θ := by
  rcases ht.eq_or_lt with he | hp
  · rw [← he, Real.zero_rpow hθ.ne', Real.zero_rpow (hθ.trans_le hα).ne', mul_zero]
  · nth_rw 1 [show α = α - θ + θ by ring]
    rw [Real.rpow_add hp]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht hrt (sub_nonneg.mpr hα))
      (Real.rpow_nonneg ht _)

private theorem forcing_centering {d : ℕ} (z : Vec d) {r α K : ℝ} (hr : 0 < r)
    (hα : 0 < α) (hK : 0 ≤ K) {w : Vec d → ℝ}
    (hw : HolderSeminormBoundOn (openCube z r) α K w) :
    ∀ x ∈ openCube z r, |w x - volumeAverage (openCube z r) w| ≤ K * r ^ α := by
  let U := openCube z r
  have hU : IsOpen U := by
    rw [show U = Metric.ball z (r / 2) from Classical.openCube_eq_supBall z hr]
    exact Metric.isOpen_ball
  have hz : z ∈ U := by
    rw [show U = Metric.ball z (r / 2) from Classical.openCube_eq_supBall z hr]
    exact Metric.mem_ball_self (half_pos hr)
  have hv : volume U = ENNReal.ofReal (r ^ d) := Classical.volume_openCube_side z hr
  have hpair (x : Vec d) (hx : x ∈ U) (y : Vec d) (hy : y ∈ U) :
      |w x - w y| ≤ K * r ^ α :=
    ((Real.norm_eq_abs _).ge.trans (hw x hx y hy)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
        (forcing_norm_sub_le_side hr hx hy) hα.le) hK)
  let : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ, hv]; exact ENNReal.ofReal_lt_top⟩
  have hcw := continuousOn_of_holderSeminormBoundOn hK hα hw
  have hi : IntegrableOn w U := by
    apply Integrable.mono' (integrable_const (K * r ^ α + |w z|))
      (hcw.aestronglyMeasurable hU.measurableSet)
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    rw [Real.norm_eq_abs]
    exact (abs_sub_abs_le_abs_sub _ _).trans (hpair x hx z hz) |> sub_le_iff_le_add.mp
  intro x hx
  apply SpontaneousStochasticity.Perturb.perturb_sub_average_le hU.measurableSet
    (by rw [hv]; exact ENNReal.ofReal_ne_top)
    (by rw [hv, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]; exact pow_pos hr _) hi
  exact hpair x hx

private theorem forcing_load_ambient_bound {d : ℕ} (z : Vec d) {r α K A B : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hα₁ : α ≤ 1) (hK : 0 ≤ K) (hB : 0 ≤ B)
    {w : Vec d → ℝ} {D : Vec d → Vec d}
    (hw : HolderSeminormBoundOn (openCube z r) α K w)
    (hD : ∀ x ∈ openCube z r, ‖D x‖ ≤ A)
    (hLip : ∀ x ∈ openCube z r, ∀ y ∈ openCube z r, ‖D x - D y‖ ≤ B * ‖x - y‖) :
    HolderSeminormBoundOn (openCube z r) α (K * (A + r * B))
      (fun x => (w x - volumeAverage (openCube z r) w) • D x) := by
  have he : r ^ α * r ^ (1 - α) = r := by
    rw [← Real.rpow_add hr, add_sub_cancel, Real.rpow_one]
  rw [show K * (A + r * B) = K * A + (K * r ^ α) * (B * r ^ (1 - α)) by
    linear_combination -(K * B) * he]
  apply holderSeminormBoundOn_smul hK (mul_nonneg hK (Real.rpow_nonneg hr.le _)) _ _ _ hD
  · intro x hx y hy
    simpa only [sub_sub_sub_cancel_right] using hw x hx y hy
  · intro x hx
    rw [Real.norm_eq_abs]
    exact forcing_centering z hr hα hK hw x hx
  · intro x hx y hy
    refine (hLip x hx y hy).trans ?_
    have hp := forcing_power_downgrade (norm_nonneg (x - y))
      (forcing_norm_sub_le_side hr hx hy) hα hα₁
    rw [Real.rpow_one] at hp
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hp hB

private theorem forcing_holder_of_ambient {d : ℕ} {U : Set (Vec d)} {α K : ℝ}
    (hα : 0 ≤ α) (hK : 0 ≤ K) {F : Vec d → Vec d}
    (hF : HolderSeminormBoundOn U α K F) :
    pairingHolderSeminormOn U α (HilbertVec.ofVec ∘ F) ≤ ENNReal.ofReal ((d : ℝ) * K) := by
  apply SpontaneousStochasticity.Perturb.perturb_holder_le_of_pairs
  intro x hx y hy
  have hxy : ‖x - y‖ ≤ euclideanDist x y := by
    rw [euclideanDist, euclideanNorm_eq_norm_ofVec]
    exact HilbertVec.norm_le_norm_ofVec _
  change ‖HilbertVec.ofVec (F x) - HilbertVec.ofVec (F y)‖ ≤ _
  rw [← show HilbertVec.ofVec (F x - F y) =
    HilbertVec.ofVec (F x) - HilbertVec.ofVec (F y) from (HilbertVec.ofVecL d).map_sub _ _]
  calc
    _ ≤ (d : ℝ) * ‖F x - F y‖ := HilbertVec.norm_ofVec_le_mul_norm _
    _ ≤ (d : ℝ) * (K * ‖x - y‖ ^ α) := mul_le_mul_of_nonneg_left (hF x hx y hy) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hxy hα)
        (mul_nonneg (Nat.cast_nonneg _) hK)

private noncomputable def forcingFractionalConstant (d : ℕ) : ℝ :=
  (d : ℝ) * Algsuperdiff.Section4.Provider.Regularity.radialKernelConst d ((d : ℝ) - 3 / 4) ^
    (1 / 2 : ℝ)

private theorem forcingFractionalConstant_nonneg (d : ℕ) : 0 ≤ forcingFractionalConstant d := by
  unfold forcingFractionalConstant
  exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg
    (Algsuperdiff.Section4.Provider.Regularity.radialKernelConst_pos (by linarith)).le _)

private theorem forcing_fractional_of_ambient {d : ℕ} (hd : 1 ≤ d) (z : Vec d) (j : ℤ)
    {α K : ℝ} (hα : 3 / 4 ≤ α) (hK : 0 ≤ K) {F : Vec d → Vec d}
    (hF : HolderSeminormBoundOn (openCube z ((3 : ℝ) ^ j)) α K F) :
    ENNReal.ofReal (((3 : ℝ) ^ j) ^ (3 / 8 : ℝ)) * blockFractionalSeminorm z j F ≤
      ENNReal.ofReal (forcingFractionalConstant d * K * ((3 : ℝ) ^ j) ^ α) := by
  let r : ℝ := (3 : ℝ) ^ j
  let Q := originCube d j
  let s : FractionalOrder := ⟨3 / 8, by norm_num, by norm_num⟩
  let g := fun x => F (x + z)
  have hr : 0 < r := by positivity
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hmem {x : Vec d} (hx : x ∈ openCubeSet Q) : x + z ∈ openCube z r := by
    intro i _
    obtain ⟨hlo, hhi⟩ := mem_openCubeSet_originCube_iff.mp hx i
    change z i - r / 2 < x i + z i ∧ x i + z i < z i + r / 2
    exact ⟨by linarith only [hlo], by linarith only [hhi]⟩
  have hg : HolderSeminormBoundOn (openCubeSet Q) (3 / 4) (K * r ^ (α - 3 / 4)) g := by
    intro x hx y hy
    have hp := forcing_power_downgrade (norm_nonneg (x + z - (y + z)))
      (forcing_norm_sub_le_side hr (hmem hx) (hmem hy)) (by norm_num : (0 : ℝ) < 3 / 4) hα
    rw [add_sub_add_right_eq_sub] at hp
    have hb := hF (x + z) (hmem hx) (y + z) (hmem hy)
    rw [add_sub_add_right_eq_sub] at hb
    simpa only [g, mul_assoc] using hb.trans (mul_le_mul_of_nonneg_left hp hK)
  have hsemi := Algsuperdiff.Section4.Provider.Homogenization.cubeEuclideanWspESeminorm_le_of_holder
    (s' := s) (q := FiniteLpExponent.two)
    (mul_nonneg hK (Real.rpow_nonneg hr.le _))
    (by norm_num [s, FiniteLpExponent.two_exponent])
    (by norm_num [s, FiniteLpExponent.two_exponent]; linarith only [hd']) hg
  have hsemi' : blockFractionalSeminorm z j F ≤ ENNReal.ofReal
      (forcingFractionalConstant d * K * r ^ (α - 3 / 4) * r ^ (3 / 8 : ℝ)) := by
    refine hsemi.trans_eq (congrArg ENNReal.ofReal ?_)
    rw [cubeScaleFactor_originCube]
    simp only [s, FiniteLpExponent.two_exponent, ENNReal.toReal_ofNat,
      Algsuperdiff.Section4.Provider.Homogenization.cgGagliardoBeta]
    norm_num
    unfold forcingFractionalConstant
    congr 1
    ring
  refine (mul_le_mul_right hsemi' _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
  congr 1
  calc
    _ = forcingFractionalConstant d * K *
        (r ^ (α - 3 / 4) * (r ^ (3 / 8 : ℝ) * r ^ (3 / 8 : ℝ))) := by ring
    _ = _ := by
      rw [← Real.rpow_add hr, ← Real.rpow_add hr]
      congr 2
      ring

private theorem forcing_scalar_ambient {d : ℕ} (hd : 1 ≤ d) {U : Set (Vec d)}
    {α : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1) {w : Vec d → ℝ}
    (hw : pairingHolderSeminormOn U α w < ⊤) :
    HolderSeminormBoundOn U α ((d : ℝ) * (pairingHolderSeminormOn U α w).toReal) w := by
  intro x hx y hy
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hxy : euclideanDist x y ≤ (d : ℝ) * ‖x - y‖ := by
    rw [euclideanDist, euclideanNorm_eq_norm_ofVec]
    exact HilbertVec.norm_ofVec_le_mul_norm _
  calc
    _ ≤ (pairingHolderSeminormOn U α w).toReal * euclideanDist x y ^ α :=
      SpontaneousStochasticity.Perturb.perturb_pair_norm_le hw hx hy
    _ ≤ (pairingHolderSeminormOn U α w).toReal * ((d : ℝ) * ‖x - y‖) ^ α :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (euclideanDist_nonneg _ _) hxy hα)
        ENNReal.toReal_nonneg
    _ ≤ _ := by
      rw [Real.mul_rpow (Nat.cast_nonneg _) (norm_nonneg _), ← mul_assoc, mul_comm (d : ℝ)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le hd' hα₁).trans_eq
          (Real.rpow_one _)) ENNReal.toReal_nonneg) (Real.rpow_nonneg (norm_nonneg _) _)

private theorem forcing_scale_bound {T R α A B P D : ℝ}
    (hT : 0 < T) (hTR : T ≤ R) (hR : R ≤ 27 * T) (hα : 0 ≤ α) (hα₁ : α ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hP : 0 ≤ P) (hD : 0 ≤ D) :
    R ^ α * (D * P * (A + R * B)) ≤ 729 * D * (T * A + T ^ 2 * B) * T ^ (α - 1) * P := by
  have hRα : R ^ α ≤ 27 * T ^ α := by
    refine (Real.rpow_le_rpow (hT.le.trans hTR) hR hα).trans ?_
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 27) hT.le]
    exact mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 27) hα₁).trans_eq
        (Real.rpow_one _)) (Real.rpow_nonneg hT.le _)
  have hAB : A + R * B ≤ 27 * (A + T * B) := by
    have hh := mul_le_mul_of_nonneg_right hR hB
    linarith only [hh, hA]
  have hTα : T ^ α = T * T ^ (α - 1) := by
    calc
      T ^ α = T ^ (1 + (α - 1)) := by congr 1; ring
      _ = T * T ^ (α - 1) := by rw [Real.rpow_add hT, Real.rpow_one]
  calc
    _ ≤ (27 * T ^ α) * (D * P * (27 * (A + T * B))) :=
      mul_le_mul hRα (mul_le_mul_of_nonneg_left hAB (mul_nonneg hD hP))
        (mul_nonneg (mul_nonneg hD hP) (add_nonneg hA (mul_nonneg (hT.le.trans hTR) hB)))
        (by positivity)
    _ = _ := by rw [hTα]; ring

/-- The Hölder and order-3/8 seminorm estimate for the centered column-divergence
load in sections/05-contraction.tex:59–68, for the shells of this library. -/
theorem forcingHolderStmt_cond : forcingHolderStmt := by
  intro d
  let J := forcingFractionalConstant d
  let C := 1 + 729 * ((d : ℝ) + J) * (d : ℝ) ^ 3
  have hJ : 0 ≤ J := forcingFractionalConstant_nonneg d
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro m j hm hj z σ β hσ hβ hβ₁ U H hH _hskew w hw F
  let r : ℝ := (3 : ℝ) ^ j
  let t : ℝ := (3 : ℝ) ^ m
  let α : ℝ := 1 - β
  let P := pairingHolderSeminormOn U α w
  let A := eLpNorm (fun x => ShellField.matrixDerivativeNorm (fderiv ℝ H x)) ∞
    (volume.restrict U)
  let B := eLpNorm (fun x => ShellField.matrixSecondDerivativeNorm (fderiv ℝ (fderiv ℝ H) x))
    ∞ (volume.restrict U)
  have hr : 0 < r := by positivity
  have ht : 0 < t := by positivity
  have hα : 3 / 4 ≤ α := by dsimp only [α]; linarith only [hβ₁]
  have hα₁ : α ≤ 1 := by dsimp only [α]; linarith only [hβ]
  have hαpos : 0 < α := by linarith only [hα]
  have hrα (s : ℝ) (i : ℤ) : (3 : ℝ) ^ (s * (i : ℝ)) = ((3 : ℝ) ^ i) ^ s := by
    rw [← Real.rpow_intCast_mul (by norm_num : (0 : ℝ) ≤ 3), mul_comm s]
  rw [hrα (3 / 8) j, hrα (1 - β) m, hrα (-β) m]
  change ENNReal.ofReal σ⁻¹ *
      (ENNReal.ofReal (t ^ α) * pairingHolderSeminormOn U α (HilbertVec.ofVec ∘ F) +
        ENNReal.ofReal (r ^ (3 / 8 : ℝ)) * blockFractionalSeminorm z j F) ≤
    ENNReal.ofReal C *
      (ENNReal.ofReal σ⁻¹ * (ENNReal.ofReal t * A + ENNReal.ofReal ((3 : ℝ) ^ (2 * m)) * B)) *
        ENNReal.ofReal (t ^ (-β)) * P
  by_cases hd0 : d = 0
  · subst d
    have hF : F = 0 := Subsingleton.elim _ _
    have hker : ∀ (s : FractionalOrder) (q : FiniteLpExponent),
        cubeEuclideanWspKernel s q (fun x => F (x + z)) = 0 := fun _ _ => Subsingleton.elim _ _
    have hhol : pairingHolderSeminormOn U α (HilbertVec.ofVec ∘ F) = 0 := by
      rw [hF]
      simp [pairingHolderSeminormOn, Function.comp_apply]
    rw [hhol, blockFractionalSeminorm, cubeEuclideanWspESeminorm, hker, eLpNorm_zero,
      mul_zero, mul_zero, add_zero, mul_zero]
    exact zero_le
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
  have hscalar := forcing_scalar_ambient hd hαpos.le hα₁ hw
  by_cases hP : P = 0
  · have hs : P.toReal = 0 := by rw [hP, ENNReal.toReal_zero]
    have hc := forcing_centering z hr hαpos
      (mul_nonneg (Nat.cast_nonneg _) (ENNReal.toReal_nonneg (a := P))) hscalar
    change ∀ x ∈ U, |w x - volumeAverage U w| ≤ (d : ℝ) * P.toReal * r ^ α at hc
    rw [hs, mul_zero, zero_mul] at hc
    have hzero (x : Vec d) (hx : x ∈ U) : F x = 0 := by
      change (w x - volumeAverage U w) • blockColumnDivergence H x = 0
      have hx0 : w x - volumeAverage U w = 0 := by
        have h := abs_le.mp (hc x hx)
        linarith only [h.1, h.2]
      rw [hx0, zero_smul]
    have hambient : HolderSeminormBoundOn U α 0 F := by
      intro x hx y hy
      rw [hzero x hx, hzero y hy, sub_self, norm_zero, zero_mul]
    have hhol := forcing_holder_of_ambient hαpos.le le_rfl hambient
    have hfrac := forcing_fractional_of_ambient hd z j hα le_rfl hambient
    rw [mul_zero, ENNReal.ofReal_zero] at hhol
    rw [mul_zero, zero_mul, ENNReal.ofReal_zero] at hfrac
    rw [hP, mul_zero]
    calc
      _ ≤ ENNReal.ofReal σ⁻¹ * (ENNReal.ofReal (t ^ α) * 0 + 0) :=
        mul_le_mul_right (add_le_add (mul_le_mul_right hhol _) hfrac) _
      _ = 0 := by rw [mul_zero, add_zero, mul_zero]
  by_cases hAB : A = ⊤ ∨ B = ⊤
  · rcases hAB with ha | hb
    · rw [ha, ENNReal.mul_top (by positivity : ENNReal.ofReal t ≠ 0), top_add,
        ENNReal.mul_top (by positivity : ENNReal.ofReal σ⁻¹ ≠ 0),
        ENNReal.mul_top (by positivity : ENNReal.ofReal C ≠ 0),
        ENNReal.top_mul (by positivity : ENNReal.ofReal (t ^ (-β)) ≠ 0), ENNReal.top_mul hP]
      exact le_top
    · rw [hb, ENNReal.mul_top (by positivity : ENNReal.ofReal ((3 : ℝ) ^ (2 * m)) ≠ 0),
        add_top, ENNReal.mul_top (by positivity : ENNReal.ofReal σ⁻¹ ≠ 0),
        ENNReal.mul_top (by positivity : ENNReal.ofReal C ≠ 0),
        ENNReal.top_mul (by positivity : ENNReal.ofReal (t ^ (-β)) ≠ 0), ENNReal.top_mul hP]
      exact le_top
  obtain ⟨hA, hB⟩ := not_or.mp hAB
  have hball : U = Metric.ball z (r / 2) := Classical.openCube_eq_supBall z hr
  have hU : IsOpen U := hball ▸ Metric.isOpen_ball
  have hconv : Convex ℝ U := hball ▸ convex_ball z (r / 2)
  obtain ⟨hdiv, hLip⟩ := forcing_divergence_bounds hU hconv hH hA hB
  let K := (d : ℝ) ^ 3 * P.toReal * (A.toReal + r * B.toReal)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hload : HolderSeminormBoundOn U α K F := by
    convert forcing_load_ambient_bound z hr hαpos hα₁ (by positivity)
      (by positivity) hscalar hdiv hLip using 1
    dsimp only [K]
    ring
  have hhol := forcing_holder_of_ambient hαpos.le hK hload
  have hfrac := forcing_fractional_of_ambient hd z j hα hK hload
  have htr : t ≤ r := zpow_le_zpow_right₀ (by norm_num) hm
  have hrt : r ≤ 27 * t := by
    have hh := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hj
    rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_ofNat, mul_comm, show (3 : ℝ) ^ (3 : ℕ) = 27 by norm_num] at hh
    exact hh
  have hta : t ^ α ≤ r ^ α := Real.rpow_le_rpow ht.le htr hαpos.le
  have hbound :
      ENNReal.ofReal (t ^ α) * pairingHolderSeminormOn U α (HilbertVec.ofVec ∘ F) +
        ENNReal.ofReal (r ^ (3 / 8 : ℝ)) * blockFractionalSeminorm z j F ≤
      ENNReal.ofReal (C * (t * A.toReal + t ^ 2 * B.toReal) * t ^ (-β) * P.toReal) := by
    refine (add_le_add (mul_le_mul_right hhol _) hfrac).trans ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← ENNReal.ofReal_add (by positivity)
      (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ((d : ℝ) + J) * (r ^ α * K) := by
        have h := mul_le_mul_of_nonneg_right hta (show 0 ≤ (d : ℝ) * K by positivity)
        change t ^ α * ((d : ℝ) * K) + J * K * r ^ α ≤ _
        linarith only [h]
      _ ≤ _ := by
        have h := forcing_scale_bound ht htr hrt hαpos.le hα₁
          (ENNReal.toReal_nonneg (a := A)) (ENNReal.toReal_nonneg (a := B))
          (ENNReal.toReal_nonneg (a := P)) (pow_nonneg (Nat.cast_nonneg d) 3)
        rw [show α - 1 = -β by dsimp only [α]; ring] at h
        refine (mul_le_mul_of_nonneg_left h (add_nonneg (Nat.cast_nonneg _) hJ)).trans ?_
        dsimp only [C]
        linarith only [show 0 ≤ (t * A.toReal + t ^ 2 * B.toReal) * t ^ (-β) * P.toReal by positivity]
  refine (mul_le_mul_right hbound _).trans_eq ?_
  rw [show (3 : ℝ) ^ (2 * m) = t ^ 2 by
    rw [two_mul, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), pow_two]]
  have hPfin : P ≠ ⊤ := hw.ne
  conv_rhs => rw [← ENNReal.ofReal_toReal hA, ← ENNReal.ofReal_toReal hB,
    ← ENNReal.ofReal_toReal hPfin]
  repeat rw [← ENNReal.ofReal_mul (by positivity)]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  repeat rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end SpontaneousStochasticity.Blocksetup
