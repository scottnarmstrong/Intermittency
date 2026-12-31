module

public import AnomalousScaling.LocalStability.Reg.GradientDecay
public import Algsuperdiff.StochasticProcess.Common.Regularity.Campanato.CubeOscillationHolder
public import Algsuperdiff.StochasticProcess.Common.Regularity.Campanato.TriadicRadii
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.CampanatoGeometry
import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.LocalRepresentativeGlue
import Algsuperdiff.Section4.Provider.ExcessDecay.CoarseMeanComparison
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepOddValue
import Algsuperdiff.Section4.Provider.ExcessDecay.SlopeStabilityEndpoints

/-!
# Reading gradient decay on sup-balls

A geometric sequence of Euclidean balls gives decay on the intervening sup-balls.
Campanato embedding then gives a bounded Hölder representative on the interior set.
-/

public section

namespace AnomalousScaling.LocalStability.Reg

open Homogenization MeasureTheory Filter Metric
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato
open scoped ENNReal

noncomputable section

variable {d : ℕ}

private theorem reg_coord_normalizedL2On {W : Set (Vec d)} {f : Vec d → Vec d}
    (hf : MemVectorL2 W f) (i : Fin d) :
    normalizedL2On W (fun x ↦ f x i) ≤ vectorNormalizedL2On W f := by
  unfold vectorNormalizedL2On normalizedL2On volumeAverage
  apply Real.sqrt_le_sqrt
  refine mul_le_mul_of_nonneg_left (integral_mono_ae ((memLp_pi_iff.mp hf) i).integrable_sq ?_ ?_)
    (inv_nonneg.mpr ENNReal.toReal_nonneg)
  · change IntegrableOn (fun x ↦ euclideanNorm (f x) ^ 2) W
    simpa only [euclideanNorm_sq] using integrableOn_vecNormSq_of_memVectorL2 hf
  · exact Eventually.of_forall fun x ↦ by
      change f x i ^ 2 ≤ euclideanNorm (f x) ^ 2
      rw [← sq_abs (f x i), ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm (f x) i).trans
        (norm_le_euclideanNorm _)) 2

private theorem reg_supBall_budget [NeZero d] {R t : ℝ} (hR : 0 < R)
    (ht : 0 < t) (ht₁ : t < 1) {z : Vec d} {f : Vec d → Vec d}
    (hf : MemVectorL2 (euclideanBall z R) f) {G : ℝ} (hG : 0 ≤ G)
    (hdec : ∀ n : ℕ, let V := euclideanBall z ((t ^ 2) ^ n * R)
      vectorNormalizedL2On V f ≤ G ∧
        ∃ p : Vec d, vectorNormalizedL2On V (fun y ↦ f y - p) ≤ t ^ n * G) :
    ∀ r : ℝ, 0 < r → r ≤ R / d → ∀ i : Fin d,
      normalizedL2On (ball z r) (fun y ↦ f y i) ≤
          metricToEuclideanVolumePrice d * Real.sqrt ((t ^ 2)⁻¹ ^ d) * G ∧
      normalizedL2On (ball z r) (fun y ↦ f y i - volumeAverage (ball z r) (fun x ↦ f x i)) ≤
          metricToEuclideanVolumePrice d * Real.sqrt ((t ^ 2)⁻¹ ^ d) *
            (Real.sqrt ((d : ℝ) / R) / t) * G * Real.sqrt r := by
  intro r hr hrR i
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  let θ := t ^ 2
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθ₁ : θ < 1 := by dsimp [θ]; nlinarith
  have hsmall : (d : ℝ) * r / R ≤ 1 := by
    rw [div_le_one hR, mul_comm, ← le_div_iff₀ hd]
    exact hrR
  obtain ⟨n, hlo, hhi⟩ :=
    exists_nat_pow_near_of_lt_one (show 0 < (d : ℝ) * r / R by positivity) hsmall hθ hθ₁
  rw [lt_div_iff₀ hR] at hlo
  rw [div_le_iff₀ hR] at hhi
  let ρ := θ ^ n * R
  let V := euclideanBall z ρ
  let W := ball z r
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρR : ρ ≤ R :=
    mul_le_of_le_one_left hR.le (pow_le_one₀ hθ.le hθ₁.le)
  have hsub : W ⊆ V := (metricBall_subset_euclideanBall_dimension z r).trans
    (fun _ hx ↦ hx.trans_le (pow_le_pow_left₀ (by positivity) hhi 2))
  have hsubR : V ⊆ euclideanBall z R := fun _ hx ↦
    hx.trans_le (pow_le_pow_left₀ hρ.le hρR 2)
  have hWV : 0 < (volume V).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg
    (Ne.symm (Homogenization.Book.Ch01.volume_euclideanBall_toReal_ne_zero z hρ))
  have hWW : 0 < (volume W).toReal := volume_metricBall_toReal_pos z hr
  have hρprice : ρ ≤ (d : ℝ) * r * θ⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hθ]
    simpa only [ρ, pow_succ, mul_assoc, mul_comm, mul_left_comm] using hlo.le
  let P := metricToEuclideanVolumePrice d * Real.sqrt (θ⁻¹ ^ d)
  have hP : 0 ≤ P := mul_nonneg (metricToEuclideanVolumePrice_nonneg d) (Real.sqrt_nonneg _)
  have hratio : Real.sqrt ((volume V).toReal / (volume W).toReal) ≤ P := by
    rw [volume_euclideanBall_toReal_eq_unit_mul_pow z hρ]
    refine (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le hρprice _) ENNReal.toReal_nonneg)
      hWW.le)).trans_eq ?_
    have hbase := volume_euclideanBall_toReal_eq_unit_mul_pow z
      (show 0 < (d : ℝ) * r by positivity)
    rw [mul_pow, ← mul_assoc, ← hbase, mul_div_right_comm, Real.sqrt_mul (by positivity)]
    rw [sqrt_volume_euclideanBall_dimension_div_metricBall z hr]
  have htbound : t ^ n ≤ (Real.sqrt ((d : ℝ) / R) / t) * Real.sqrt r := by
    have hsq : (t ^ n) ^ 2 ≤ ((d : ℝ) / R * r) / θ := by
      rw [← pow_mul, mul_comm n 2, pow_mul, le_div_iff₀ hθ]
      have h := (le_div_iff₀ hR).2 hlo.le
      rw [pow_succ] at h
      convert h using 1; ring
    have hh := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (pow_nonneg ht.le _), Real.sqrt_div (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_sq ht.le, mul_div_right_comm] at hh
  have hfV : MemVectorL2 V f := hf.mono_measure (Measure.restrict_mono hsubR le_rfl)
  let : IsFiniteMeasure (volumeMeasureOn V) :=
    Homogenization.Book.Ch01.isFiniteMeasure_volumeMeasureOn_euclideanBall z ρ
  let : IsFiniteMeasure (volumeMeasureOn W) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  have hres {F : Vec d → Vec d} (hF : MemVectorL2 V F) :
      vectorNormalizedL2On W F ≤ P * vectorNormalizedL2On V F :=
    (vectorNormalizedL2On_le_of_subset hsub hWV hWW
      (memHilbertVectorL2_hilbertifyVecField hF)).trans
        (mul_le_mul_of_nonneg_right hratio (normalizedL2On_nonneg _ _))
  obtain ⟨he, p, hp⟩ := hdec n
  have hfW := hfV.mono_measure (Measure.restrict_mono hsub le_rfl)
  constructor
  · exact (reg_coord_normalizedL2On hfW i).trans ((hres hfV).trans (mul_le_mul_of_nonneg_left he hP))
  have hi := (memLp_pi_iff.mp hfW) i
  refine (normalizedL2On_sub_average_le_sub_const (ENNReal.toReal_pos_iff.mp hWW).1
    measure_ball_lt_top.ne (hi.integrable (by norm_num)) hi.integrable_sq (p i)).trans ?_
  have hfp : MemVectorL2 V (fun x ↦ f x - p) := hfV.sub (memVectorL2_const p)
  calc
    _ ≤ vectorNormalizedL2On W (fun x ↦ f x - p) :=
      reg_coord_normalizedL2On (hfp.mono_measure (Measure.restrict_mono hsub le_rfl)) i
    _ ≤ P * vectorNormalizedL2On V (fun x ↦ f x - p) := hres hfp
    _ ≤ P * (t ^ n * G) := mul_le_mul_of_nonneg_left hp hP
    _ ≤ P * (((Real.sqrt ((d : ℝ) / R) / t) * Real.sqrt r) * G) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htbound hG) hP
    _ = _ := by dsimp only [P]; ring

/-- A common interior radius and a uniform energy budget give a bounded Hölder representative
of a vector field. The geometric decay is measured on Euclidean balls about every centre in
the interior set. -/
theorem exists_regRepresentative_of_gradientDecay [NeZero d] {c : Vec d} {Rm R t : ℝ}
    (hR : 0 < R) (hRm : R ≤ Rm) (ht : 0 < t) (ht₁ : t < 1)
    {S : Set (Vec d)} (hS : IsOpen S) (hmargin : ∀ z ∈ S, ball z R ⊆ ball c Rm)
    {f : Vec d → Vec d} (hf : MemVectorL2 (ball c Rm) f) {G : ℝ} (hG : 0 ≤ G)
    (hdec : ∀ z ∈ S, ∀ n : ℕ, let V := euclideanBall z ((t ^ 2) ^ n * R)
      vectorNormalizedL2On V f ≤ G ∧
        ∃ p : Vec d, vectorNormalizedL2On V (fun y ↦ f y - p) ≤ t ^ n * G) :
    ∃ g : Vec d → Vec d, ContinuousOn g S ∧ g =ᵐ[volume.restrict S] f ∧
      let P := metricToEuclideanVolumePrice d * Real.sqrt ((t ^ 2)⁻¹ ^ d)
      let T := campanatoTailConstant (1 / 2) * ballVolumePrice 6 d
      let K := (d : ℝ) * P * (1 + T / t)
      (∀ z ∈ S, euclideanNorm (g z) ≤ K * G) ∧
      ∀ x ∈ S, ∀ y ∈ S,
        euclideanNorm (g x - g y) ≤ ((d : ℝ) * clipLocalHolderConstant d (1 / 2) *
          P * (Real.sqrt d / t) + 2 * K * Real.sqrt (3 * d)) *
            (G / Real.sqrt R) * Real.sqrt (euclideanNorm (x - y)) := by
  classical
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.pos d
  let Rtop := R / (d : ℝ)
  let r := Rtop / 3
  let W := ball c Rm
  let P := metricToEuclideanVolumePrice d * Real.sqrt ((t ^ 2)⁻¹ ^ d)
  let T := campanatoTailConstant (1 / 2) * ballVolumePrice 6 d
  let K := (d : ℝ) * P * (1 + T / t)
  let B := P * (Real.sqrt ((d : ℝ) / R) / t) * G
  have hP : 0 ≤ P := mul_nonneg (metricToEuclideanVolumePrice_nonneg d) (Real.sqrt_nonneg _)
  have hT : 0 ≤ T :=
    mul_nonneg (campanatoTailConstant_pos (by norm_num : (0 : ℝ) < 1 / 2)).le
      (ballVolumePrice_nonneg _ _)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hrt : 0 < Rtop := by dsimp [Rtop]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hrTop : r ≤ Rtop := by dsimp [r]; linarith
  have htop : Rtop ≤ R := div_le_self hR.le hd
  have htopm : Rtop ≤ Rm := htop.trans hRm
  have hSW : S ⊆ W := fun x hx ↦ hmargin x hx (mem_ball_self hR)
  have hballs : ∀ x ∈ S, ∀ ρ : ℝ, ρ ≤ Rtop → ball x ρ ⊆ W :=
    fun x hx ρ hρ ↦ (ball_subset_ball (hρ.trans htop)).trans (hmargin x hx)
  let F (i : Fin d) := W.indicator (fun x ↦ f x i)
  have hFm (i : Fin d) : MemLp (F i) 2 (volume.restrict W) := by
    have hi : MemLp (fun x ↦ f x i) 2 (volume.restrict W) := (memLp_pi_iff.mp hf) i
    refine hi.ae_eq ?_
    filter_upwards [self_mem_ae_restrict (μ := volume) (s := W) isOpen_ball.measurableSet]
      with x hx
    exact (Set.indicator_of_mem hx (fun y ↦ f y i)).symm
  let : IsFiniteMeasure (volume.restrict W) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  have hFint (i : Fin d) : LocallyIntegrable (F i) volume := by
    have hi : IntegrableOn (fun x ↦ f x i) W :=
      ((memLp_pi_iff.mp hf) i).integrable (by norm_num)
    exact (IntegrableOn.integrable_indicator hi isOpen_ball.measurableSet).locallyIntegrable
  have hbud (i : Fin d) (x : Vec d) (hx : x ∈ S) (ρ : ℝ) (hρ : 0 < ρ) (hρt : ρ ≤ Rtop) :
      normalizedL2On (ball x ρ) (F i) ≤ P * G ∧
      normalizedL2On (ball x ρ)
        (fun y ↦ F i y - volumeAverage (ball x ρ) (F i)) ≤ B * Real.sqrt ρ := by
    have hsub := hballs x hx ρ hρt
    have hF : F i =ᵐ[volume.restrict (ball x ρ)] (fun x ↦ f x i) := by
      filter_upwards [self_mem_ae_restrict isOpen_ball.measurableSet] with y hy
      exact Set.indicator_of_mem (hsub hy) _
    have hmean : volumeAverage (ball x ρ) (F i) = volumeAverage (ball x ρ) (fun x ↦ f x i) := by
      unfold volumeAverage
      rw [integral_congr_ae hF]
    have he : (fun y ↦ F i y - volumeAverage (ball x ρ) (F i)) =ᵐ[volume.restrict (ball x ρ)]
        (fun y ↦ f y i - volumeAverage (ball x ρ) (fun x ↦ f x i)) := by
      filter_upwards [hF] with y hy
      rw [hy, hmean]
    rw [normalizedL2On_congr_ae hF, normalizedL2On_congr_ae he]
    exact reg_supBall_budget hR ht ht₁
      (hf.mono_measure (Measure.restrict_mono
        ((euclideanBall_subset_metricBall hR).trans (hmargin x hx)) le_rfl)) hG
      (hdec x hx) ρ hρ hρt i
  have hclip (x : Vec d) (hx : x ∈ S) (ρ : ℝ) (hρ : ρ ≤ Rtop) :
      clipBall c Rm x ρ = ball x ρ := Set.inter_eq_left.mpr (hballs x hx ρ hρ)
  have hcamp (i : Fin d) : HasClipCampanatoDecayOn c Rm S Rtop (1 / 2) B (F i) := by
    intro x hx ρ hρ hρt
    rw [hclip x hx ρ hρt, ← Real.sqrt_eq_rpow]
    exact (hbud i x hx ρ hρ hρt).2
  let g (x : Vec d) (i : Fin d) := campanatoRepresentative (F i) r x
  have hae : g =ᵐ[volume.restrict S] f := by
    have hcoord (i : Fin d) : ∀ᵐ x ∂volume.restrict S, g x i = f x i := by
      have hrep := campanatoRepresentative_ae_eq_of_clip hr hrTop htopm
        (by norm_num : (0 : ℝ) < 1 / 2) hSW (hFm i) (hcamp i) (hFint i)
      filter_upwards [ae_restrict_of_ae hrep, self_mem_ae_restrict hS.measurableSet] with x hx hxs
      exact (hx hxs).trans (Set.indicator_of_mem (hSW hxs) _)
    exact (ae_all_iff.2 hcoord).mono fun _ hx ↦ funext hx
  have hnear (i : Fin d) {x y : Vec d} (hx : x ∈ S) (hy : y ∈ S) (hxy : ‖x - y‖ ≤ r) :
      |g x i - g y i| ≤ clipLocalHolderConstant d (1 / 2) * B * Real.sqrt ‖x - y‖ := by
    rw [Real.sqrt_eq_rpow]
    exact abs_campanatoRepresentative_sub_le_clip hr (by dsimp [r]; linarith)
      htopm (by norm_num) hB hSW (hFm i) (hcamp i) hx hy hxy
  have hsmall (i : Fin d) (x : Vec d) (hx : x ∈ S) :
      |g x i| ≤ P * (1 + T / t) * G := by
    have htail := dist_clipCampanatoAverage_representative_le hr hrTop htopm
      (by norm_num : (0 : ℝ) < 1 / 2) hSW (hFm i) (hcamp i) hx 0
    rw [Real.dist_eq, clipCampanatoAverage, triadicRadius_zero, hclip x hx r hrTop,
      ← Real.sqrt_eq_rpow, abs_sub_comm] at htail
    let V := ball x r
    have hi := (hFm i).mono_measure (Measure.restrict_mono (hballs x hx r hrTop) le_rfl)
    let : IsFiniteMeasure (volume.restrict V) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact measure_ball_lt_top⟩
    have hmean := (abs_volumeAverage_le_normalizedL2On isOpen_ball.measurableSet
      (volume_metricBall_toReal_pos x hr) (hi.integrable (by norm_num)) hi.integrable_sq).trans
        (hbud i x hx r hr hrTop).1
    have hprice : Real.sqrt ((d : ℝ) / R) * Real.sqrt r ≤ 1 := by
      rw [← Real.sqrt_mul (by positivity), Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 1)]
      dsimp [r, Rtop]
      field_simp
      nlinarith
    have htail' : |g x i - volumeAverage V (F i)| ≤ T * P * G / t := by
      refine htail.trans ?_
      calc
        T * B * Real.sqrt r = (T * P * G / t) *
            (Real.sqrt ((d : ℝ) / R) * Real.sqrt r) := by dsimp [B]; ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) hprice
    calc
      |g x i| ≤ |g x i - volumeAverage V (F i)| + |volumeAverage V (F i)| := by
        simpa only [sub_add_cancel] using abs_add_le (g x i - volumeAverage V (F i))
          (volumeAverage V (F i))
      _ ≤ _ := (add_le_add htail' hmean).trans_eq (by ring)
  have hsup (x : Vec d) (hx : x ∈ S) : euclideanNorm (g x) ≤ K * G := by
    refine (euclideanNorm_le_dimension_mul_norm _).trans ?_
    have hb : ‖g x‖ ≤ P * (1 + T / t) * G :=
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ by
        rw [Real.norm_eq_abs]
        exact hsmall i x hx
    exact (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg d)).trans_eq (by dsimp [K]; ring)
  have hfarprice : 0 ≤ clipLocalHolderConstant d (1 / 2) :=
    clipLocalHolderConstant_nonneg d (by norm_num)
  let N := (d : ℝ) * clipLocalHolderConstant d (1 / 2) * P * (Real.sqrt d / t)
  let H := N + 2 * K * Real.sqrt (3 * d)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hpair (x : Vec d) (hx : x ∈ S) (y : Vec d) (hy : y ∈ S) :
      euclideanNorm (g x - g y) ≤ H * (G / Real.sqrt R) * Real.sqrt (euclideanNorm (x - y)) := by
    by_cases hxy : ‖x - y‖ ≤ r
    · have hh : ‖g x - g y‖ ≤ clipLocalHolderConstant d (1 / 2) * B * Real.sqrt ‖x - y‖ :=
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ by
          rw [Real.norm_eq_abs]
          exact hnear i hx hy hxy
      refine (euclideanNorm_le_dimension_mul_norm _).trans
        ((mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg d)).trans ?_)
      rw [show (d : ℝ) * (clipLocalHolderConstant d (1 / 2) * B * Real.sqrt ‖x - y‖) =
           N * (G / Real.sqrt R) * Real.sqrt ‖x - y‖ by
        dsimp only [N, B]; rw [Real.sqrt_div (Nat.cast_nonneg _)]; ring]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (show 0 ≤ 2 * K * Real.sqrt (3 * d) by positivity)) (by positivity))
        (Real.sqrt_le_sqrt (norm_le_euclideanNorm _)) (Real.sqrt_nonneg _) (by positivity)
    · have hdist : R ≤ (3 * (d : ℝ)) * euclideanNorm (x - y) := by
        have hdist' := (le_of_not_ge hxy).trans (norm_le_euclideanNorm _)
        have hmul := mul_le_mul_of_nonneg_left hdist' (by positivity : 0 ≤ 3 * (d : ℝ))
        convert hmul using 1
        dsimp [r, Rtop]
        field_simp
      have hh := Real.sqrt_le_sqrt hdist
      rw [Real.sqrt_mul (by positivity : 0 ≤ 3 * (d : ℝ))] at hh
      have hprice' : 1 ≤ Real.sqrt (3 * (d : ℝ)) * Real.sqrt (euclideanNorm (x - y)) /
          Real.sqrt R := (le_div_iff₀ (Real.sqrt_pos.2 hR)).2 (by simpa only [one_mul] using hh)
      have htri : euclideanNorm (g x - g y) ≤ euclideanNorm (g x) + euclideanNorm (g y) := by
        rw [euclideanNorm_eq_norm_ofVec, euclideanNorm_eq_norm_ofVec, euclideanNorm_eq_norm_ofVec,
          show HilbertVec.ofVec (g x - g y) = HilbertVec.ofVec (g x) - HilbertVec.ofVec (g y) from
            (HilbertVec.ofVecL d).map_sub _ _]
        exact norm_sub_le _ _
      calc
        _ ≤ 2 * K * G := htri.trans ((add_le_add (hsup x hx) (hsup y hy)).trans_eq (by ring))
        _ ≤ (2 * K * G) * _ := le_mul_of_one_le_right (by positivity) hprice'
        _ = (2 * K * Real.sqrt (3 * d)) * (G / Real.sqrt R) *
            Real.sqrt (euclideanNorm (x - y)) := by ring
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_left hN
  refine ⟨g, ?_, hae, hsup, hpair⟩
  apply continuousOn_pi.2
  intro i
  refine continuousOn_of_holderBound (by norm_num : (0 : ℝ) < 1 / 2)
    (show 0 ≤ H * (G / Real.sqrt R) * Real.sqrt d by positivity) ?_
  intro x hx y hy
  rw [← Real.sqrt_eq_rpow, ← Real.norm_eq_abs]
  calc
    _ ≤ euclideanNorm (g x - g y) :=
      (norm_le_pi_norm (g x - g y) i).trans (norm_le_euclideanNorm _)
    _ ≤ _ := hpair x hx y hy
    _ ≤ H * (G / Real.sqrt R) * Real.sqrt ((d : ℝ) * ‖x - y‖) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (euclideanNorm_le_dimension_mul_norm _))
        (by positivity)
    _ = _ := by rw [Real.sqrt_mul (Nat.cast_nonneg _)]; ring

end

end AnomalousScaling.LocalStability.Reg
