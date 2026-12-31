module

public import SpontaneousStochasticity.Reinsert.Diff.CenteredLoad
public import SpontaneousStochasticity.Interfaces.Blocksetup
import SpontaneousStochasticity.Reinsert.Diff.BumpBounds
import SpontaneousStochasticity.Reinsert.Diff.CutoffJet
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Perturb.HolderCalculus
import SpontaneousStochasticity.Resolvent.Killed.Variational
import Algsuperdiff.Section5.Support.ShellPerturbation

/-! # The bump-localized load in the reinsertion diffusivity identity -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization Homogenization.Book.Ch02 Homogenization.Book.Ch03.ABK26 MeasureTheory
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section5.Support
open Interfaces.Blocksetup Blocks Pairing
open scoped ENNReal Matrix.Norms.Elementwise

private theorem reinsertion_essSup_bound {d : ℕ} {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) {f : Vec d → ℝ} (hf : Continuous f)
    (hn : ∀ x, 0 ≤ f x) :
    let M := eLpNorm f ∞ (volume.restrict U)
    M < ∞ ∧ ∀ x ∈ U, f x ≤ M.toReal := by
  intro M
  obtain ⟨C, hC⟩ := hU.isBoundedDomain.isBounded.isCompact_closure.exists_bound_of_continuousOn
    hf.continuousOn
  have hm : MemLp f ∞ (volume.restrict U) :=
    memLp_top_of_bound hf.aestronglyMeasurable C
      ((ae_restrict_mem hU.isOpen.measurableSet).mono fun x hx => hC x (subset_closure hx))
  have he : ∀ᵐ x ∂volume.restrict U, max (f x - M.toReal) 0 = 0 := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume.restrict U)] with x hx
    rw [← eLpNorm_exponent_top hf.aestronglyMeasurable, Real.enorm_eq_ofReal (hn x)] at hx
    have h := ENNReal.toReal_mono hm.eLpNorm_ne_top hx
    rw [ENNReal.toReal_ofReal (hn x)] at h
    exact max_eq_right (sub_nonpos.mpr h)
  exact ⟨hm.eLpNorm_lt_top, fun x hx =>
    sub_nonpos.mp ((le_max_left _ _).trans_eq (Measure.eqOn_open_of_ae_eq he hU.isOpen
      ((hf.sub continuous_const).max continuous_const).continuousOn continuousOn_const hx))⟩

private theorem reinsertion_sup_bound {d : ℕ} {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) {K : CoeffField d} (hK : Continuous K)
    (x : Vec d) (hx : x ∈ U) :
    ‖K x‖ ≤ skewSupNorm U K := by
  obtain ⟨C, hC⟩ := hU.isBoundedDomain.isBounded.isCompact_closure.exists_bound_of_continuousOn
    (ShellField.continuous_matrixOperatorNorm.comp hK).continuousOn
  refine (norm_le_matrixOperatorNorm _).trans (le_ciSup (f := fun y : U => matrixOperatorNorm (K y)) ?_ ⟨x, hx⟩)
  refine ⟨C, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact (Real.le_norm_self _).trans (hC y (subset_closure y.2))

private theorem reinsertion_scaled_bump_budget {r J d S T W : ℝ} (hr : 0 < r)
    (hJ : 0 ≤ J) (hd : 1 ≤ d) (hS : 0 ≤ S) (_hT : 0 ≤ T) (hW : 0 ≤ W) :
    r * (d * (J * (d * T) + J * r⁻¹ * S)) +
      r ^ 2 * (d * (J * (d * W) + 2 * (J * r⁻¹) * (d * T) + J * (r⁻¹)^2 * S)) ≤
      3 * d ^ 2 * J * (S + r * T + r ^ 2 * W) := by
  have hd0 : 0 ≤ d := zero_le_one.trans hd
  calc
    _ = (2 * d * J) * S + (3 * d ^ 2 * J) * (r * T) + (d ^ 2 * J) * (r ^ 2 * W) := by
      field_simp
      ring
    _ ≤ (3 * d ^ 2 * J) * S + (3 * d ^ 2 * J) * (r * T) +
        (3 * d ^ 2 * J) * (r ^ 2 * W) := by
      have hd₂ : d ≤ d ^ 2 := by nlinarith only [mul_nonneg hd0 (sub_nonneg.mpr hd)]
      have hfirst : 2 * d * J ≤ 3 * d ^ 2 * J :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hd₂, hd0]) hJ
      have hlast : d ^ 2 * J ≤ 3 * d ^ 2 * J :=
        mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg d]) hJ
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hfirst hS) le_rfl)
        (mul_le_mul_of_nonneg_right hlast (mul_nonneg (sq_nonneg r) hW))
    _ = _ := by ring

/-- The spatial estimate in sections/05-contraction.tex:362–365.
The stream value term arises when a derivative falls on the bump. -/
theorem exists_reinsertion_cutoff_load_spatial (d : ℕ) (hd : 2 ≤ d) (ζ : Vec d → ℝ)
    (hζ : ContDiff ℝ 2 ζ) (hζc : HasCompactSupport ζ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (σ β : ℝ), 0 < σ → 0 ≤ β → β ≤ 1 / 4 →
      let r := (3 : ℝ) ^ m
      let U := openCube (0 : Vec d) r
      let Q := originCube d m
      let χ := fun x => (1 / 2 : ℝ) * ζ (r⁻¹ • x)
      let s : FractionalOrder := ⟨1 / 4, by norm_num, by norm_num⟩
      ∀ (K : CoeffField d), ContDiff ℝ 2 K →
      ∀ (V : Set (Vec d)), U ⊆ V →
      ∀ (w : Vec d → ℝ) (g : Vec d → Vec d), IntegrableOn w U →
      pairingHolderSeminormOn V (1 - β) w < ⊤ →
      let F := fun x => (w x - volumeAverage U w) •
        (χ x • blockColumnDivergence K x +
          matVecMul (K x).transpose (fun i => (fderiv ℝ χ x) (basisVec i)))
      MemCubeEuclideanFullWsp Q s FiniteLpExponent.two F ∧
        eLpNorm (fun x => HilbertVec.ofVec (F x)) 2 (normalizedCubeMeasure Q) +
          ENNReal.ofReal (r ^ (1 / 4 : ℝ)) * cubeEuclideanWspESeminorm Q s FiniteLpExponent.two F ≤
          ENNReal.ofReal (C * σ) *
            (ENNReal.ofReal σ⁻¹ * ENNReal.ofReal (skewSupNorm U K) + forcingHolderGauge m σ U K) *
            holderPairNorm m β σ V w g := by
  obtain ⟨J, hJ, HJ⟩ := reinsertion_dilated_bump_bounds ζ hζ hζc
  obtain ⟨C, hC, HC⟩ := reinsertion_quarter_centered_load d hd
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  refine ⟨C * (3 * (d : ℝ) ^ 2 * J), by positivity, ?_⟩
  intro m σ β hσ hβ hβ' r U Q χ s K hK V hUV w g hw hV F
  have hr : 0 < r := by positivity
  have hU := Resolvent.killed_openCube_domain (0 : Vec d) r
  let S := skewSupNorm U K
  let T := eLpNorm (fun x => ShellField.matrixDerivativeNorm (fderiv ℝ K x)) ∞ (volume.restrict U)
  let W := eLpNorm (fun x => ShellField.matrixSecondDerivativeNorm (fderiv ℝ (fderiv ℝ K) x))
    ∞ (volume.restrict U)
  have hS (x : Vec d) (hx : x ∈ U) : ‖K x‖ ≤ S := reinsertion_sup_bound hU hK.continuous x hx
  have hs : 0 ≤ S := (norm_nonneg _).trans (hS 0 (by
    rw [show U = Metric.ball (0 : Vec d) (r / 2) from Classical.openCube_eq_supBall 0 hr]
    exact Metric.mem_ball_self (half_pos hr)))
  obtain ⟨hT, hT'⟩ := reinsertion_essSup_bound hU
    (ShellField.matrixDerivativeNorm_continuous.comp (hK.continuous_fderiv (by norm_num)))
    (fun _ => ShellField.matrixDerivativeNorm_nonneg _)
  have hKd := hK.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  obtain ⟨hW, hW'⟩ := reinsertion_essSup_bound hU
    (ShellField.matrixSecondDerivativeNorm_continuous.comp (hKd.continuous_fderiv (by norm_num)))
    (fun _ => ShellField.matrixSecondDerivativeNorm_nonneg _)
  have hT₁ (x : Vec d) (hx : x ∈ U) : ‖fderiv ℝ K x‖ ≤ d * T.toReal :=
    (norm_le_dim_mul_matrixDerivativeNorm _).trans
      (mul_le_mul_of_nonneg_left (hT' x hx) (Nat.cast_nonneg _))
  have hW₁ (x : Vec d) (hx : x ∈ U) : ‖fderiv ℝ (fderiv ℝ K) x‖ ≤ d * W.toReal :=
    (norm_le_dim_mul_matrixSecondDerivativeNorm _).trans
      (mul_le_mul_of_nonneg_left (hW' x hx) (Nat.cast_nonneg _))
  obtain ⟨hχ, hχb⟩ := HJ r hr
  let A := (d : ℝ) * (J * (d * T.toReal) + J * r⁻¹ * S)
  let B := (d : ℝ) * (J * (d * W.toReal) + 2 * (J * r⁻¹) * (d * T.toReal) + J * (r⁻¹)^2 * S)
  obtain ⟨hD, hLip⟩ := reinsertion_cutoff_divergence_bounds hU.convex χ K hχ hK
    J (J * r⁻¹) (J * (r⁻¹)^2) S (d * T.toReal) (d * W.toReal)
    (fun x _ => (hχb x).1) (fun x _ => (hχb x).2.1) (fun x _ => (hχb x).2.2)
    hS hT₁ hW₁
  have hP := Perturb.perturb_holder_mono (α := 1 - β) (f := w) hUV
  obtain ⟨hm, hn⟩ := HC m β hβ hβ' w (blockColumnDivergence (fun x => χ x • K x))
    A B (by dsimp only [A]; positivity) (by dsimp only [B]; positivity)
    hw (hP.trans_lt hV) hD hLip
  have he : (fun x => (w x - volumeAverage U w) • blockColumnDivergence (fun y => χ y • K y) x) = F :=
    funext fun x => congrArg ((w x - volumeAverage U w) • ·)
      (reinsertion_cutoff_divergence_apply χ K (hχ.differentiable (by norm_num))
        (hK.differentiable (by norm_num)) x)
  rw [he] at hm hn
  refine ⟨hm, hn.trans ?_⟩
  have hb : r * A + r ^ 2 * B ≤ 3 * (d : ℝ) ^ 2 * J * (S + r * T.toReal + r ^ 2 * W.toReal) :=
    reinsertion_scaled_bump_budget hr hJ.le hd' hs ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hN : ENNReal.ofReal (r ^ (-β)) * pairingHolderSeminormOn U (1 - β) w ≤
      holderPairNorm m β σ V w g := by
    unfold holderPairNorm
    have hscale : r ^ (-β) = (3 : ℝ) ^ (-β * (m : ℝ)) := by
      dsimp only [r]
      rw [← Real.rpow_intCast_mul (by norm_num : (0 : ℝ) ≤ 3), mul_comm]
    rw [hscale]
    exact (mul_le_mul_right hP _).trans le_self_add
  have hG : ENNReal.ofReal (S + r * T.toReal + r ^ 2 * W.toReal) =
      ENNReal.ofReal σ *
        (ENNReal.ofReal σ⁻¹ * ENNReal.ofReal S + forcingHolderGauge m σ U K) := by
    have hr₂ : (3 : ℝ) ^ (2 * m) = r ^ 2 := by
      dsimp only [r]
      rw [mul_comm, zpow_mul, zpow_ofNat]
    rw [forcingHolderGauge, hr₂]
    change ENNReal.ofReal (S + r * T.toReal + r ^ 2 * W.toReal) =
      ENNReal.ofReal σ * (ENNReal.ofReal σ⁻¹ * ENNReal.ofReal S +
        ENNReal.ofReal σ⁻¹ * (ENNReal.ofReal r * T + ENNReal.ofReal (r ^ 2) * W))
    have hTfin : T ≠ ∞ := hT.ne
    have hWfin : W ≠ ∞ := hW.ne
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add hs (by positivity),
      ENNReal.ofReal_mul hr.le, ENNReal.ofReal_mul (sq_nonneg r),
      ENNReal.ofReal_toReal hTfin, ENNReal.ofReal_toReal hWfin, ← mul_add,
      ← mul_assoc (ENNReal.ofReal σ), ← ENNReal.ofReal_mul hσ.le, mul_inv_cancel₀ hσ.ne',
      ENNReal.ofReal_one, one_mul]
    rw [add_assoc]
  calc
    _ = ENNReal.ofReal C * ENNReal.ofReal (r * A + r ^ 2 * B) *
        (ENNReal.ofReal (r ^ (-β)) * pairingHolderSeminormOn U (1 - β) w) := by
      have hA : 0 ≤ r * A + r ^ 2 * B := by dsimp only [A, B]; positivity
      rw [ENNReal.ofReal_mul (mul_nonneg hC.le hA)]
      rw [ENNReal.ofReal_mul hC.le]
      ac_rfl
    _ ≤ ENNReal.ofReal C *
        ENNReal.ofReal (3 * (d : ℝ) ^ 2 * J * (S + r * T.toReal + r ^ 2 * W.toReal)) *
        holderPairNorm m β σ V w g :=
      mul_le_mul' (mul_le_mul_right (ENNReal.ofReal_le_ofReal hb) _) hN
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 3 * (d : ℝ) ^ 2 * J), hG,
        ENNReal.ofReal_mul (by positivity : 0 ≤ C * (3 * (d : ℝ) ^ 2 * J)),
        ENNReal.ofReal_mul hC.le]
      dsimp only [S]
      ac_rfl

end SpontaneousStochasticity.Reinsert
