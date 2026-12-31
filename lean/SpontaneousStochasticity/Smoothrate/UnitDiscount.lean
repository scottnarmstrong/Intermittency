module

public import SpontaneousStochasticity.Smoothrate.ViscousOperator
public import SpontaneousStochasticity.Smoothrate.Projection
import SpontaneousStochasticity.Smoothrate.ViscousAdjoint
import SpontaneousStochasticity.Smoothrate.ProjectionError
import SpontaneousStochasticity.Smoothrate.Rates
import Mathlib.Tactic.NoncommRing

/-! # The norm rate at unit discount under the smoothing premise -/

public section

namespace SpontaneousStochasticity.Smoothrate

open Homogenization MeasureTheory Resolvent Set
open Interfaces.Smoothrate Interfaces.Closed
open DivergenceFormProcess.Form.ZeroTraceSobolev
open scoped ENNReal BigOperators

private theorem norm_smoothrate_operator_split {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (P T R : X →L[ℝ] X) (hP : star P = P) (hPn : ‖P‖ ≤ 1) :
    ‖T - R‖ ≤ ‖P * (T - R) * P‖ +
      (‖(1 - P) * T‖ + ‖(1 - P) * R‖) +
      (‖(1 - P) * star T‖ + ‖(1 - P) * star R‖) := by
  let D := T - R
  have he : D = P * D * P + (1 - P) * D + star ((1 - P) * (star D) * P) := by
    rw [star_mul, star_mul, hP, star_star, star_sub, star_one, hP]
    noncomm_ring
  have hD₁ : ‖(1 - P) * D‖ ≤ ‖(1 - P) * T‖ + ‖(1 - P) * R‖ := by
    dsimp only [D]
    rw [mul_sub]
    exact norm_sub_le _ _
  have hD₂ : ‖(1 - P) * star D‖ ≤ ‖(1 - P) * star T‖ + ‖(1 - P) * star R‖ := by
    dsimp only [D]
    rw [star_sub, mul_sub]
    exact norm_sub_le _ _
  have hab : ‖star ((1 - P) * (star D) * P)‖ ≤
      ‖(1 - P) * star T‖ + ‖(1 - P) * star R‖ := by
    rw [ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.norm_map]
    calc
      _ ≤ ‖(1 - P) * star D‖ * ‖P‖ := norm_mul_le _ _
      _ ≤ ‖(1 - P) * star D‖ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hPn (norm_nonneg ((1 - P) * star D))
      _ ≤ _ := hD₂
  change ‖D‖ ≤ _
  calc
    ‖D‖ = ‖P * D * P + (1 - P) * D + star ((1 - P) * star D * P)‖ := congrArg norm he
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add le_rfl hD₁)) hab)

/-- With the matrix event available and the source smoothing premise,
the unit-discount rate holds in operator norm for all positive viscosities
up to one. The rate constant is fixed before the viscosity and load. -/
theorem smoothrate_unit_discount {d : ℕ} [NeZero d] {gamma : ℝ} (hd : 0 < d)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d)) (kappa : ℝ) (hk : 0 < kappa)
    {Ecc Eop : Set (ShellSequence d)} (hE : isOperatorRateEvent hg P kappa Ecc Eop)
    (j : OmegaReg d gamma) (hj : j.1 ∈ Eop) (M : ℕ+) (adjoint : Bool) :
    let j' := if adjoint then killedNegateSample j else j
    let z : Vec d := 0
    let r := (3 : ℝ) ^ (M : ℕ)
    let Q := openCube z r
    ∀ (R : ScalarL2 Q →L[ℝ] ScalarL2 Q),
      isStrongKilledResolventLimit hg j' z r ⟨1, one_pos⟩ R →
      isOperatorSmoothing hg j' M R →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ nu : Ioi (0 : ℝ), (nu : ℝ) ≤ 1 →
          ‖smoothrateViscousOperator hg j' z r nu ⟨1, one_pos⟩ - R‖ ≤
            C * (nu : ℝ) ^ (kappa / (24 * (d : ℝ))) := by
  intro j' z r Q R hR hSmooth
  obtain ⟨_, Zstar, hZstar, hZ⟩ := hE.2.2.2 j hj M adjoint R hR
  obtain ⟨A, hA, hs₁, hs₀⟩ := hSmooth
  obtain ⟨B, hB, hproj⟩ := exists_smoothrate_projection_error d
  obtain ⟨K, hK, hmesh⟩ := exists_smoothrate_mesh_error d hd M kappa hk
  let ρ := kappa / (24 * (d : ℝ))
  let C₀ := Zstar + 4 * B * A * K
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  refine ⟨C₀ * (2 : ℝ) ^ ρ, mul_nonneg hC₀ (Real.rpow_nonneg (by norm_num) _), ?_⟩
  intro nu hnu
  obtain ⟨i, hi⟩ := exists_operator_viscosity_block nu.property hnu
  let ell := smoothrateMesh d kappa hk.le i
  let T := smoothrateViscousOperator hg j' z r nu ⟨1, one_pos⟩
  let J := smoothrateProjection d M ell
  let δ := (operatorCellSide M ell) ^ (5 / 8 : ℝ)
  let p := (1 + (i : ℝ)) ^ 2
  let a := (2 : ℝ) ^ (-kappa * (i : ℝ) / (24 * (d : ℝ)))
  let X := ScalarL2 Q
  have hδ : 0 ≤ δ := Real.rpow_nonneg (operatorCellSide_pos M ell).le _
  have hp : 1 ≤ p := by
    dsimp only [p]
    nlinarith only [Nat.cast_nonneg (α := ℝ) i, sq_nonneg (i : ℝ)]
  have hmat : ‖J * (T - R) * J‖ ≤ Zstar * a := by
    refine (norm_smoothrate_compression M ell (T - R)).trans ?_
    have hZpos : 0 ≤ Zstar * (2 : ℝ) ^ (-kappa * (i : ℝ) / 4) :=
      mul_nonneg hZstar (Real.rpow_nonneg (by norm_num) _)
    have hfst := (smoothrateMesh_spec d kappa hk.le i).1
    have hsnd := (smoothrateMesh_spec d kappa hk.le i).2
    have hsum : ∑ b : Fin d → Fin (3 ^ ell), ∑ c : Fin d → Fin (3 ^ ell),
        |inner ℝ (operatorCellIndicator M ell b) ((T - R) (operatorCellIndicator M ell c))| ≤
          Zstar * (2 : ℝ) ^ (-kappa * (i : ℝ) / 4) := by
      apply (ENNReal.ofReal_le_ofReal_iff hZpos).1
      refine le_trans ?_ (hZ i)
      simp only [sub_apply, T, smoothrateViscousOperator_apply]
      exact le_iSup_of_le ell (le_iSup_of_le hfst (le_iSup_of_le hsnd
        (le_iSup_of_le nu (le_iSup_of_le hi.2 le_rfl))))
    exact hsum.trans (mul_le_mul_of_nonneg_left (smoothrate_matrix_rate_le d hd kappa hk.le i) hZstar)
  have herror (U V : X →L[ℝ] X)
      (hs : ∀ f : X, operatorSmoothingBound (U f) (V f) (A * p * ‖f‖)) :
      ‖(1 - J) * U‖ ≤ B * δ * (A * p) ∧ ‖(1 - J) * V‖ ≤ B * δ * (A * p) := by
    have hcap : 0 ≤ B * δ * (A * p) := by positivity
    constructor
    · refine ContinuousLinearMap.opNorm_le_bound _ hcap fun f => ?_
      obtain ⟨Cu, Cv, hCu, hCv, hbudget⟩ := hs f
      have hv : 0 ≤ Cv := by
        obtain ⟨_, v, _, _, h⟩ := hCv
        exact (norm_nonneg v).trans h
      change ‖U f - J (U f)‖ ≤ _
      exact (hproj M ell (U f) Cu hCu).trans
        ((mul_le_mul_of_nonneg_left (show Cu ≤ A * p * ‖f‖ by linarith only [hv, hbudget])
          (mul_nonneg hB hδ)).trans_eq (by ring))
    · refine ContinuousLinearMap.opNorm_le_bound _ hcap fun f => ?_
      obtain ⟨Cu, Cv, hCu, hCv, hbudget⟩ := hs f
      have hu : 0 ≤ Cu := by
        obtain ⟨_, u, _, _, h⟩ := hCu
        exact (norm_nonneg u).trans h
      change ‖V f - J (V f)‖ ≤ _
      exact (hproj M ell (V f) Cv hCv).trans
        ((mul_le_mul_of_nonneg_left (show Cv ≤ A * p * ‖f‖ by linarith only [hu, hbudget])
          (mul_nonneg hB hδ)).trans_eq (by ring))
  have hsT (f : X) : operatorSmoothingBound (T f) (star T f) (A * p * ‖f‖) := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    change operatorSmoothingBound (smoothrateViscousOperator hg j' z r nu ⟨1, one_pos⟩ f)
      (ContinuousLinearMap.adjoint (smoothrateViscousOperator hg j' z r nu ⟨1, one_pos⟩) f) _
    rw [adjoint_smoothrateViscousOperator, smoothrateViscousOperator_apply, smoothrateViscousOperator_apply]
    exact hs₁ i nu hi f
  have hsR (f : X) : operatorSmoothingBound (R f) (star R f) (A * p * ‖f‖) := by
    obtain ⟨Cu, Cv, hCu, hCv, hbudget⟩ := hs₀ f
    refine ⟨Cu, Cv, hCu, hCv, hbudget.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hp hA)
      (norm_nonneg f)
  obtain ⟨hT, hTstar⟩ := herror T (star T) hsT
  obtain ⟨hR₁, hRstar⟩ := herror R (star R) hsR
  have hsplit := norm_smoothrate_operator_split J T R
    ((ContinuousLinearMap.star_eq_adjoint J).trans (adjoint_smoothrateProjection d M ell))
    (norm_smoothrateProjection_le d M ell)
  have hrem : B * δ * (A * p) ≤ B * A * K * a := by
    calc
      _ = B * A * (p * δ) := by ring
      _ ≤ B * A * (K * a) := mul_le_mul_of_nonneg_left (hmesh i) (mul_nonneg hB hA)
      _ = _ := by ring
  calc
    ‖T - R‖ ≤ Zstar * a + (B * δ * (A * p) + B * δ * (A * p)) +
        (B * δ * (A * p) + B * δ * (A * p)) :=
      hsplit.trans (add_le_add (add_le_add hmat (add_le_add hT hR₁)) (add_le_add hTstar hRstar))
    _ ≤ C₀ * a := by
      dsimp only [C₀]
      linarith only [hrem, show (Zstar + 4 * B * A * K) * a =
        Zstar * a + 4 * (B * A * K * a) by ring]
    _ ≤ C₀ * ((2 : ℝ) ^ ρ * (nu : ℝ) ^ ρ) :=
      mul_le_mul_of_nonneg_left (smoothrate_block_rate_le hd kappa hk.le i hi) hC₀
    _ = _ := by ring

end SpontaneousStochasticity.Smoothrate
