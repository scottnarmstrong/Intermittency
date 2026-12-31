module

public import SpontaneousStochasticity.Interfaces.Fixed
public import SpontaneousStochasticity.Fixed.Depth
public import SpontaneousStochasticity.Defect.Class
import SpontaneousStochasticity.Fixed.PhysicalCarrier
import SpontaneousStochasticity.Fixed.StationaryBounds
import SpontaneousStochasticity.Fixed.ShellDepth
import SpontaneousStochasticity.Grad.Realization
import SpontaneousStochasticity.Resolvent.Killed.Variational
import Homogenization.CoarseGraining.ResponseIdentities.Foundations.Algebra

/-! # The pair of stationary energies at one common depth -/

public section

namespace SpontaneousStochasticity.Fixed

open Algsuperdiff.Frozen.Assumptions (ShellField)
open Algsuperdiff.Section4.Support (slopeMagnitude)
open Homogenization Homogenization.Book.Ch02 MeasureTheory Grad
open scoped ENNReal

/-- The probability-space energy integrand for the pair of orientations is
integrable, and its spatial average is the energy of the fixed-cutoff interface. -/
theorem fixed_pair_energy_integrable {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}
    (e : Vec d) (F Ft : ShellGradientL2 P) :
    Integrable (fun ω => ‖HilbertVec.ofVec e + F ω‖ ^ 2 +
      ‖HilbertVec.ofVec e + Ft ω‖ ^ 2) P.toMeasure := by
  have h (W : ShellGradientL2 P) :
      MemLp (fun ω => HilbertVec.ofVec e + W ω) 2 P.toMeasure :=
    (memLp_const (HilbertVec.ofVec e)).add (Lp.memLp W)
  exact ((memLp_two_iff_integrable_sq_norm (h F).aestronglyMeasurable).mp (h F)).add
    ((memLp_two_iff_integrable_sq_norm (h Ft).aestronglyMeasurable).mp (h Ft))

private theorem fixed_pair_energy_normSq {d : ℕ} (e : Vec d) (g : HilbertVec d) :
    vecNormSq (e + g.toVec) = ‖HilbertVec.ofVec e + g‖ ^ 2 := by
  rw [HilbertVec.norm_sq_eq_sum_sq, vecNormSq, vecDot]
  apply Finset.sum_congr rfl
  intro i _
  exact (pow_two _).symm

/-- An upper bound for the common finite depth bounds the base-cube
energy of both orientations on the same event. -/
theorem exists_fixed_base_energy_pair (d : ℕ) [NeZero d] {α : ℝ} (hα : 0 < α) :
    ∃ δ CE : ℝ, 0 < δ ∧ 0 < CE ∧
      ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)} (_hP : ShellLaw d γ cstar P)
        {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
        (ν s : {v : ℝ // 0 < v}) (r : ℤ) (e z : Vec d) (F Ft : ShellGradientL2 P),
        vecNormSq e = 1 →
        IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) + κ ω 0) e F →
        IsShellStationaryGradient P (fun ω => (ν.1 • (1 : Mat d) + κ ω 0).transpose) e Ft →
        let X (ω : ShellSequence d) := fixedCutoffDepth r α δ fun j =>
          HomogenizationErrorOnCube (originCube d j) (1 / 32) .infinity (.finite 2)
            (Defect.finiteRangeCoeffFamily hκ ν (ShellField.translateSequence z ω)) (scalarMatrix s.1)
        ∀ᵐ ω ∂P.toMeasure, ∀ k : ℕ, X ω ≤ (k : ℕ∞) →
          ν.1 * Interfaces.Fixed.fixedCutoffEnergy F Ft e z r ω ≤ CE * (3 : ℝ) ^ (d * k) * s.1 := by
  obtain ⟨δ, C, _, hδ, hC, _, hB⟩ := exists_fixed_stationary_bounds d hα
  refine ⟨δ, 2 * C, hδ, by positivity, ?_⟩
  intro γ cstar P hP κ ρ hκ ν s r e z F Ft he hF hFt X
  have he' : slopeMagnitude e = 1 := by rw [slopeMagnitude, he, Real.sqrt_one]
  let hκt := stationarySkewField_neg hκ
  have htr (ω : ShellSequence d) :
      (ν.1 • (1 : Mat d) + κ ω 0).transpose = ν.1 • (1 : Mat d) + -κ ω 0 := by
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hκ.2.2.1]
  have hFt' : IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) + -κ ω 0) e Ft := by
    simp only [htr] at hFt
    exact hFt
  let Q := openCube z ((3 : ℝ) ^ r)
  let : IsFiniteMeasure (volumeMeasureOn Q) :=
    (Resolvent.killed_openCube_domain z ((3 : ℝ) ^ r)).isFiniteMeasure_restrict_volume
  let g (W : ShellGradientL2 P) (ω : ShellSequence d) := HilbertVec.ofVec e + W ω
  have hgi (W : ShellGradientL2 P) :
      ∀ᵐ ω ∂P.toMeasure, MemLp (shellRealization (g W) ω) 2 (volumeMeasureOn Q) :=
    ae_memLp_two_shellRealization hP
      (measurable_const.add (Lp.stronglyMeasurable W).measurable)
      ((memLp_const (HilbertVec.ofVec e)).add (Lp.memLp W)) _
  filter_upwards [hB hP hκ ν.2 s.2 r e F he' hF, hB hP hκt ν.2 s.2 r e Ft he' hFt',
    hgi F, hgi Ft] with ω hω hωt hi hit
  obtain ⟨_, hA⟩ := hω
  obtain ⟨_, hAt⟩ := hωt
  have hh (j : ℤ) := exists_fixed_skew_elliptic_on_openCube ν (κ ω) (hκ.2.1 ω) (hκ.2.2.1 ω) z j
  have hht (j : ℤ) := exists_fixed_skew_elliptic_on_openCube ν (fun x => -κ ω x)
    (hκt.2.1 ω) (hκt.2.2.1 ω) z j
  choose L hL ha using hh
  choose Lt hLt hat using hht
  have hX : openCubeFixedCutoffDepth (fun x => ν.1 • (1 : Mat d) + κ ω x)
      r z s.1 α δ (fun _ => ν.1) L (fun _ => ν.2) hL ha = X ω :=
    congrArg (fixedCutoffDepth r α δ) (funext fun j => fixed_physical_defect_eq hκ ν ω z j s.1
      ν.2 (hL j) (ha j))
  have hXt : openCubeFixedCutoffDepth (fun x => ν.1 • (1 : Mat d) + -κ ω x)
      r z s.1 α δ (fun _ => ν.1) Lt (fun _ => ν.2) hLt hat = X ω :=
    (congrArg (fixedCutoffDepth r α δ) (funext fun j => fixed_physical_defect_eq hκt ν ω z j s.1
      ν.2 (hLt j) (hat j))).trans ((fixed_finiteRange_depth_geometry hκ ν r s α δ).2.2 z ω)
  intro k hk
  have h₁ := (hA z L hL ha k (hX.trans_le hk)).1
  have h₂ := (hAt z Lt hLt hat k (hXt.trans_le hk)).1
  simp only [fixed_pair_energy_normSq] at h₁ h₂
  unfold Interfaces.Fixed.fixedCutoffEnergy
  rw [show (fun x => ‖HilbertVec.ofVec e + shellRealization F ω x‖ ^ 2 +
      ‖HilbertVec.ofVec e + shellRealization Ft ω x‖ ^ 2) =
      (fun x => ‖shellRealization (g F) ω x‖ ^ 2) +
        (fun x => ‖shellRealization (g Ft) ω x‖ ^ 2) from rfl,
    volumeAverage_add ((memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi)
      ((memLp_two_iff_integrable_sq_norm hit.aestronglyMeasurable).mp hit), mul_add]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end SpontaneousStochasticity.Fixed
