module

public import SpontaneousStochasticity.Holderlocal.NegativeGradient
public import SpontaneousStochasticity.BesovPoincare.OpenCube
import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport
import SpontaneousStochasticity.Classical.CubeGeometry
import Homogenization.Sobolev.PotentialSolenoidalCubeBridge
import Homogenization.Book.Ch01.Theorems.NormScaling
import Homogenization.CoarseGraining.ThetaEllipticity

/-! # The translated oscillation estimate before inserting the random coefficient -/

public section

namespace SpontaneousStochasticity.Holderlocal

open Homogenization MeasureTheory Algsuperdiff.Section4.Support
open scoped ENNReal

variable {d : ℕ}

private theorem holderlocal_centered_weak [NeZero d] {z : Vec d} {j : ℤ} {a : CoeffField d}
    {f : H1Function (openCube z ((3 : ℝ) ^ j))} {F : Vec d → Vec d}
    (hw : IsDivFormWeakSolutionOn a _ f F) :
    let Q := originCube d j
    let u : H1Function (cubeSet Q) := H1Function.toCubeSet
      (H1Function.untranslate z (f.castDomain (ZeroTraceNegativeNorm.openCube_eq_translateSet_originCube z j)))
    IsDivFormWeakSolutionOn (fun x => a (x + z)) (cubeSet Q) u (fun x => F (x + z)) := by
  intro Q u φ
  let U := openCube z ((3 : ℝ) ^ j)
  let hU := ZeroTraceNegativeNorm.openCube_eq_translateSet_originCube z j
  let ψ : H10Function U := (φ.toOpenCubeSet.translate z).castDomain hU.symm
  have hψ (x : Vec d) : ψ.toH1Function.grad (x + z) = φ.toH1Function.grad x := by
    simp only [ψ, H10Function.castDomain_toH1Function_grad, H10Function.translate_toH1Function,
      H1Function.translate_grad, H10Function.toOpenCubeSet_toH1Function_grad, add_sub_cancel_right]
  have hsrc := hw ψ
  change (∫ x in U, _) = -∫ x in U, _ at hsrc
  rw [congrArg volume.restrict hU,
    ← setIntegral_comp_addRight_translateSet, ← setIntegral_comp_addRight_translateSet] at hsrc
  simp only [hψ] at hsrc
  change (∫ x in cubeSet Q, _) = -∫ x in cubeSet Q, _
  rw [setIntegral_cubeSet_eq_setIntegral_openCubeSet, setIntegral_cubeSet_eq_setIntegral_openCubeSet]
  simpa only [u, H1Function.grad_toCubeSet, H1Function.untranslate_grad,
    H1Function.grad_castDomain] using hsrc

private theorem holderlocal_energy_eq (a : CoeffField d) (G : Vec d → Vec d)
    {z : Vec d} {j : ℤ} {ν : ℝ} (hν : 0 ≤ ν)
    (ha : ∀ x ∈ openCube z ((3 : ℝ) ^ j), symmPart (a x) = ν • (1 : Mat d)) :
    Real.sqrt (cubeAverage (originCube d j)
        (coefficientEnergyDensity (fun x => a (x + z)) (fun x => G (x + z)))) =
      Real.sqrt ν * normalizedL2On (openCube z ((3 : ℝ) ^ j)) (fun x => euclideanNorm (G x)) := by
  let Q := originCube d j
  let U := openCube z ((3 : ℝ) ^ j)
  have hU : U = translateSet z (openCubeSet Q) :=
    ZeroTraceNegativeNorm.openCube_eq_translateSet_originCube z j
  change Real.sqrt (cubeAverage Q (fun x => coefficientEnergyDensity a G (x + z))) = _
  rw [cubeAverage, setIntegral_cubeSet_eq_setIntegral_openCubeSet,
    setIntegral_comp_addRight_translateSet]
  have hvol : cubeVolume Q = (volume U).toReal := by
    rw [hU, volume_translateSet_eq, volume_openCubeSet_toReal]
  rw [← hU, hvol]
  change Real.sqrt (volumeAverage U (coefficientEnergyDensity a G)) = _
  have hmeas : MeasurableSet U := by
    change MeasurableSet (openCube z ((3 : ℝ) ^ j))
    rw [Classical.openCube_eq_supBall _ (by positivity)]
    exact Metric.isOpen_ball.measurableSet
  have hint : (∫ x in U, coefficientEnergyDensity a G x) =
      ν * ∫ x in U, euclideanNorm (G x) ^ 2 := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun hmeas
    intro x hx
    simp only [coefficientEnergyDensity, ha x hx, vecDot_matVecMul_smul_one, euclideanNorm_sq]
  have hv : volumeAverage U (coefficientEnergyDensity a G) =
      ν * volumeAverage U (fun x => euclideanNorm (G x) ^ 2) := by
    rw [volumeAverage, volumeAverage, hint]
    ring
  rw [hv, Real.sqrt_mul hν, normalizedL2On]

/-- The oscillation consequence of the half-order gradient bound, on a
translated cube with scalar symmetric part. Here the fractional energy is
written in centered coordinates. -/
theorem holderlocal_negative_norm (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (z : Vec d) (a : CoeffField d) (ν s lam Lam : ℝ),
      let j := m + 2
      let U := openCube z ((3 : ℝ) ^ j)
      let Q := originCube d j
      let ac := fun x => a (x + z)
      0 < ν → 0 < s →
      IsEllipticFieldOn lam Lam (cubeSet Q) ac →
      (∀ x ∈ U, symmPart (a x) = ν • (1 : Mat d)) →
      ∀ (f : H1Function U) (F : Vec d → Vec d),
        IsDivFormWeakSolutionOn a U f F →
        MemLp (fun x => HilbertVec.ofVec (F (x + z))) 2 (normalizedCubeMeasure Q) →
        let E := ∫⁻ p : Vec d × Vec d,
          ENNReal.ofReal (euclideanNorm (F (p.1 + z) - F (p.2 + z)) ^ 2 /
            euclideanDist p.1 p.2 ^ ((d : ℝ) + 1)) ∂Gagliardo.gagliardoCubeMeasure Q
        E < ⊤ →
        let L := s * (lambdaSq Q (1 / 4) (.finite 2) ac)⁻¹
        (3 : ℝ) ^ (-m) * normalizedL2On U (fun x => f x - volumeAverage U f.toFun) ≤
          C * Real.sqrt L * s ^ (-1 / 2 : ℝ) *
            (Real.sqrt ν * normalizedL2On U (fun x => euclideanNorm (f.grad x))) +
          C * L * s⁻¹ * (3 : ℝ) ^ ((m : ℝ) / 2) * (E ^ ((2 : ℝ)⁻¹)).toReal := by
  obtain ⟨Cg, hCg, hg⟩ := holderlocal_centered_negative_gradient d
  obtain ⟨Cp, hCp, hp⟩ := BesovPoincare.besov_poincare_openCube (d := d)
  let C := 27 * Cp * Cg
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro m z a ν s lam Lam j U Q ac hν hs ha hsym f F hw hF E hE L
  let Fc : CenteredCubeEuclideanL2Field d j :=
    ⟨fun x => F (x + z), by
      rw [centeredCubeDomain, cubeBoundedMeasurableDomain_normalizedVolume_eq_normalizedCubeMeasure]
      exact hF⟩
  let u : H1Function (cubeSet Q) := H1Function.toCubeSet
      (H1Function.untranslate z (f.castDomain (ZeroTraceNegativeNorm.openCube_eq_translateSet_originCube z j)))
  have hu : IsDivFormWeakSolutionOn ac (cubeSet Q) u Fc := holderlocal_centered_weak hw
  have hneg := hg j ac lam Lam u Fc ha hu hE
  have hoc := hp z j (1 / 2) (by norm_num) le_rfl f
  have hu' : u.grad = fun x => f.grad (x + z) := by
    funext x
    simp only [u, H1Function.grad_toCubeSet, H1Function.untranslate_grad, H1Function.grad_castDomain]
  rw [hu'] at hneg
  have hcp : 0 ≤ Cp := hCp.le
  let A := Real.sqrt ν * normalizedL2On U (fun x => euclideanNorm (f.grad x))
  let I := (lambdaSq Q (1 / 4) (.finite 2) ac)⁻¹
  let B := (E ^ ((2 : ℝ)⁻¹)).toReal
  change _ ≤ Cg * (Real.sqrt I * Real.sqrt (cubeAverage Q
      (coefficientEnergyDensity ac (fun x => f.grad (x + z)))) + I * ((3 : ℝ) ^ ((j : ℝ) / 2) * B)) at hneg
  rw [holderlocal_energy_eq a f.grad hν.le hsym] at hneg
  have hsqrt : Real.sqrt I = Real.sqrt L * s ^ (-1 / 2 : ℝ) := by
    change Real.sqrt I = Real.sqrt (s * I) * s ^ (-1 / 2 : ℝ)
    rw [Real.sqrt_mul hs.le, show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hs.le,
      ← Real.sqrt_eq_rpow, mul_comm (Real.sqrt s), mul_assoc,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hs |>.ne'), mul_one]
  have hIeq : I = L * s⁻¹ := by dsimp [L, I]; field_simp
  have hzpow : (3 : ℝ) ^ (-m) = 9 * (3 : ℝ) ^ (-j) := by
    dsimp [j]
    rw [show -m = 2 + -(m + 2) by omega, zpow_add₀ (by norm_num)]
    norm_num
  have hrpow : (3 : ℝ) ^ ((j : ℝ) / 2) = 3 * (3 : ℝ) ^ ((m : ℝ) / 2) := by
    dsimp [j]
    push_cast
    rw [show ((m : ℝ) + 2) / 2 = 1 + (m : ℝ) / 2 by ring, Real.rpow_add (by norm_num),
      Real.rpow_one]
  rw [hzpow, mul_assoc]
  refine (mul_le_mul_of_nonneg_left (hoc.trans (mul_le_mul_of_nonneg_left hneg hcp))
    (by norm_num)).trans ?_
  rw [hsqrt, hIeq, hrpow]
  have hnon : 0 ≤ Real.sqrt L * s ^ (-1 / 2 : ℝ) * A := by
    dsimp [A, normalizedL2On]
    positivity
  change 9 * (Cp * (Cg * (Real.sqrt L * s ^ (-1 / 2 : ℝ) * A +
      (L * s⁻¹) * ((3 * (3 : ℝ) ^ ((m : ℝ) / 2)) * B)))) ≤
        C * Real.sqrt L * s ^ (-1 / 2 : ℝ) * A +
        C * L * s⁻¹ * (3 : ℝ) ^ ((m : ℝ) / 2) * B
  dsimp only [C]
  nlinarith only [mul_nonneg (by positivity : 0 ≤ 18 * Cp * Cg) hnon]

end SpontaneousStochasticity.Holderlocal
