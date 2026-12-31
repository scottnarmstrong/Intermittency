module

public import SpontaneousStochasticity.FractionalCaccioppoli.Diagonal
import Homogenization.Book.Ch01.Theorems.NormScaling
import Homogenization.Sobolev.H1.Translation

/-! # Fractional Caccioppoli on translated open cubes -/

public section

namespace SpontaneousStochasticity.FractionalCaccioppoli

open Homogenization Homogenization.Book Homogenization.Book.Ch03
open MeasureTheory

private theorem translateSet_caccOpenCube {d : ℕ} (z x : Vec d) (r : ℝ) :
    translateSet z (openCube x r) = openCube (x + z) r := by
  ext y
  rw [mem_translateSet_iff_sub_mem]
  change (∀ i ∈ Set.univ, y i - z i ∈ Set.Ioo (x i - r / 2) (x i + r / 2)) ↔
    (∀ i ∈ Set.univ, y i ∈ Set.Ioo (x i + z i - r / 2) (x i + z i + r / 2))
  simp only [Set.mem_univ, true_implies, Set.mem_Ioo]
  exact forall_congr' fun i => by
    constructor <;> intro h <;> constructor <;> linarith only [h.1, h.2]

private theorem caccOrigin_open {d : ℕ} (m : ℤ) :
    openCubeSet (originCube d m) = openCube 0 ((3 : ℝ) ^ m) := by
  rw [← openCubeAtScale_zero_eq_openCubeSet_originCube, openCubeAtScale_eq_pi_Ioo,
    show Real.rpow 3 (m : ℝ) = (3 : ℝ) ^ m from Real.rpow_intCast 3 m]
  rfl

private theorem cacc_translate_domain_pullback {d : ℕ} {U V : Set (Vec d)}
    {z : Vec d} (hV : V = translateSet z U) (u : H1Function V) :
    ∃ v : H1Function U,
      (∀ y, v.toFun y = u.toFun (y + z)) ∧ (∀ y, v.grad y = u.grad (y + z)) := by
  subst V
  exact ⟨H1Function.untranslate z u, u.untranslate_toFun z, u.untranslate_grad z⟩

private theorem cacc_translate_test {d : ℕ} {U V : Set (Vec d)}
    {z : Vec d} (hV : V = translateSet z U) (φ : H10Function U) :
    ∃ ψ : H10Function V, ∀ y, ψ.toH1Function.grad (y + z) = φ.toH1Function.grad y := by
  subst V
  exact ⟨φ.translate z, fun y => by simp⟩

private theorem caccForce_neg {d : ℕ} {Q : TriadicCube d} {s : ℝ}
    {g : Vec d → Vec d} (hg : Legacy.ForceSobolevRegularity Q s g) :
    Legacy.ForceSobolevRegularity Q s (-g) := by
  intro i
  exact ⟨(hg i).memLp.neg, (hg i).memWsp.neg⟩

private theorem caccForce_seminorm_neg {d : ℕ} (Q : TriadicCube d) (s : ℝ)
    (g : Vec d → Vec d) :
    Legacy.scaleNormalizedPositiveSobolevVectorSeminormTwo Q s (-g) =
      Legacy.scaleNormalizedPositiveSobolevVectorSeminormTwo Q s g := by
  unfold Legacy.scaleNormalizedPositiveSobolevVectorSeminormTwo
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg ENNReal.toReal (Gagliardo.cubeGagliardoESeminorm_neg Q s 2 (fun y => g y i))

/-- The diagonal interior estimate on a parent with arbitrary real center.
The coarse-graining coefficient family is in coordinates relative to the
parent center. The physical coefficient is `a₀ (y - z)` and the load has the
sign in `-div(a grad u) = div g`. -/
theorem fractionalCaccioppoli_diagonal_translate {d : ℕ} [NeZero d]
    (s : ℝ) (hs : 0 < s) (hs2 : s < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {m : ℤ} {z x : Vec d} {a : CoeffFamily d} {g : Vec d → Vec d}
        (u : H1Function (openCube z ((3 : ℝ) ^ m))) {S T : ℝ},
        0 < S →
        Ch02.LambdaS (originCube d m) s a / S ≤ T →
        S / Ch02.lambdaS (originCube d m) s a ≤ T →
        openCube x ((3 : ℝ) ^ (m - 1)) ⊆ openCube z ((3 : ℝ) ^ m) →
        Legacy.ForceSobolevRegularity (originCube d m) (2 * s) (fun y => g (y + z)) →
        (∀ φ : H10Function (openCube z ((3 : ℝ) ^ m)),
          ∫ y in openCube z ((3 : ℝ) ^ m),
            vecDot (matVecMul ((a.coeffOn (originCube d m)).toCoeffField (y - z)) (u.grad y))
              (φ.toH1Function.grad y) ∂volume =
            -(∫ y in openCube z ((3 : ℝ) ^ m),
              vecDot (g y) (φ.toH1Function.grad y) ∂volume)) →
        volumeAverage (openCube x ((3 : ℝ) ^ (m - 2)))
            (fun y => vecDot (u.grad y)
              (matVecMul (symmPart ((a.coeffOn (originCube d m)).toCoeffField (y - z)))
                (u.grad y))) / S ≤
          C * Real.rpow T (2 * ((1 - s) / (1 - 2 * s)) + 1) *
            (Real.rpow 3 (-2 * (m : ℝ)) *
                normalizedL2SqOnSet (openCube z ((3 : ℝ) ^ m))
                  (fun y => u.toFun y - integralAverage (openCube z ((3 : ℝ) ^ m)) u.toFun) +
              (Legacy.scaleNormalizedPositiveSobolevVectorSeminormTwo (originCube d m)
                (2 * s) (fun y => g (y + z)) / S) ^ 2) := by
  obtain ⟨C, hC, h⟩ := fractionalCaccioppoli_diagonal (d := d) s hs hs2
  refine ⟨C, hC, ?_⟩
  intro m z x a g u S T hS hu hl hp hg hw
  let Q := originCube d m
  let V := openCube z ((3 : ℝ) ^ m)
  have hV : V = translateSet z (openCubeSet Q) := by
    rw [caccOrigin_open m, translateSet_caccOpenCube, zero_add]
  obtain ⟨v, hv, hvgrad⟩ := cacc_translate_domain_pullback hV u
  let G : Vec d → Vec d := fun y => g (y + z)
  have hvweak : IsForcedEquation Q a v (-G) := by
    intro φ
    obtain ⟨ψ, hψ⟩ := cacc_translate_test hV φ
    let f : Vec d → ℝ := fun y =>
      vecDot (matVecMul ((a.coeffOn Q).toCoeffField (y - z)) (u.grad y)) (ψ.toH1Function.grad y)
    let j : Vec d → ℝ := fun y => vecDot (g y) (ψ.toH1Function.grad y)
    have hh : (∫ y in V, f y) = -(∫ y in V, j y) := hw ψ
    rw [hV, ← setIntegral_comp_addRight_translateSet z (openCubeSet Q) f,
      ← setIntegral_comp_addRight_translateSet z (openCubeSet Q) j] at hh
    simpa only [f, j, add_sub_cancel_right, ← hvgrad, hψ, G, Pi.neg_apply,
      vecDot_neg_left, integral_neg, Ch02.cubeDomain_coe] using hh

  let vSol : ForcedCubeSolution Q a (-G) := ⟨v, hvweak⟩
  have hp' : openCube (x - z) ((3 : ℝ) ^ (Q.scale - 1)) ⊆ openCubeSet Q := by
    intro y hy
    suffices hmem : y + z ∈ translateSet z (openCubeSet Q) by
      simpa only [add_sub_cancel_right] using mem_translateSet_iff_sub_mem.mp hmem
    rw [← hV]
    apply hp
    rw [← show translateSet z (openCube (x - z) ((3 : ℝ) ^ (m - 1))) =
      openCube x ((3 : ℝ) ^ (m - 1)) by rw [translateSet_caccOpenCube, sub_add_cancel]]
    change y ∈ openCube (x - z) ((3 : ℝ) ^ (m - 1)) at hy
    exact mem_translateSet_iff_sub_mem.mpr (by simpa only [add_sub_cancel_right] using hy)
  have he := h (x := x - z) vSol hS hu hl hp' (caccForce_neg hg)
  have havg : integralAverage V u.toFun = integralAverage (openCubeSet Q) v.toFun := by
    change volumeAverage V u.toFun = volumeAverage (openCubeSet Q) v.toFun
    calc
      _ = volumeAverage (translateSet z (openCubeSet Q)) u.toFun :=
        congrArg (fun U => volumeAverage U u.toFun) hV
      _ = _ := by
        rw [Ch01.volumeAverage_translateSet_eq_comp_addRight]
        exact congrArg (volumeAverage (openCubeSet Q)) (funext hv).symm
  have hosc : normalizedL2SqOnSet V (fun y => u.toFun y - integralAverage V u.toFun) =
      normalizedL2SqOnSet (openCubeSet Q)
        (fun y => v.toFun y - integralAverage (openCubeSet Q) v.toFun) := by
    unfold normalizedL2SqOnSet normalizedSetAverage
    rw [havg, hV, Ch01.volumeAverage_translateSet_eq_comp_addRight]
    simp only [hv]
  have hcore : openCube x ((3 : ℝ) ^ (m - 2)) =
      translateSet z (openCube (x - z) ((3 : ℝ) ^ (Q.scale - 2))) := by
    rw [translateSet_caccOpenCube, sub_add_cancel]
    rfl
  rw [hcore, Ch01.volumeAverage_translateSet_eq_comp_addRight]
  change _ ≤ C * Real.rpow T (2 * ((1 - s) / (1 - 2 * s)) + 1) *
    (Real.rpow 3 (-2 * (Q.scale : ℝ)) *
      normalizedL2SqOnSet V (fun y => u.toFun y - integralAverage V u.toFun) +
      (Legacy.scaleNormalizedPositiveSobolevVectorSeminormTwo Q (2 * s) G / S) ^ 2)
  rw [hosc]
  simpa only [caccForce_seminorm_neg, localizedCoeffEnergyValue, normalizedSetAverage, vSol,
    hvgrad, add_sub_cancel_right, Q] using he

end SpontaneousStochasticity.FractionalCaccioppoli
