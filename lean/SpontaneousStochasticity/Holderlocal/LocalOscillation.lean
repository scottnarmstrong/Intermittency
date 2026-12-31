module

public import SpontaneousStochasticity.Holderlocal.SignedIndex
public import SpontaneousStochasticity.Classical.CampanatoAverages
import SpontaneousStochasticity.Holderlocal.Oscillation
import SpontaneousStochasticity.Holderlocal.LoadNorm

/-! # The oscillation bound for the signed local cutoff -/

public section

namespace SpontaneousStochasticity.Holderlocal

open Homogenization MeasureTheory Algsuperdiff.Section4.Support
open SpontaneousStochasticity.Classical
open scoped ENNReal

/-- The oscillation estimate of sections/04-fixed-cutoff.tex:695, using
the normalized fractional seminorm and the common lower index. -/
theorem holderlocal_cutoff_negative_norm (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
      (hP : ShellLaw d γ cstar P) (ν : {v : ℝ // 0 < v}) (m : ℤ) (z : Vec d)
      (ω : ShellSequence d) (sign : Bool) (β : ℝ), 0 < β → β ≤ 1 / 4 →
      let U := openCube z ((3 : ℝ) ^ (m + 2))
      let s := (effectiveDiffusivity P hP m ν : ℝ)
      let L := holderlocalInverseEllipticity hP ν m z ω
      ∀ (f : H1Function U) (F : Vec d → Vec d),
        ContinuousOn F (closure U) →
        let K := Pairing.pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ F)
        K < ⊤ →
        IsDivFormWeakSolutionOn (holderlocalSignedCoeff m (m + 2) z ν sign ω) U f F →
        let E := ∫⁻ p : Vec d × Vec d,
          ENNReal.ofReal (euclideanNorm (F (p.1 + z) - F (p.2 + z)) ^ 2 /
            euclideanDist p.1 p.2 ^ ((d : ℝ) + 1))
            ∂Gagliardo.gagliardoCubeMeasure (originCube d (m + 2))
        E < ⊤ ∧ (3 : ℝ) ^ (-m) * normalizedCubeOscillation U f.toFun ≤
          C * (Real.sqrt L *
            (s ^ (-1 / 2 : ℝ) * (Real.sqrt ν * normalizedL2On U (fun x => euclideanNorm (f.grad x)))) +
            L * (s⁻¹ * (3 : ℝ) ^ ((m : ℝ) / 2) * (E ^ ((2 : ℝ)⁻¹)).toReal)) := by
  obtain ⟨C₀, hC₀, hosc⟩ := holderlocal_negative_norm d
  obtain ⟨_, _, hload⟩ := holderlocal_centered_load d
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  let C := C₀ * (d : ℝ)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro γ cstar P hP ν m z ω sign β hβ hβ₁ U s L f F hcont K hK hw E
  let a := holderlocalSignedCoeff m (m + 2) z ν sign ω
  let Q := originCube d (m + 2)
  let I := (Homogenization.lambdaSq Q (1 / 4) (.finite 2) (fun x => a (x + z)))⁻¹
  let L₀ := s * I
  have hs : 0 < s := (effectiveDiffusivity P hP m ν).2
  obtain ⟨hsym, Lam, hell⟩ := holderlocalSignedCoeff_elliptic m z ν sign ω
  obtain ⟨hF, hE, _⟩ := hload m z β hβ hβ₁ F hcont hK
  have hb := hosc m z a ν s ν Lam ν.2 hs hell (fun x _ => hsym x) f F hw hF hE
  have hL : 0 ≤ L := (holderlocalInverseEllipticity_pos hP ν m z ω).le
  have hI : L₀ ≤ (d : ℝ) * L := by
    refine (mul_le_mul_of_nonneg_left (holderlocal_signed_legacy_lower_le m z ν sign ω) hs.le).trans_eq ?_
    dsimp [L, holderlocalInverseEllipticity, s]
    ring
  have hsqrt : Real.sqrt L₀ ≤ (d : ℝ) * Real.sqrt L := by
    have hdim : Real.sqrt (d : ℝ) ≤ d := by
      exact Real.sqrt_le_left (zero_le_one.trans hd) |>.mpr
        (by nlinarith only [mul_nonneg (sub_nonneg.mpr hd) (Nat.cast_nonneg (α := ℝ) d)])
    exact (Real.sqrt_le_sqrt hI).trans (by
      rw [Real.sqrt_mul (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_right hdim (Real.sqrt_nonneg _))
  let A := s ^ (-1 / 2 : ℝ) * (Real.sqrt ν * normalizedL2On U (fun x => euclideanNorm (f.grad x)))
  have hA : 0 ≤ A := by dsimp [A, normalizedL2On]; positivity
  let B := s⁻¹ * (3 : ℝ) ^ ((m : ℝ) / 2) * (E ^ ((2 : ℝ)⁻¹)).toReal
  have hB : 0 ≤ B := by dsimp [B]; positivity
  change _ ≤ C₀ * Real.sqrt L₀ * s ^ (-1 / 2 : ℝ) *
    (Real.sqrt ν * normalizedL2On U (fun x => euclideanNorm (f.grad x))) +
    C₀ * L₀ * s⁻¹ * (3 : ℝ) ^ ((m : ℝ) / 2) * (E ^ ((2 : ℝ)⁻¹)).toReal at hb
  have hb' : (3 : ℝ) ^ (-m) * normalizedCubeOscillation U f.toFun ≤
      C₀ * (Real.sqrt L₀ * A + L₀ * B) := hb.trans_eq (by dsimp only [A, B]; ring)
  refine ⟨hE, hb'.trans ?_⟩
  calc
    _ ≤ C₀ * (((d : ℝ) * Real.sqrt L) * A + ((d : ℝ) * L) * B) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hsqrt hA)
        (mul_le_mul_of_nonneg_right hI hB)) hC₀.le
    _ = _ := by
      change _ = C * (Real.sqrt L * A + L * B)
      dsimp only [C]
      ring

/-- On the larger window, the negative gradient estimate bounds the
oscillation by the energy and Hölder load with the common forward–adjoint
coarse ellipticity index. -/
theorem holderlocal_signed_oscillation (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
      (hP : ShellLaw d γ cstar P) (ν : {v : ℝ // 0 < v}) (m : ℤ) (z : Vec d)
      (ω : ShellSequence d) (sign : Bool) (β : ℝ), 0 < β → β ≤ 1 / 4 →
      let U := openCube z ((3 : ℝ) ^ (m + 2))
      let s := (effectiveDiffusivity P hP m ν : ℝ)
      let L := holderlocalInverseEllipticity hP ν m z ω
      ∀ (f : H1Function U) (F : Vec d → Vec d),
        ContinuousOn F (closure U) →
        let K := Pairing.pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ F)
        K < ⊤ →
        IsDivFormWeakSolutionOn (holderlocalSignedCoeff m (m + 2) z ν sign ω) U f F →
        (3 : ℝ) ^ (-m) * normalizedCubeOscillation U f.toFun ≤
          C * (Real.sqrt L *
            (s ^ (-1 / 2 : ℝ) * (Real.sqrt ν * normalizedL2On U (fun x => euclideanNorm (f.grad x)))) +
            L * (s⁻¹ * (3 : ℝ) ^ ((1 - β) * (m : ℝ)) * K.toReal)) := by
  obtain ⟨C₀, hC₀, hosc⟩ := holderlocal_cutoff_negative_norm d
  obtain ⟨C₁, hC₁, hload⟩ := holderlocal_centered_load d
  let C := C₀ * max 1 C₁
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro γ cstar P hP ν m z ω sign β hβ hβ₁ U s L f F hcont K hK hw
  obtain ⟨_, hosc⟩ := hosc hP ν m z ω sign β hβ hβ₁ f F hcont hK hw
  obtain ⟨_, _, hforce⟩ := hload m z β hβ hβ₁ F hcont hK
  let A := s ^ (-1 / 2 : ℝ) * (Real.sqrt ν * normalizedL2On U (fun x => euclideanNorm (f.grad x)))
  let B := s⁻¹ * (3 : ℝ) ^ ((1 - β) * (m : ℝ)) * K.toReal
  have hs : 0 < s := (effectiveDiffusivity P hP m ν).2
  have hL : 0 ≤ L := (holderlocalInverseEllipticity_pos hP ν m z ω).le
  have hA : 0 ≤ A := by dsimp [A, normalizedL2On]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let E := ∫⁻ p : Vec d × Vec d,
    ENNReal.ofReal (euclideanNorm (F (p.1 + z) - F (p.2 + z)) ^ 2 /
      euclideanDist p.1 p.2 ^ ((d : ℝ) + 1))
      ∂Gagliardo.gagliardoCubeMeasure (originCube d (m + 2))
  let B₀ := s⁻¹ * ((3 : ℝ) ^ ((m : ℝ) / 2) * (E ^ ((2 : ℝ)⁻¹)).toReal)
  have hB₀ : B₀ ≤ C₁ * B := by
    exact (mul_le_mul_of_nonneg_left hforce (inv_nonneg.mpr hs.le)).trans_eq (by dsimp only [B]; ring)
  have ho : (3 : ℝ) ^ (-m) * normalizedCubeOscillation U f.toFun ≤
      C₀ * (Real.sqrt L * A + L * B₀) :=
    hosc.trans_eq (by dsimp only [B₀]; ring)
  refine ho.trans ?_
  calc
    _ ≤ C₀ * (Real.sqrt L * A + C₁ * (L * B)) := by
      apply mul_le_mul_of_nonneg_left (add_le_add le_rfl _) hC₀.le
      exact (mul_le_mul_of_nonneg_left hB₀ hL).trans_eq (by ring)
    _ ≤ C₀ * (max 1 C₁ * (Real.sqrt L * A) + max 1 C₁ * (L * B)) := by
      apply mul_le_mul_of_nonneg_left _ hC₀.le
      exact add_le_add (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (le_max_left 1 C₁) (mul_nonneg (Real.sqrt_nonneg _) hA))
        (mul_le_mul_of_nonneg_right (le_max_right 1 C₁) (mul_nonneg hL hB))
    _ = _ := by
      change _ = C * (Real.sqrt L * A + L * B)
      dsimp only [C]
      ring

end SpontaneousStochasticity.Holderlocal
