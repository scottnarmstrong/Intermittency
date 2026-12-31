module

public import SpontaneousStochasticity.Interfaces.Fixed
public import SpontaneousStochasticity.Fixed.Depth
import SpontaneousStochasticity.Fixed.StationaryCorrector
import SpontaneousStochasticity.Fixed.StationaryRealization
import SpontaneousStochasticity.Fixed.DeterministicBounds
import SpontaneousStochasticity.Fixed.PhysicalCarrier
import SpontaneousStochasticity.Resolvent.Killed.Variational

/-! # Decay of the stationary corrector observables at finite depth -/

public section

namespace SpontaneousStochasticity.Fixed

open Algsuperdiff.Section4.Support Homogenization MeasureTheory Grad Interfaces.Fixed
open scoped ENNReal

private theorem fixed_affine_sub_corrector_on_cube {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}
    {F : ShellGradientL2 P} {ω : ShellSequence d} {u : Vec d → ℝ} {e : Vec d}
    (hu : ∀ M : ℕ+, ∃ v : H1Function (triadicCube d M),
      v.toFun = u ∧ v.grad = fun x => e + (shellRealization F ω x).toVec) :
    isFixedCutoffCorrector F ω (fun x => u x - vecDot e x) := by
  intro M
  let Q : Set (Vec d) := triadicCube d M
  have hQ : IsOpenBoundedConvexDomain Q :=
    Resolvent.killed_openCube_domain 0 ((3 : ℝ) ^ (M : ℕ))
  let : IsFiniteMeasure (volumeMeasureOn Q) := hQ.isFiniteMeasure_restrict_volume
  obtain ⟨v, hval, hgrad⟩ := hu M
  let ℓ := H1Function.affineOnIsSobolevRegularDomain hQ.isSobolevRegularDomain e
  let w := v + -ℓ
  have hval' : w.toFun = fun x => u x - vecDot e x := by
    funext x
    simp only [w, H1Function.add_toFun, H1Function.neg_toFun, hval, ℓ,
      H1Function.affineOnIsSobolevRegularDomain_apply, sub_eq_add_neg, vecDot]
  have hgrad' : w.grad = fun x => (shellRealization F ω x).toVec := by
    funext x
    change v.grad x + (-1 : ℝ) • ℓ.grad x = _
    rw [H1Function.affineOnIsSobolevRegularDomain_grad, hgrad]
    simp only [neg_one_smul]
    abel
  exact ⟨hval' ▸ w.memL2, hgrad' ▸ w.gradMemL2, hgrad' ▸ hval' ▸ w.hasWeakGradient⟩

private theorem fixed_stationary_symmPart {d : ℕ} (ν : ℝ) (K : Mat d)
    (hK : K.transpose = -K) : symmPart (ν • (1 : Mat d) + K) = ν • 1 := by
  rw [symmPart_eq_smul_add_transpose, matTranspose, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_one, hK]
  rw [show ν • (1 : Mat d) + K + (ν • 1 + -K) = (2 * ν) • (1 : Mat d) by
    rw [mul_smul, two_smul]
    abel, smul_smul]
  rw [← mul_assoc]
  norm_num

/-- The pathwise oscillation bound applies to any representative of the
stationary corrector at every finite admissible depth. -/
theorem exists_fixed_stationary_oscillation_bound (d : ℕ) [NeZero d] {α : ℝ} (hα : 0 < α) :
    ∃ δ CO : ℝ, 0 < δ ∧ 0 < CO ∧
      ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)} (_hP : ShellLaw d γ cstar P)
        {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
        (ν s : {v : ℝ // 0 < v}) (r : ℤ) (e : Vec d) (F : ShellGradientL2 P),
        vecNormSq e = 1 →
        IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) + κ ω 0) e F →
        ∀ᵐ ω ∂P.toMeasure,
          let X := fixedCutoffDepth r α δ fun j =>
            Interfaces.Defect.fixedCutoffDefect (Defect.finiteRangeCoeffFamily hκ ν) s j 0 ω
          ∀ φ : Vec d → ℝ, isFixedCutoffCorrector F ω φ →
          ∀ k : ℕ, X ≤ (k : ℕ∞) → ∀ n : ℤ, r ≤ n →
            (3 : ℝ) ^ (-n) * Classical.normalizedCubeOscillation (openCube 0 ((3 : ℝ) ^ n)) φ ≤
              CO * (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * (k : ℝ)) * (3 : ℝ) ^ (-α * ((n - r : ℤ) : ℝ)) := by
  obtain ⟨δ, CE, CO, hδ, _, hCO, H⟩ := exists_fixed_deterministic_bounds d hα
  refine ⟨δ, CO, hδ, hCO, ?_⟩
  intro γ cstar P hP κ ρ hκ ν s r e F he hF
  have he' : slopeMagnitude e = 1 := by rw [slopeMagnitude, he, Real.sqrt_one]
  filter_upwards [ae_fixed_stationary_harmonic_sublinear hP hκ ν.1 e F hF] with ω hω
  obtain ⟨u, hsol, hmem, hsub⟩ := hω
  let a : CoeffField d := fun x => ν.1 • (1 : Mat d) + κ ω x
  let Q (n : ℤ) := openCube (0 : Vec d) ((3 : ℝ) ^ n)
  let g (x : Vec d) := e + (shellRealization F ω x).toVec
  have hE (j : ℤ) := exists_fixed_skew_elliptic_on_openCube ν (κ ω)
    (hκ.2.1 ω) (hκ.2.2.1 ω) 0 j
  choose L hL ha using hE
  have hh (j : ℤ) := hsol 0 j (ha j)
  choose v hv using hh
  have hsym (j : ℤ) (x : Vec d) (_hx : x ∈ Q j) : symmPart (a x) = ν.1 • (1 : Mat d) :=
    fixed_stationary_symmPart ν.1 _ (hκ.2.2.1 ω x)
  have hc : isFixedCutoffCorrector F ω (fun x => u x - vecDot e x) := by
    apply fixed_affine_sub_corrector_on_cube
    intro M
    have hQ : (triadicCube d M : Set (Vec d)) = Q (M : ℕ) := by
      change openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℕ)) = openCube 0 ((3 : ℝ) ^ ((M : ℕ) : ℤ))
      rw [zpow_natCast]
    rw [hQ]
    exact ⟨v (M : ℕ), (hv _).1, (hv _).2.1⟩
  intro X φ hφ k hk n hn
  have hX : openCubeFixedCutoffDepth a r 0 s.1 α δ (fun _ => ν.1) L
      (fun _ => ν.2) hL ha = X :=
    congrArg (fixedCutoffDepth r α δ) (funext fun j => fixed_physical_defect_eq hκ ν ω 0 j s.1
      ν.2 (hL j) (ha j))
  have hbound := (H 0 r a ν.1 s.1 ν.2 s.2 (fun _ => ν.1) L (fun _ => ν.2)
    hL ha hsym k (hX.trans_le hk) v u e g he' (fun j => (hv j).1) (fun j => (hv j).2.1)
    (fun j => (hv j).2.2) (hmem 0) (hsub 0 r)).2 n hn
  rw [fixed_stationary_oscillation_congr hφ hc n]
  exact hbound

end SpontaneousStochasticity.Fixed
