module

public import SpontaneousStochasticity.Interfaces.Energygood
import SpontaneousStochasticity.Energy.CubeComparison
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # Restriction of the normalized gradient energy from the enlarged cube -/

public section

namespace SpontaneousStochasticity.Energygood

open Homogenization MeasureTheory Algsuperdiff.Section4.Support
open Interfaces
open scoped ENNReal

/-- The stationary affine gradient has square-integrable realizations on the
enlarged cube, on one probability-one event for the two orientations. -/
theorem ae_block_gradient_sq_integrable {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    (m : ℤ) (e : Vec d) (F : Bool → Lp (HilbertVec d) 2 P.toMeasure) :
    ∀ᵐ ω ∂P.toMeasure, ∀ adjoint : Bool, IntegrableOn
      (fun x => ‖HilbertVec.ofVec (Energy.blockGradientRealization e (F adjoint) ω x)‖ ^ 2)
      (openCube (0 : Vec d) ((3 : ℝ) ^ (m + 3))) := by
  apply ae_all_iff.2
  intro adjoint
  let Q := openCube (0 : Vec d) ((3 : ℝ) ^ (m + 3))
  let μ := (volume : Measure (Vec d)).restrict Q
  have hQ : volume Q < ∞ := by
    change volume (openCube (0 : Vec d) _) < ∞
    rw [Classical.volume_openCube_side _ (by positivity)]
    exact ENNReal.ofReal_lt_top
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hQ.ne
  let G := fun ω => HilbertVec.ofVec e + F adjoint ω
  have hG : MemLp G 2 P.toMeasure := (memLp_const (HilbertVec.ofVec e)).add (Lp.memLp _)
  have he := Grad.memLp_shellRealization hG hP μ
  have hsq := ((memLp_two_iff_integrable_sq_norm he.aestronglyMeasurable).1 he).prod_right_ae
  filter_upwards [hsq] with ω hω
  have H (x : Vec d) : HilbertVec.ofVec (Energy.blockGradientRealization e (F adjoint) ω x) =
      Grad.shellRealization G ω x := by
    change HilbertVec.ofVec (e + (Grad.shellRealization (F adjoint) ω x).toVec) = _
    change (HilbertVec.ofVecL d) (e + (Grad.shellRealization (F adjoint) ω x).toVec) = _
    rw [map_add]
    rfl
  simp_rw [H]
  exact hω

/-- A potential with the prescribed stationary gradient on a concentric cube
has at most the square-root volume ratio times the enlarged-cube energy. -/
theorem block_potential_energy_le_enlarged {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}
    {m k : ℤ} (hmk : m ≤ k) (hk : k ≤ m + 3) (ν σ : ℝ)
    (e : Vec d) (F : Lp (HilbertVec d) 2 P.toMeasure) (ω : ShellSequence d) :
    let Q := openCube (0 : Vec d) ((3 : ℝ) ^ k)
    let R := openCube (0 : Vec d) ((3 : ℝ) ^ (m + 3))
    let g := Energy.blockGradientRealization e F ω
    IntegrableOn (fun x => ‖HilbertVec.ofVec (g x)‖ ^ 2) R →
    ∀ u : H1Function Q, Energy.isBlockPotentialOn e F ω u →
      Energy.blockNormalizedEnergy ν σ Q u.grad ≤
        (3 : ℝ) ^ (3 * (d : ℝ) / 2) * Energy.blockNormalizedEnergy ν σ R g := by
  intro Q R g hg u hu
  have hueq : Energy.blockNormalizedEnergy ν σ Q u.grad = Energy.blockNormalizedEnergy ν σ Q g := by
    have H : (fun x => ‖HilbertVec.ofVec (u.grad x)‖ ^ 2) =ᵐ[volume.restrict Q]
        (fun x => ‖HilbertVec.ofVec (g x)‖ ^ 2) :=
      hu.mono fun _ hx => congrArg (fun y : Vec d => ‖HilbertVec.ofVec y‖ ^ 2) hx
    unfold Interfaces.Common.blockNormalizedEnergy normalizedL2On volumeAverage
    rw [integral_congr_ae H]
  have hk' : (k : ℝ) ≤ ((m + 3 : ℤ) : ℝ) := by exact_mod_cast hk
  have hm' : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk
  have hg' : IntegrableOn (fun x => ‖HilbertVec.ofVec (g x)‖ ^ 2)
      (openCube (0 : Vec d) ((3 : ℝ) ^ ((m + 3 : ℤ) : ℝ))) := by
    rw [Real.rpow_intCast]
    exact hg
  have H := SpontaneousStochasticity.Energy.block_energy_le_of_scale_le (0 : Vec d) ν σ g hk' hg'
  rw [Real.rpow_intCast, Real.rpow_intCast] at H
  rw [hueq]
  refine H.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg _ _)))
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  push_cast
  linarith

end SpontaneousStochasticity.Energygood
