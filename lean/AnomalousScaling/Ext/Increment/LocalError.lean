module

public import AnomalousScaling.Root.Moments.Centre
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.Section3.Annealed.RunningDiffusivity.Definition
import AnomalousScaling.Root.Moments.Estimate
import AnomalousScaling.Root.ExpA.Far
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import Algsuperdiff.Section4.Provider.ExcessDecay.AntisymmetricShift
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction

/-!
# Local errors below the cutoff

AZ, Section 14, line 159. The subcube equation may be centered by subtracting the mean of the shell
band. Its error has a moment bound uniform in the distance from the cutoff.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

namespace AnomalousScaling

open Root

/-- The root moment bound in the range of scales used by the increment proof. -/
theorem inc_local_error_moment (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ (γ p : ℝ), (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (y : Vec d) (i m : ℤ), i ≤ m →
      let X := fun ω ↦ homogErrorS (1 / 16) 1 y i
        (fun z ↦ coeffField M.nu m ω z - rootCutoffShift M.nu 1 y i m ω) (Annealed.sigmaBar M i)
      Measurable X ∧ (∀ ω, 0 ≤ X ω) ∧ ∀ q : ℝ, 1 ≤ q → q ≤ c₀ / γ →
        eLpNorm X (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt (q * γ)) := by
  obtain ⟨K, hK, H⟩ := l_root_moments d hd cstar κ hcstar hκ
  obtain ⟨C, c₀, hC, hc₀, H⟩ := H K le_rfl 0 (1 / 32) ⟨by norm_num, le_rfl⟩
  refine ⟨2 * C, c₀, by linarith only [hC], hc₀.1, hc₀.2, fun c hc hcc ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H c ⟨hc, hcc⟩
  refine ⟨γ₀, hγ₀.1, hγ₀.2, ?_⟩
  intro γ p hp M hM hR y i m hi X
  have hm : Measurable X :=
    measurable_rootAdjustedError M.nu_pos (one_mem _) y i m (by norm_num) (Annealed.sigmaBar M i).2
  have hz (ω) : 0 ≤ X ω := homogErrorS_nonneg (by norm_num) ..
  refine ⟨hm, hz, fun q hq hq' ↦ ?_⟩
  have ht : max (0 : ℝ) ((i : ℝ) - m) = 0 := max_eq_left (sub_nonpos_of_le (by exact_mod_cast hi))
  have h := H γ p hp M hM hR 1 (one_mem _) y i m (by omega)
    (1 / 16) (by constructor <;> norm_num) q ⟨hq, hq'⟩
  dsimp only at h
  rw [min_eq_left hi, ht, mul_zero, Real.rpow_zero, add_zero, one_mul] at h
  have hen : eLpNorm X (ENNReal.ofReal q) M.P.toMeasure =
      eLpNorm (fun ω ↦ ENNReal.ofReal (X ω)) (ENNReal.ofReal q) M.P.toMeasure :=
    eLpNorm_congr_enorm_ae hm.aestronglyMeasurable hm.ennreal_ofReal.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.enorm_of_nonneg (hz ω)]
        rfl)
  rw [hen]
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have hγ : Real.sqrt γ ≤ 1 := Real.sqrt_le_one.2 (hp.2.1.trans (hγ₀.2.trans (by norm_num)))
  calc
    _ ≤ C * Real.sqrt (q * γ) * 2 :=
      mul_le_mul_of_nonneg_left (by linarith only [hγ]) (by positivity)
    _ = _ := by ring

/-- A homogeneous cutoff solution, restricted to a subcube, still solves
the equation after the cutoff shift is subtracted. -/
theorem inc_local_equation {d : ℕ} {ν : ℝ} (hν : 0 < ν)
    {x y : Vec d} {m i : ℤ} (hsub : cube y i ⊆ cube x m)
    (ω : ℤ → ShellField d) {u : H1Function (cube x m)}
    (hu : IsDivFormWeakSolutionOn (coeffField ν m ω) (cube x m) u 0) :
    let U := cube y i
    let a : CoeffField d := fun z ↦ coeffField ν m ω z - rootCutoffShift ν 1 y i m ω
    let v := u.restrict (cube_isDomain y i).1 hsub
    IsUniformlyElliptic U a ∧
      (∀ᵐ z ∂volume.restrict U, symmPart (a z) = ν • (1 : Mat d)) ∧
      IsDivFormWeakSolutionOn a U v 0 := by
  intro U a v
  have hK := rootCutoffShift_isSkew ν 1 y i m ω
  refine ⟨rootAdjusted_elliptic_on hν 1 y i m ω (cube_isDomain y i).2.1, ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun z ↦
      (symmPart_sub_const_of_skew hK _).trans (FirstOrder.osa_symmPart_coeffField ν m ω z)
  · exact isDivFormWeakSolutionOn_sub_const_of_skew hK
      (isDivFormWeakSolutionOn_restrict (cube_isDomain y i).1 hsub hu)

end AnomalousScaling
