module

public import QuenchedIntermittency.Separation.Background.Errors.Jbound
import AnomalousScaling.Prelim.CountGeo.ShellFields
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic

/-!
# Ellipticity of `ã = a_m - (k_m - k_r)_{□_r}` (*Quenched intermittency*, Lemma 10.1)

`sections/08-separation.tex:17`: `ã` is `a_m` minus a constant skew matrix, hence uniformly elliptic on
every bounded set; this is what the summation over Whitney cubes needs.
-/

public section

open Homogenization MeasureTheory
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling

namespace QuenchedIntermittency.Separation

variable {d : ℕ}

/-- `ã = a_m - (k_m - k_r)_{□_r}` is uniformly elliptic on `□_r`. -/
theorem qibTilde_isUniformlyElliptic {ν : ℝ} (hν : 0 < ν) {ω : ℤ → ShellField d}
    (hω : Cutoff.LowerTailGood ω) {r m : ℤ} (hrm : r ≤ m) :
    IsUniformlyElliptic (cube (0 : Vec d) r) (qibTilde ν ω m r) := by
  have hcube : Bornology.IsBounded (cube (0 : Vec d) r) :=
    (Metric.isBounded_ball (x := (0 : Vec d)) (r := (3 : ℝ) ^ r / 2)).subset fun y hy ↦ by
      rw [Metric.mem_ball, dist_eq_norm]
      exact mem_cube_iff_norm_sub_lt.1 hy
  have hfin : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) r)) :=
    ⟨by simpa using hcube.measure_lt_top⟩
  have h1 := fun z ↦ coeffField_sub_average_eq hω ν (l' := r + 2) (l := r) (m := m)
    (by lia) hrm (0 : Vec d) 0 r r z
  have h2 := fun z ↦ coeffField_sub_average_eq hω ν (l' := r + 2) (l := m) (m := m)
    (by lia) le_rfl (0 : Vec d) 0 r r z
  have hH0 : countH ω (cube (0 : Vec d) r) (cube 0 r) (r + 2) r m = 0 := by
    simp [countH]
  have hshift : qibTilde ν ω m r = fun z ↦ coeffField ν m ω z +
      (-countH ω (cube 0 r) (cube 0 r) (r + 2) m m) := by
    funext z
    have e1 := h1 z
    have e2 := h2 z
    rw [hH0, show r + 2 - 2 = r by lia] at e1
    rw [show r + 2 - 2 = r by lia] at e2
    have h0 : volumeAverageMat (cube (0 : Vec d) r)
        (fun w ↦ (coeffField ν m ω).toFun w - (coeffField ν m ω).toFun w) = 0 := by
      funext i j
      simp [volumeAverageMat, volumeAverage]
    rw [h0, sub_zero] at e2
    rw [qibTilde]
    change _ - volumeAverageMat _ (fun w ↦ (coeffField ν m ω).toFun w - (coeffField ν r ω).toFun w) = _
    rw [e1, add_zero]
    rw [e2]
    abel
  rw [hshift]
  exact @IsUniformlyElliptic.add_constant_skew d _ _ (coeffField_isUniformlyElliptic hν m ω hcube)
    hfin _ (by
      change Matrix.transpose (-_) = _
      rw [Matrix.transpose_neg]
      exact congrArg Neg.neg (matTranspose_countH ω _ _ _ _ _))

end QuenchedIntermittency.Separation
