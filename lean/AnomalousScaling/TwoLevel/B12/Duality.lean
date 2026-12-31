module

public import AnomalousScaling.TwoLevel.Dipole.Representer
import AnomalousScaling.TwoLevel.Dipole.Energy
public import AnomalousScaling.Frozen.Defs.affineSlope
public import AnomalousScaling.Frozen.Defs.IsWeakSolution
public import AnomalousScaling.Frozen.cube_isDomain
import AnomalousScaling.Frozen.eq_affineSlope_iff
import AnomalousScaling.Frozen.eq_solution_iff
public import AnomalousScaling.TwoLevel.B12.ShellResponse

/-!
# Dipole testing of a Poisson response

The calculation in AZ 09:494–498 applies to a response on either the parent
or the child. Testing the dipole equation with the response and the response
equation with the dipole transfers the fitted slope to the forcing.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

private theorem coeFn_dipole_test_gradient {U : Set (Vec d)} (v : H10Function U) :
    hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function v))
      =ᵐ[volume.restrict U] v.toH1Function.grad := by
  rw [ZeroTraceSobolev.gradient_ofH10Function]
  filter_upwards [coeFn_hilbertVectorL2ToVectorL2 v.toH1Function.gradToHilbertVectorL2,
    v.toH1Function.coeFn_gradToHilbertVectorL2] with x h₁ h₂
  rw [h₁, h₂]
  rfl

/-- Pair the slope of a zero-trace Poisson response with the dipole on its domain. -/
theorem vecDot_affineSlope_eq_dipole_forcing [NeZero d] {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) {z : Vec d} {l : ℤ} (hVU : cube z l ⊆ U)
    (e : Vec d) (φ : H10Function U)
    (hφ : ∀ v : H10Function U,
      ∫ x in U, vecDot (φ.toH1Function.grad x) (v.toH1Function.grad x) =
        ∫ x in cube z l, 12 * (3 : ℝ) ^ (-(((d : ℤ) + 2) * l)) * vecDot e (x - z) * v x)
    {σ : ℝ} (hσ : 0 < σ) {f : VectorL2 U} {w : ZeroTraceSobolev U}
    (hw : IsWeakSolution U (fun _ ↦ σ • (1 : Mat d)) 0 f w) :
    let hV := cube_isDomain z l
    let wV := ((Lp.memLp w.toL2).mono_measure (Measure.restrict_mono hVU le_rfl)).toLp w.toL2
    vecDot e (affineSlope (cube z l) hV wV) =
      -σ⁻¹ * ∫ x in U, vecDot (φ.toH1Function.grad x) (f x) := by
  intro hV wV
  let V := cube z l
  let s : ℝ := 3 ^ l
  let D := fun x : Vec d ↦ 12 / s ^ (d + 2) * vecDot e (x - z)
  have hs : 0 < s := by positivity
  have hball : V = Metric.ball z (s / 2) := azDipole_cube_eq_ball _ _
  obtain ⟨v, hval, hgrad⟩ := ZeroTraceSobolev.exists_h10Function hU w
  have hrep : (wV : Vec d → ℝ) =ᵐ[volume.restrict V] v.toH1Function.toFun := by
    have h := ae_restrict_of_ae_restrict_of_subset hVU v.toH1Function.coeFn_toScalarL2
    rw [hval] at h
    exact (MemLp.coeFn_toLp ((Lp.memLp w.toL2).mono_measure
      (Measure.restrict_mono hVU le_rfl))).trans h
  have hdip : ∫ x in V, D x * wV x = vecDot e (affineSlope V hV wV) := by
    obtain ⟨c, hc⟩ := (eq_affineSlope_iff V hV wV _).1 rfl
    have hmw : MemLp (wV : Vec d → ℝ) 2 (volume.restrict V) := Lp.memLp _
    generalize hSlope : affineSlope V hV wV = g at hc ⊢
    generalize (wV : Vec d → ℝ) = f₀ at hc hmw ⊢
    rw [hball] at hmw hc
    simpa only [D, hball] using azDipole_integral_eq_affineSlope hs hmw hc e
  have hweak := hw (ZeroTraceSobolev.ofH10Function φ)
  let G := fun u : ZeroTraceSobolev U ↦ hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient u)
  have hG : G w =ᵐ[volume.restrict U] v.toH1Function.grad := by
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w),
      v.toH1Function.coeFn_gradToHilbertVectorL2] with x h₁ h₂
    exact h₁.trans (by rw [← hgrad, h₂]; rfl)
  have hGφ := coeFn_dipole_test_gradient φ
  have hleft :
      (∫ x in U, vecDot (matVecMul (σ • (1 : Mat d)) (0 + G w x))
        (G (ZeroTraceSobolev.ofH10Function φ) x)) =
      σ * ∫ x in U, vecDot (φ.toH1Function.grad x) (v.toH1Function.grad x) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hG, hGφ] with x hx hxφ
    rw [zero_add, hx, hxφ, smul_matVecMul, show ∀ y : Vec d, matVecMul (1 : Mat d) y = y
      from Matrix.one_mulVec, vecDot_smul_left, vecDot_comm (v.toH1Function.grad x)]
  have hright :
      (∫ x in U, vecDot (f x) (G (ZeroTraceSobolev.ofH10Function φ) x)) =
      ∫ x in U, vecDot (φ.toH1Function.grad x) (f x) := by
    apply integral_congr_ae
    filter_upwards [hGφ] with x hx
    exact (congrArg (vecDot (f x)) hx).trans (vecDot_comm _ _)
  change (∫ x in U, vecDot (matVecMul (σ • (1 : Mat d)) (0 + G w x))
    (G (ZeroTraceSobolev.ofH10Function φ) x)) =
      -∫ x in U, vecDot (f x) (G (ZeroTraceSobolev.ofH10Function φ) x) at hweak
  rw [hleft, hright, hφ v] at hweak
  simp only [azDipole_coeff] at hweak
  have heq : ∫ x in V, D x * v x = ∫ x in V, D x * wV x :=
    integral_congr_ae (hrep.symm.mono fun _ hx ↦ congrArg (_ * ·) hx)
  change σ * (∫ x in V, D x * v x) = _ at hweak
  rw [heq, hdip] at hweak
  apply (mul_left_cancel₀ hσ.ne')
  rw [hweak]
  field_simp


/-- Pair the slope of a band-forced Poisson response with the dipole, shell by shell. -/
theorem vecDot_affineSlope_bandData_eq_dipole_sum [NeZero d] {y z : Vec d} {m l : ℤ}
    (hU : IsOpenBoundedConvexDomain (cube y m)) (hVU : cube z l ⊆ cube y m)
    (e : Vec d) (φ : H10Function (cube y m))
    (hφ : ∀ v : H10Function (cube y m),
      ∫ x in cube y m, vecDot (φ.toH1Function.grad x) (v.toH1Function.grad x) =
        ∫ x in cube z l, 12 * (3 : ℝ) ^ (-(((d : ℤ) + 2) * l)) * vecDot e (x - z) * v x)
    {σ : ℝ} (hσ : 0 < σ) (ω : ℤ → ShellField d) (hω : Cutoff.LowerTailGood ω)
    {lo hi : ℤ} (hlo : lo ≤ hi) {F : Vec d → Vec d}
    (hF : MemLp F 2 (volume.restrict (cube y m))) :
    let w := solutionZeroTrace (cube y m) (cube_isDomain y m)
      (fun _ ↦ σ • (1 : Mat d)) (const_isUniformlyElliptic hσ _) 0 (bandData ω lo hi y m hF)
    let wV := ((Lp.memLp w.toL2).mono_measure (Measure.restrict_mono hVU le_rfl)).toLp w.toL2
    vecDot e (affineSlope (cube z l) (cube_isDomain z l) wV) =
      -σ⁻¹ * ∑ k ∈ Finset.Ioc lo hi, ∫ x in cube y m,
        vecDot (φ.toH1Function.grad x) (matVecMul (ω k x) (F x)) := by
  intro w wV
  have hw : IsWeakSolution (cube y m) (fun _ ↦ σ • (1 : Mat d)) 0 (bandData ω lo hi y m hF) w :=
    (eq_solution_iff _ (cube_isDomain y m) _ (const_isUniformlyElliptic hσ _) 0 _ w).1 rfl
  rw [vecDot_affineSlope_eq_dipole_forcing hU hVU e φ hφ hσ hw]
  congr 1
  let J := Finset.Ioc lo hi
  have hband (x : Vec d) : shellBand ω lo hi x = ∑ k ∈ J, ω k x := by
    simp only [shellBand, cutoffSum, dite_eq_left hω, J]
    rw [Cutoff.cutoff_sub_cutoff_eq_finiteShellIncrement ⟨ω, hω⟩ hlo,
      Cutoff.finiteShellIncrement_apply]
    rfl
  have hcoe : (bandData ω lo hi y m hF : Vec d → Vec d) =ᵐ[volume.restrict (cube y m)]
      fun x ↦ matVecMul (shellBand ω lo hi x) (F x) := MemLp.coeFn_toLp _
  rw [← integral_finsetSum J fun k _ ↦ integrableOn_vecDot_of_memVectorL2
    φ.toH1Function.grad_memVectorL2 (memLp_twoLevel_shell_mulVec (ω k) hF)]
  apply integral_congr_ae
  filter_upwards [hcoe] with x hx
  change vecDot (φ.toH1Function.grad x) (bandData ω lo hi y m hF x) =
    ∑ k ∈ J, vecDot (φ.toH1Function.grad x) (matVecMul (ω k x) (F x))
  rw [hx, hband]
  let T : Mat d →+ ℝ :=
    { toFun := fun A ↦ vecDot (φ.toH1Function.grad x) (matVecMul A (F x))
      map_zero' := by simp [vecDot, matVecMul]
      map_add' := fun A B ↦ by
        change vecDot _ (matVecMul (A + B) (F x)) = _
        rw [add_matVecMul, vecDot_add_right] }
  exact map_sum T (fun k ↦ ω k x) J

end AnomalousScaling.TwoLevel
