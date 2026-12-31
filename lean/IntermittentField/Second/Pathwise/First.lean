module

public import IntermittentField.Second.Pathwise.Norms
public import IntermittentField.Second.Pathwise.Affine
public import IntermittentField.Second.Compare.Compare
import IntermittentField.Inviscid.Negative.Cells
import IntermittentField.Second.Dirichlet.Linear

/-!
# Step 1: the first differences (e.second.firstbound)

`sections/10-second.tex:44-48`. For `A' = A + 2T`, `T` antisymmetric and `C²`, and solutions `z, z' ∈ H¹₀(D)`
of `-∇·A∇(ℓ_e + z) = 0`, `-∇·A'∇(ℓ_e + z') = 0`: `z' - z` solves `-∇·A'∇w = ∇·g`, `g = 2Te + 2z ∇·T`
(`sopath_step_first`). The comparison `socomp_compare` bounds `z' - z - 𝓡g`, the affine bound `sopath_affine`
bounds `‖z e‖_{H^{1/4}}`, and `𝓡g = 2𝓡(Te) + 𝓡(2z∇·T)`, the last term being `O(Θ‖z‖_{L²})` (`sopath_R_frac`).
-/

public section

namespace IntermittentField

open MeasureTheory Homogenization AnomalousScaling Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support
open scoped Matrix Matrix.Norms.Elementwise

variable {d : ℕ}

/-- `𝓡G ∈ L²(D)`. -/
theorem sopath_memLp_R [NeZero d] (G : Vec d → Vec d) :
    MemLp (sodirR G) 2 (volume.restrict (cube (0 : Vec d) 0)) := by
  obtain ⟨u, h1, -⟩ := sodir_h10 G
  exact u.toH1Function.memL2.ae_eq h1

/-- `‖2 z ∇·T‖_{L²(D)} ≤ 2Θ ‖z‖_{L²(D)}` when `|∇·T| ≤ Θ` on `D`. -/
theorem sopath_two_mul_div_le {b : Vec d → Vec d} {h : Vec d → ℝ} {Θ : ℝ} (hΘ : 0 ≤ Θ)
    (hh : MemLp h 2 (volume.restrict (cube (0 : Vec d) 0)))
    (hb : ∀ x ∈ cube (0 : Vec d) 0, vecNorm (b x) ≤ Θ) :
    Real.sqrt (∫ x in cube (0 : Vec d) 0, vecNormSq ((2 : ℝ) • (h x • b x))) ≤
      2 * Θ * Real.sqrt (∫ x in cube (0 : Vec d) 0, (h x) ^ 2) := by
  have hint : Integrable (fun x ↦ (h x) ^ 2) (volume.restrict (cube (0 : Vec d) 0)) :=
    hh.integrable_sq
  have hle : ∫ x in cube (0 : Vec d) 0, vecNormSq ((2 : ℝ) • (h x • b x)) ≤
      ∫ x in cube (0 : Vec d) 0, (2 * Θ) ^ 2 * (h x) ^ 2 := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x ↦ vecNormSq_nonneg _)
      (hint.const_mul _) ((ae_restrict_iff' ivneg_measurableSet_cube).2
        (Filter.Eventually.of_forall fun x hx ↦ ?_))
    show vecNormSq ((2 : ℝ) • (h x • b x)) ≤ (2 * Θ) ^ 2 * (h x) ^ 2
    rw [← vecNorm_sq_eq_vecNormSq, sopath_vecNorm_smul, sopath_vecNorm_smul, abs_of_pos two_pos]
    have := hb x hx
    have h0 := vecNorm_nonneg (b x)
    nlinarith [abs_nonneg (h x), sq_abs (h x), mul_nonneg (abs_nonneg (h x)) h0,
      mul_nonneg (abs_nonneg (h x)) (sub_nonneg.2 this)]
  rw [integral_const_mul] at hle
  calc Real.sqrt _ ≤ Real.sqrt ((2 * Θ) ^ 2 * ∫ x in cube (0 : Vec d) 0, (h x) ^ 2) :=
        Real.sqrt_le_sqrt hle
    _ = 2 * Θ * Real.sqrt (∫ x in cube (0 : Vec d) 0, (h x) ^ 2) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- **Step 1** (`sections/10-second.tex:44-48`, `e.second.firstbound`). With `A' = A + 2T`, `T` skew
and `C²` with `|Te|, |∇·T| ≤ Θ` (and `Θ`-Lipschitz) on `D`, and solutions `z, z'` of the two cell
problems, `‖(z' - z - 𝓡(2Te)) e‖_{H^{1/4}(D)} ≤ C Θ ℰ(1 + ℰ)³`, `C = C(d)`. -/
theorem sopath_first (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A A' T : Vec d → Mat d),
      IsUniformlyElliptic (cube (0 : Vec d) 0) A → IsUniformlyElliptic (cube (0 : Vec d) 0) A' →
      ∀ ν : ℝ, 0 < ν → (∀ x, symmPart (A x) = ν • (1 : Mat d)) →
      (∀ x, symmPart (A' x) = ν • (1 : Mat d)) →
      ∀ E Θ : ℝ, homogErrorS (1 / 64) 1 0 0 A 1 ≤ E → homogErrorS (1 / 64) 1 0 0 A' 1 ≤ E → 0 ≤ Θ →
      (∀ x, A' x = A x + (2 : ℝ) • T x) → ContDiff ℝ 2 T → (∀ x, (T x).transpose = -T x) →
      ∀ e : Vec d, e ⬝ᵥ e = 1 →
      (∀ x ∈ cube (0 : Vec d) 0, vecNorm (T x *ᵥ e) ≤ Θ) →
      (∀ x ∈ cube (0 : Vec d) 0, ∀ y ∈ cube (0 : Vec d) 0,
        vecNorm (T x *ᵥ e - T y *ᵥ e) ≤ Θ * vecNorm (x - y)) →
      (∀ x ∈ cube (0 : Vec d) 0, vecNorm (sopathDiv T x) ≤ Θ) →
      (∀ x ∈ cube (0 : Vec d) 0, ∀ y ∈ cube (0 : Vec d) 0,
        vecNorm (sopathDiv T x - sopathDiv T y) ≤ Θ * vecNorm (x - y)) →
      ∀ z z' : H10Function (cube (0 : Vec d) 0),
      (∀ φ : H10Function (cube (0 : Vec d) 0),
        ∫ y in cube (0 : Vec d) 0, vecDot (matVecMul (A y) (e + z.grad y)) (φ.grad y) = 0) →
      (∀ φ : H10Function (cube (0 : Vec d) 0),
        ∫ y in cube (0 : Vec d) 0, vecDot (matVecMul (A' y) (e + z'.grad y)) (φ.grad y) = 0) →
      fracSeminorm (1 / 4) (cube (0 : Vec d) 0) (fun x ↦
        (z'.toH1Function.toFun x - z.toH1Function.toFun x -
          sodirR (fun y ↦ (2 : ℝ) • (T y *ᵥ e)) x) • e) ≠ ⊤ ∧
      fracFullNorm (1 / 4) 0 (cube (0 : Vec d) 0) (fun x ↦
        (z'.toH1Function.toFun x - z.toH1Function.toFun x -
          sodirR (fun y ↦ (2 : ℝ) • (T y *ᵥ e)) x) • e) ≤ C * (Θ * (E * (1 + E) ^ 3)) := by
  obtain ⟨Ca, hCa, Ha⟩ := sopath_affine d hd
  obtain ⟨Cc, hCc, Hc⟩ := socomp_compare d hd
  obtain ⟨K, hK, HF⟩ := sopath_force_norm d
  obtain ⟨KR, hKR, HR⟩ := sopath_R_frac d
  refine ⟨2 * (Cc * K * (1 + Ca) + 2 * KR * Ca) + 1, by positivity,
    fun A A' T hA hA' ν hν hs hs' E Θ hE hE' hΘ hAA' hT hskew e he hM0 hL0 hM1 hL1 z z' hz hz' ↦ ?_⟩
  have hE0 : 0 ≤ E := (homogErrorS_nonneg (by norm_num) 1 0 0 A 1).trans hE
  obtain ⟨hzf, hza⟩ := Ha A hA ν hν hs E hE e he z hz
  have hhL : MemLp z.toH1Function.toFun 2 (volume.restrict (cube (0 : Vec d) 0)) :=
    z.toH1Function.memL2
  obtain ⟨hgL, hgf, hgn⟩ := HF T hT e he Θ hΘ hM0 hL0 hM1 hL1 _ hhL hzf _ hza
  have hstep := sopath_step_first hA.1 hT hskew hAA' e hz hz'
  simp only [sopath_matVecMul_eq] at hstep
  obtain ⟨w0, hw0f, hw0g⟩ := sodir_h10
    (fun y ↦ (2 : ℝ) • (T y *ᵥ e + z.toH1Function.toFun y • sopathDiv T y))
  obtain ⟨hc1, hc2⟩ := (Hc A' hA' ν hν (Filter.Eventually.of_forall hs') E hE' _ hgL hgf (z' - z)
    w0 hstep hw0g).1 e he
  have hTe : Continuous fun y ↦ T y *ᵥ e := hT.continuous.matrix_mulVec continuous_const
  have hF2 : MemLp (fun y ↦ (2 : ℝ) • (z.toH1Function.toFun y • sopathDiv T y)) 2
      (volume.restrict (cube (0 : Vec d) 0)) :=
    (sopath_memLp_mul_div hT hhL).const_smul (2 : ℝ)
  have hF1 : MemLp (fun y ↦ (2 : ℝ) • (T y *ᵥ e)) 2 (volume.restrict (cube (0 : Vec d) 0)) :=
    (sodir_memLp_of_continuous hTe).const_smul (2 : ℝ)
  have hsplit : (fun y ↦ (2 : ℝ) • (T y *ᵥ e + z.toH1Function.toFun y • sopathDiv T y)) =
      fun y ↦ (2 : ℝ) • (T y *ᵥ e) + (2 : ℝ) • (z.toH1Function.toFun y • sopathDiv T y) := by
    funext y; rw [smul_add]
  have hR2 := sodirR_add hF1 hF2
  rw [← hsplit] at hR2
  have hae : (fun x ↦ ((z' - z).toH1Function.toFun x - w0.toH1Function.toFun x) • e +
      sodirR (fun y ↦ (2 : ℝ) • (z.toH1Function.toFun y • sopathDiv T y)) x • e) =ᵐ[
      volume.restrict (cube (0 : Vec d) 0)] fun x ↦ (z'.toH1Function.toFun x -
        z.toH1Function.toFun x - sodirR (fun y ↦ (2 : ℝ) • (T y *ᵥ e)) x) • e := by
    filter_upwards [hw0f, hR2] with x h1 h3
    rw [← add_smul]
    congr 1
    rw [h1, h3]
    have hsub : (z' - z).toH1Function.toFun x =
        z'.toH1Function.toFun x - z.toH1Function.toFun x :=
      congrFun (H1Function.sub_toFun z'.toH1Function z.toH1Function) x
    simp only [hsub]
    ring
  rw [← sofrac_seminorm_congr hae, ← sofrac_fullNorm_congr hae]
  have hwL : MemLp (fun x ↦ (z' - z).toH1Function.toFun x - w0.toH1Function.toFun x) 2
      (volume.restrict (cube (0 : Vec d) 0)) :=
    (z' - z).toH1Function.memL2.sub w0.toH1Function.memL2
  obtain ⟨hs1, hn1⟩ := sopath_fullNorm_add_le (s := 1 / 4)
    (sopath_memLp_smul hwL continuous_const) (sopath_memLp_smul (sopath_memLp_R _) continuous_const)
    hc1 (HR _ hF2 e he).1
  refine ⟨hs1, hn1.trans ?_⟩
  have hint := sopath_two_mul_div_le hΘ hhL (b := sopathDiv T) (fun x hx ↦ hM1 x hx)
  have hz2 := (sopath_sqrt_le_fullNorm_smul he z.toH1Function.toFun).trans hza
  have hT2 := (HR _ hF2 e he).2
  have ha0 : 0 ≤ E * (1 + E) := by positivity
  have hA := hc2.trans (mul_le_mul_of_nonneg_left hgn (by positivity : 0 ≤ Cc * (E * (1 + E))))
  have hB := hT2.trans (mul_le_mul_of_nonneg_left (hint.trans
    (mul_le_mul_of_nonneg_left hz2 (by positivity : (0 : ℝ) ≤ 2 * Θ))) hKR.le)
  have h1 : E * (1 + E) * (1 + Ca * (E * (1 + E))) ≤ (1 + Ca) * (E * (1 + E) ^ 3) := by
    have : 1 + Ca * (E * (1 + E)) ≤ (1 + Ca) * (1 + E) ^ 2 := by nlinarith [mul_nonneg hCa.le hE0]
    calc E * (1 + E) * (1 + Ca * (E * (1 + E))) ≤ E * (1 + E) * ((1 + Ca) * (1 + E) ^ 2) :=
          mul_le_mul_of_nonneg_left this ha0
      _ = (1 + Ca) * (E * (1 + E) ^ 3) := by ring
  have h2 : E * (1 + E) ≤ E * (1 + E) ^ 3 := by nlinarith [mul_nonneg hE0 hE0, mul_nonneg ha0 hE0]
  have hP : 0 ≤ Θ * (E * (1 + E) ^ 3) := by positivity
  have h1' := mul_le_mul_of_nonneg_left h1 hΘ
  have h2' := mul_le_mul_of_nonneg_left h2 hΘ
  have hCK : 0 ≤ Cc * K := by positivity
  have hKC : 0 ≤ KR * Ca := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1' hCK, mul_le_mul_of_nonneg_left h2' hKC]

end IntermittentField
