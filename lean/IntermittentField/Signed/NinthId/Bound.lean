module

public import IntermittentField.Signed.NinthId.Ibp
public import IntermittentField.Signed.NinthId.Cutoff
import IntermittentField.Signed.Ninth.Cont
import IntermittentField.Inviscid.Cells.Mean
import IntermittentField.Signed.Ninth.Field
import AnomalousScaling.Prelim.Shared.Subdivision
import MatrixChaos.Frozen.Defs.testSmul
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Identification of `T_{A_*} e`: the cutoff bound

`sections/07-inviscid.tex:297-299`. If `|U^ν - a| ≤ m` almost everywhere on `A_*`, then
`|⟨Φ, 𝟙_{A_*} J^ν_0 e eᵀ⟩| ≤ m C_Φ` with `C_Φ` independent of `ν`, `ω`, `a` and `m` (`cnid_L_le`). The proof cuts `Φ`
off with `ζ_n ↑ 𝟙_{A_*}`: by `cnid_L_eq_ibp` the pairing of `ζ_nΦ` is `-∑ e_j ∫ (U^ν - a) ∂_i(ζ_nΦ_{ij})`
(`∫ ∂_i(ζ_nΦ_{ij}) = 0`), bounded by `m ∫ |∂_i(ζ_nΦ_{ij})| ≤ m (‖∂_iΦ_{ij}‖_{L¹} + ‖Φ_{ij}‖_∞ ∫|∂_iζ_n|)`, and
`ζ_nΦ → Φ` by dominated convergence. No surface integral appears.
-/

public section

open MeasureTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped Distributions

namespace IntermittentField

variable {d : ℕ}

local notation "TF" d => TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤
local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- `∫ ∂_i φ = 0` for a test function. -/
theorem cnid_integral_fderiv (φ : TF d) (i : Fin d) :
    ∫ x : E d, fderiv ℝ (fun y ↦ φ y) x (EuclideanSpace.single i 1) = 0 := by
  obtain ⟨hc, hcs⟩ := cnid_fderiv_cont φ i
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : E d ↦ (1 : ℝ)) (g := fun y ↦ φ y) (v := EuclideanSpace.single i 1)
    (by simp) (by simpa using hc.integrable_of_hasCompactSupport hcs)
    (by simpa using φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)
    (fun _ _ ↦ differentiableAt_const _) (fun x _ ↦ (φ.contDiff.differentiable (by simp)) x)
  simpa using this

/-- The cutoff `ζ_n` as a test function. -/
noncomputable def cnid_cutTF (r : ℝ) (hr : 0 < r) (n : ℕ) : TF d :=
  ⟨cnid_cut r n, (cnid_cut_spec hr).1 n, (cnid_cut_spec hr).2.2.1 n, by simp⟩

/-- `∫ U ∂_iΨ` is bounded by `m ∫ |∂_iΨ|` for `Ψ` supported in `A_*` when `|U - a| ≤ m` a.e. on `A_*`. -/
theorem cnid_integral_U_le [NeZero d] (e : Vec d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (a m : ℝ) (hm : 0 ≤ m)
    (hU : ∀ᵐ y ∂(volume.restrict (cube (0 : Vec d) (-2))), |cnid_U e ν ω y - a| ≤ m) (Ψ : TF d) (i : Fin d)
    (hΨ : tsupport Ψ ⊆ WithLp.ofLp ⁻¹' cube (0 : Vec d) (-2)) :
    |∫ x : E d, cnid_U e ν ω (WithLp.ofLp x) * fderiv ℝ (fun y ↦ Ψ y) x (EuclideanSpace.single i 1)| ≤
      m * ∫ x : E d, |fderiv ℝ (fun y ↦ Ψ y) x (EuclideanSpace.single i 1)| := by
  obtain ⟨hc, hcs⟩ := cnid_fderiv_cont Ψ i
  set G : (E d) → ℝ := fun x ↦ fderiv ℝ (fun y ↦ Ψ y) x (EuclideanSpace.single i 1) with hG
  have hGA : ∀ x, G x ≠ 0 → WithLp.ofLp x ∈ cube (0 : Vec d) (-2) := fun x hx ↦
    hΨ (support_fderiv_subset ℝ (fun h ↦ hx (by simp [hG, h])))
  have hUG := cnid_integrable_U e ν ω hc hcs fun x hx ↦ ivcells_cube_two_subset (hGA x hx)
  have hG1 : Integrable G := hc.integrable_of_hasCompactSupport hcs
  have e1 : ∫ x : E d, cnid_U e ν ω (WithLp.ofLp x) * G x =
      ∫ x : E d, (cnid_U e ν ω (WithLp.ofLp x) - a) * G x := by
    have : ∀ x : E d, (cnid_U e ν ω (WithLp.ofLp x) - a) * G x =
        cnid_U e ν ω (WithLp.ofLp x) * G x - a * G x := fun x ↦ by ring
    simp_rw [this]
    rw [integral_sub hUG (hG1.const_mul a), integral_const_mul, hG, cnid_integral_fderiv]
    simp
  have hae : ∀ᵐ x : E d, WithLp.ofLp x ∈ cube (0 : Vec d) (-2) → |cnid_U e ν ω (WithLp.ofLp x) - a| ≤ m :=
    (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae
      ((ae_restrict_iff' (cube_isDomain (0 : Vec d) (-2)).1.measurableSet).1 hU)
  rw [e1, ← integral_const_mul]
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hG1.abs.const_mul m) ?_
  filter_upwards [hae] with x hx
  by_cases hg : G x = 0
  · simp only [hg, mul_zero, norm_zero]
    exact mul_nonneg hm (abs_nonneg _)
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hx (hGA x hg)) (abs_nonneg _)

/-- **The cutoff bound** (07:297-299): there is `C_Φ ≥ 0` such that for every `ν`, `ω`, `a`, `m ≥ 0` with
`|U^ν - a| ≤ m` a.e. on `A_*`, `|⟨Φ, 𝟙_{A_*} J^ν_0 e eᵀ⟩| ≤ m C_Φ`. -/
theorem cnid_L_le [NeZero d] (e : Vec d) (Φ : CnTest d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (a m : ℝ), 0 ≤ m →
      (∀ᵐ y ∂(volume.restrict (cube (0 : Vec d) (-2))), |cnid_U e ν ω y - a| ≤ m) →
        |cnlim_L e ν ω Φ| ≤ m * C := by
  set r : ℝ := (3 : ℝ) ^ (-2 : ℤ) / 2 with hr_def
  have hr : 0 < r := by positivity
  have hA : ∀ x : E d, WithLp.ofLp x ∈ cube (0 : Vec d) (-2) ↔ ∀ k, |WithLp.ofLp x k| < r := fun x ↦ by
    rw [Root.rootNear_mem_cube_iff]; simp [hr_def]
  obtain ⟨hcd, hcm, hcc, hts, hct, hci⟩ := cnid_cut_spec (d := d) hr
  choose B hB using fun i j ↦ (Φ i j).continuous.bounded_above_of_compact_support (Φ i j).hasCompactSupport
  have hB0 : ∀ i j, 0 ≤ B i j := fun i j ↦ (norm_nonneg _).trans (hB i j 0)
  set I : Fin d → Fin d → ℝ := fun i j ↦ ∫ x : E d, |fderiv ℝ (fun y ↦ Φ i j y) x (EuclideanSpace.single i 1)|
    with hI
  set K : ℝ := 2 * (2 * r) ^ (d - 1) with hK
  have hK0 : 0 ≤ K := by positivity
  have hI0 : ∀ i j, 0 ≤ I i j := fun i j ↦ integral_nonneg fun x ↦ abs_nonneg _
  refine ⟨∑ i, ∑ j, |e j| * (I i j + B i j * K), by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    have := hI0 i j; have := hB0 i j; positivity, fun ν ω a m hm hU ↦ ?_⟩
  set ζ : ℕ → TF d := fun n ↦ cnid_cutTF r hr n with hζ
  set Φn : ℕ → CnTest d := fun n ↦ MatrixChaos.testSmul (ζ n) Φ with hΦn
  have hΦn_apply : ∀ n i j (x : E d), Φn n i j x = Φ i j x * cnid_cut r n x := fun n i j x ↦ rfl
  have hsupp : ∀ n i j, tsupport (Φn n i j) ⊆ WithLp.ofLp ⁻¹' cube (0 : Vec d) (-2) := fun n i j ↦ by
    have h1 : ⇑(Φn n i j) = ⇑(Φ i j) * cnid_cut r n := funext fun x ↦ rfl
    rw [h1]
    exact (tsupport_mul_subset_right).trans ((hts n).trans fun x hx ↦ (hA x).2 hx)
  have hdζ : ∀ n i, Continuous (fun x : E d ↦ fderiv ℝ (cnid_cut r n) x (EuclideanSpace.single i 1)) ∧
      HasCompactSupport (fun x : E d ↦ fderiv ℝ (cnid_cut r n) x (EuclideanSpace.single i 1)) := fun n i ↦
    ⟨((hcd n).continuous_fderiv (by simp)).clm_apply continuous_const, (hcc n).fderiv_apply ℝ _⟩
  have hGn : ∀ n i j (x : E d), fderiv ℝ (fun y ↦ Φn n i j y) x (EuclideanSpace.single i 1) =
      Φ i j x * fderiv ℝ (cnid_cut r n) x (EuclideanSpace.single i 1) +
        cnid_cut r n x * fderiv ℝ (fun y ↦ Φ i j y) x (EuclideanSpace.single i 1) := fun n i j x ↦ by
    have : (fun y ↦ Φn n i j y) = fun y ↦ Φ i j y * cnid_cut r n y := rfl
    rw [this, fderiv_fun_mul ((Φ i j).contDiff.differentiable (by simp) x)
      (((hcd n).differentiable (by simp)) x)]
    simp [smul_eq_mul]
  have hj : ∀ n i j, ∫ x : E d, |fderiv ℝ (fun y ↦ Φn n i j y) x (EuclideanSpace.single i 1)| ≤
      I i j + B i j * K := fun n i j ↦ by
    obtain ⟨hc1, hc2⟩ := cnid_fderiv_cont (Φn n i j) i
    obtain ⟨hc3, hc4⟩ := cnid_fderiv_cont (Φ i j) i
    obtain ⟨hc5, hc6⟩ := hdζ n i
    have hint1 : Integrable fun x : E d ↦ |fderiv ℝ (fun y ↦ Φ i j y) x (EuclideanSpace.single i 1)| :=
      hc3.abs.integrable_of_hasCompactSupport hc4.abs
    have hint2 : Integrable fun x : E d ↦ |fderiv ℝ (cnid_cut r n) x (EuclideanSpace.single i 1)| :=
      hc5.abs.integrable_of_hasCompactSupport hc6.abs
    calc ∫ x : E d, |fderiv ℝ (fun y ↦ Φn n i j y) x (EuclideanSpace.single i 1)|
        ≤ ∫ x : E d, (|fderiv ℝ (fun y ↦ Φ i j y) x (EuclideanSpace.single i 1)| +
            B i j * |fderiv ℝ (cnid_cut r n) x (EuclideanSpace.single i 1)|) := by
          refine integral_mono (hc1.abs.integrable_of_hasCompactSupport hc2.abs)
            (hint1.add (hint2.const_mul _)) fun x ↦ ?_
          rw [hGn]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (hcm n x).1]
          have := hB i j x
          rw [Real.norm_eq_abs] at this
          nlinarith [abs_nonneg (fderiv ℝ (cnid_cut r n) x (EuclideanSpace.single i 1)),
            abs_nonneg (fderiv ℝ (fun y ↦ Φ i j y) x (EuclideanSpace.single i 1)), (hcm n x).2, (hcm n x).1]
      _ = I i j + B i j * ∫ x : E d, |fderiv ℝ (cnid_cut r n) x (EuclideanSpace.single i 1)| := by
          rw [integral_add hint1 (hint2.const_mul _), integral_const_mul]
      _ ≤ I i j + B i j * K := by
          have := mul_le_mul_of_nonneg_left (hci n i) (hB0 i j)
          linarith
  have hbound : ∀ n, |cnlim_L e ν ω (Φn n)| ≤ m * ∑ i, ∑ j, |e j| * (I i j + B i j * K) := fun n ↦ by
    rw [cnid_L_eq_ibp e ν ω (Φn n) (hsupp n), abs_neg, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    have h1 := (cnid_integral_U_le e ν ω a m hm hU (Φn n i j) i (hsupp n i j)).trans
      (mul_le_mul_of_nonneg_left (hj n i j) hm)
    calc |e j| * |∫ x : E d, cnid_U e ν ω (WithLp.ofLp x) * fderiv ℝ (fun y ↦ Φn n i j y) x
            (EuclideanSpace.single i 1)| ≤ |e j| * (m * (I i j + B i j * K)) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = m * (|e j| * (I i j + B i j * K)) := by ring
  have hF0 : ∀ (x : E d) i j, WithLp.ofLp x ∉ cube (0 : Vec d) (-2) → cnlim_F e ν ω x i j = 0 :=
    fun x i j hx ↦ by simp [cnlim_F_apply, Set.indicator_of_notMem hx]
  have hlim : Tendsto (fun n ↦ cnlim_L e ν ω (Φn n)) atTop (𝓝 (cnlim_L e ν ω Φ)) := by
    simp only [cnlim_L_eq_integral]
    refine tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ ?_
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖Φ i j x * cnlim_F e ν ω x i j‖)
      (fun n ↦ (cnlim_integrable_F e ν ω i j (Φn n i j).continuous).aestronglyMeasurable)
      (cnlim_integrable_F e ν ω i j (Φ i j).continuous).norm (fun n ↦ Eventually.of_forall fun x ↦ ?_)
      (Eventually.of_forall fun x ↦ ?_)
    · have hz := hcm n x
      simp only [hΦn_apply, norm_mul, Real.norm_of_nonneg hz.1]
      have : 0 ≤ ‖Φ i j x‖ * ‖cnlim_F e ν ω x i j‖ := by positivity
      nlinarith [hz.2, hz.1]
    · by_cases hx : WithLp.ofLp x ∈ cube (0 : Vec d) (-2)
      · have := (hct x ((hA x).1 hx)).const_mul (Φ i j x)
        simp only [hΦn_apply, mul_one] at this ⊢
        simpa [mul_assoc] using this.mul_const (cnlim_F e ν ω x i j)
      · simp [hF0 x i j hx]
  exact le_of_tendsto hlim.abs (Eventually.of_forall hbound)

end IntermittentField
