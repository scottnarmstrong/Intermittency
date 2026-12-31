module

public import IntermittentField.Exponents.Replacement.Core
import IntermittentField.Exponents.Replacement.Skew
import IntermittentField.Local.Base.Comparison
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.LocalStability.Meas.Solution
import AnomalousScaling.Block.Defect12.Indicator

/-!
# The energy bound of Lemma 8.3 for several cubes at once

The energy bound of Lemma 8.3 (`sections/08-exponents.tex:100–138`) for `r` cubes
`Q_α = x_α + □_i`, each with its own constant skew matrix `H_α` (the bilinear estimate is for `a - H_α`;
`exrepl_skew_flux_zero` moves the shift into the flux of the cube), whose enlargements
`U_α = x_α + □_{i+2} ⊆ D` are pairwise disjoint: the cutoff is `η = ∑ η_α`, and the energy identity of `exrepl_identity_multi` (with `ψ = ∑ c_α η_α`) gives
`∑_α ∫_{Q_α} ν|∇u|² + ∫_{D ∖ ⋃ U_α} ν|∇(u-v)|² ≤ 9 ∑_α A_α² ∫_{𝒜_α} ν|∇v|²`
from the bilinear estimate on each annulus `𝒜_α` with constant `A_α ≥ 1`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)

namespace IntermittentField

variable {d : ℕ}

/-- The absorption of one cube: `A (√Eu √V + √V √Ew) ≤ 4 A² V + S/4` when `Eu, Ew ≤ S`. -/
private theorem exrepl_sqrt_absorb {A V Eu Ew S : ℝ} (hA : 0 ≤ A) (hV : 0 ≤ V) (hS : 0 ≤ S)
    (hEu : Eu ≤ S) (hEw : Ew ≤ S) :
    A * (√Eu * √V) + A * (√V * √Ew) ≤ 4 * (A ^ 2 * V) + S / 4 := by
  have h1 : √Eu ≤ √S := Real.sqrt_le_sqrt hEu
  have h2 : √Ew ≤ √S := Real.sqrt_le_sqrt hEw
  have hV0 := Real.sqrt_nonneg V
  have hS0 := Real.sqrt_nonneg S
  have h3 : A * (√Eu * √V) ≤ A * (√S * √V) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hV0) hA
  have h4 : A * (√V * √Ew) ≤ A * (√V * √S) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hV0) hA
  nlinarith [sq_nonneg (2 * (A * √V) - √S / 2), Real.sq_sqrt hV, Real.sq_sqrt hS]

/-- Pointwise replacement energy bound. For a cutoff value `e ∈ [0, 1]`, both `ν|gu|²` and `ν|gu - gv|²` are at most
`2 ((1-e) ν |gu - gv|² + e ν |gu|²) + 2 ν |gv|²`. -/
theorem exrepl_energy_bound {ν e : ℝ} (hν : 0 ≤ ν) (he0 : 0 ≤ e) (he1 : e ≤ 1) (gu gv : Vec d) :
    ν * vecNormSq gu ≤ 2 * ((1 - e) * (ν * vecNormSq (gu - gv)) + e * (ν * vecNormSq gu))
        + 2 * (ν * vecNormSq gv) ∧
      ν * vecNormSq (gu - gv) ≤ 2 * ((1 - e) * (ν * vecNormSq (gu - gv)) + e * (ν * vecNormSq gu))
        + 2 * (ν * vecNormSq gv) := by
  have hu := vecNormSq_add_le (gu - gv) gv
  rw [sub_add_cancel] at hu
  have hw := vecNormSq_sub_le gu gv
  have hu' := mul_le_mul_of_nonneg_left hu hν
  have hw' := mul_le_mul_of_nonneg_left hw hν
  have n1 := mul_nonneg hν (vecNormSq_nonneg gu)
  have n2 := mul_nonneg hν (vecNormSq_nonneg gv)
  have n3 := mul_nonneg hν (vecNormSq_nonneg (gu - gv))
  have he := sub_nonneg.2 he1
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hw' he, mul_nonneg he0 n1, mul_nonneg he n2, mul_nonneg he0 n2,
      mul_le_mul_of_nonneg_left hu' he]
  · nlinarith [mul_le_mul_of_nonneg_left hu' he0, mul_nonneg he n3, mul_nonneg he0 n1, mul_nonneg he n2,
      mul_nonneg he0 n2]

private theorem exrepl_isOpen_cube (x₀ : Vec d) (j : ℤ) : IsOpen (cube x₀ j) := by
  rw [AnomalousScaling.Block.blk_cube_eq_ball]
  exact Metric.isOpen_ball

/-- The ball where the cutoff is `1` lies in `x₀ + □_{i+2}`. -/
private theorem exrepl_ball_subset (x₀ : Vec d) (i : ℤ) :
    Metric.ball x₀ (5 / 4 * (3 : ℝ) ^ i) ⊆ cube x₀ (i + 2) := by
  intro p hp
  rw [Metric.mem_ball, dist_eq_norm] at hp
  rw [mem_cube_iff_norm_sub_lt, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
  have := zpow_pos (three_pos : (0 : ℝ) < 3) i
  norm_num
  linarith

/-- The cutoff gradient of a combination of cutoffs. -/
private theorem exreplGrad_sum {ι : Type*} [Fintype ι] {f : ι → Vec d → ℝ}
    (hf : ∀ α, ContDiff ℝ (⊤ : ℕ∞) (f α)) (x : Vec d) :
    exreplGrad (fun y ↦ ∑ α, f α y) x = ∑ α, exreplGrad (f α) x := by
  have hd : ∀ α ∈ Finset.univ, DifferentiableAt ℝ (f α) x := fun α _ ↦ (hf α).differentiable (by simp) x
  funext i
  simp [exreplGrad, fderiv_fun_sum hd, Finset.sum_apply]

private theorem exrepl_vecDot_sum_left {ι : Type*} [Fintype ι] (g : ι → Vec d) (y : Vec d) :
    vecDot (∑ α, g α) y = ∑ α, vecDot (g α) y := by
  simp only [vecDot, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- A finite sum of functions with compact support in `D` has compact support in `D`. -/
private theorem exrepl_sum_support {ι : Type*} [Fintype ι] {D : Set (Vec d)} {g : ι → Vec d → ℝ}
    (hc : ∀ α, HasCompactSupport (g α)) (hD : ∀ α, tsupport (g α) ⊆ D) :
    HasCompactSupport (fun p ↦ ∑ α, g α p) ∧ tsupport (fun p ↦ ∑ α, g α p) ⊆ D := by
  have hsub : tsupport (fun p ↦ ∑ α, g α p) ⊆ ⋃ α, tsupport (g α) := by
    refine closure_minimal (fun p hp ↦ ?_) (isClosed_iUnion_of_finite fun α ↦ isClosed_tsupport _)
    obtain ⟨α, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    exact Set.mem_iUnion.2 ⟨α, subset_tsupport _ h⟩
  exact ⟨(isCompact_iUnion fun α ↦ hc α).of_isClosed_subset (isClosed_tsupport _) hsub,
    hsub.trans (Set.iUnion_subset hD)⟩

/-- One cube of `exrepl_energy_core_multi`: the flux terms of the identity for the cutoff of the cube are
integrable on `D`, and, for suitable constants `cv`, `cw`, bounded through the bilinear estimate on the
annulus. -/
private theorem exrepl_cube_term [NeZero d] {D : Set (Vec d)} (hD : IsOpenBoundedConvexDomain D)
    {x₀ : Vec d} {i : ℤ} (hQ : cube x₀ (i + 2) ⊆ D) {a a' : CoeffField d}
    (ha : IsUniformlyElliptic D a) {ν : ℝ}
    (hga : ∀ᵐ p ∂volume.restrict (exreplAnnulus x₀ i), a p = a' p)
    {u v : H1Function D} (hu : IsDivFormWeakSolutionOn a D u 0)
    (hv : IsDivFormWeakSolutionOn a' D v 0) (w : H10Function D) (hw : w.toH1Function = u - v)
    {A : ℝ}
    (hBL : ∀ f g : H1Function (exreplAnnulus x₀ i),
      IsDivFormWeakSolutionOn a (exreplAnnulus x₀ i) f 0 →
      IsDivFormWeakSolutionOn a (exreplAnnulus x₀ i) g 0 →
      ∃ c : ℝ, |∫ p in exreplAnnulus x₀ i, vecDot (exreplGrad (exreplCutoff x₀ i) p)
          (matVecMul (a p) (f.grad p)) * (g p - c)| ≤
        A * (√(∫ p in exreplAnnulus x₀ i, ν * vecNormSq (f.grad p)) *
          √(∫ p in exreplAnnulus x₀ i, ν * vecNormSq (g.grad p)))) :
    ∃ cv cw : ℝ, Integrable (fun p ↦ vecDot (exreplGrad (exreplCutoff x₀ i) p)
        ((v p - cv) • matVecMul (a p) (u.grad p) + (w p - cw) • matVecMul (a p) (v.grad p)))
        (volume.restrict D) ∧
      |∫ p in D, vecDot (exreplGrad (exreplCutoff x₀ i) p)
        ((v p - cv) • matVecMul (a p) (u.grad p) + (w p - cw) • matVecMul (a p) (v.grad p))| ≤
      A * (√(∫ p in exreplAnnulus x₀ i, ν * vecNormSq (u.grad p)) *
          √(∫ p in exreplAnnulus x₀ i, ν * vecNormSq (v.grad p))) +
      A * (√(∫ p in exreplAnnulus x₀ i, ν * vecNormSq (v.grad p)) *
          √(∫ p in exreplAnnulus x₀ i, ν * vecNormSq (w.grad p))) := by
  have hDo : IsOpen D := hD.isOpen
  have hAo := isOpen_exreplAnnulus x₀ i
  have hAD : exreplAnnulus x₀ i ⊆ D := (exreplAnnulus_subset x₀ i).trans hQ
  have haA : IsUniformlyElliptic (exreplAnnulus x₀ i) a :=
    ⟨fun p q ↦ (ha.1 p q).mono_measure (Measure.restrict_mono hAD le_rfl),
      ha.2.imp fun lam hl ↦ ⟨hl.1, ae_restrict_of_ae_restrict_of_subset hAD hl.2⟩⟩
  have hfinD : IsFiniteMeasure (volume.restrict D) := hD.isBoundedDomain.isFiniteMeasure_restrict_volume
  have : IsFiniteMeasure (volumeMeasureOn D) := hfinD
  have hfinA : IsFiniteMeasure (volume.restrict (exreplAnnulus x₀ i)) :=
    isFiniteMeasure_of_le _ (Measure.restrict_mono hAD le_rfl)
  let f : H1Function (exreplAnnulus x₀ i) := u.restrict hAo hAD
  let g : H1Function (exreplAnnulus x₀ i) := v.restrict hAo hAD
  have hf : IsDivFormWeakSolutionOn a (exreplAnnulus x₀ i) f 0 :=
    Algsuperdiff.Section4.Provider.ExcessDecay.isDivFormWeakSolutionOn_restrict hAo hAD hu
  have hg : IsDivFormWeakSolutionOn a (exreplAnnulus x₀ i) g 0 :=
    exrepl_solution_congr hga
      (Algsuperdiff.Section4.Provider.ExcessDecay.isDivFormWeakSolutionOn_restrict hAo hAD hv)
  have hfg : IsDivFormWeakSolutionOn a (exreplAnnulus x₀ i) (f - g) 0 :=
    exrepl_solution_sub haA hf hg
  obtain ⟨cv, hcv⟩ := hBL f g hf hg
  obtain ⟨cw, hcw⟩ := hBL g (f - g) hg hfg
  have hwv : ∀ p, w p = u p - v p := fun p ↦ by rw [hw, H1Function.sub_toFun]
  have hgw : ∀ p, w.grad p = u.grad p - v.grad p := fun p ↦ by rw [hw, H1Function.sub_grad]
  have hfgx : ∀ p, (f - g).toFun p = u p - v p := fun p ↦ by
    rw [H1Function.sub_toFun]
    rfl
  have hfin : IsFiniteMeasureOnCompacts (volume.restrict D) := inferInstance
  have hη : MemLp (exreplGrad (exreplCutoff x₀ i)) ⊤ (volume.restrict D) :=
    exreplGrad_memLp (exreplCutoff_contDiff x₀ i) (exreplCutoff_hasCompactSupport x₀ i) ⊤ _
  have T1 : Integrable (fun p ↦ vecDot (exreplGrad (exreplCutoff x₀ i) p)
      ((v p - cv) • matVecMul (a p) (u.grad p))) (volume.restrict D) :=
    exrepl_integrable_weighted hη (v.memL2.sub (memLp_const cv)) (exrepl_memLp_flux ha u)
  have T2 : Integrable (fun p ↦ vecDot (exreplGrad (exreplCutoff x₀ i) p)
      ((w p - cw) • matVecMul (a p) (v.grad p))) (volume.restrict D) :=
    exrepl_integrable_weighted hη (w.memL2.sub (memLp_const cw)) (exrepl_memLp_flux ha v)
  have T1A := T1.mono_measure (Measure.restrict_mono hAD le_rfl)
  have T2A := T2.mono_measure (Measure.restrict_mono hAD le_rfl)
  have hY : Integrable (fun p ↦ vecDot (exreplGrad (exreplCutoff x₀ i) p)
      ((v p - cv) • matVecMul (a p) (u.grad p) + (w p - cw) • matVecMul (a p) (v.grad p)))
      (volume.restrict D) := by
    simp only [vecDot_add_right]
    exact T1.add T2
  refine ⟨cv, cw, hY, ?_⟩
  have hXD : ∫ p in D, vecDot (exreplGrad (exreplCutoff x₀ i) p)
      ((v p - cv) • matVecMul (a p) (u.grad p) + (w p - cw) • matVecMul (a p) (v.grad p)) =
      ∫ p in exreplAnnulus x₀ i, vecDot (exreplGrad (exreplCutoff x₀ i) p)
      ((v p - cv) • matVecMul (a p) (u.grad p) + (w p - cw) • matVecMul (a p) (v.grad p)) :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hDo.measurableSet hAD fun p hp ↦ by
      rw [exreplGrad_cutoff_eq_zero x₀ i hp.2, vecDot_zero_left]
  have e1 : ∫ p in exreplAnnulus x₀ i, vecDot (exreplGrad (exreplCutoff x₀ i) p)
      ((v p - cv) • matVecMul (a p) (u.grad p)) = ∫ p in exreplAnnulus x₀ i,
      vecDot (exreplGrad (exreplCutoff x₀ i) p) (matVecMul (a p) (f.grad p)) * (g p - cv) :=
    integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by
      beta_reduce
      rw [vecDot_smul_right, mul_comm]
      rfl)
  have e2 : ∫ p in exreplAnnulus x₀ i, vecDot (exreplGrad (exreplCutoff x₀ i) p)
      ((w p - cw) • matVecMul (a p) (v.grad p)) = ∫ p in exreplAnnulus x₀ i,
      vecDot (exreplGrad (exreplCutoff x₀ i) p) (matVecMul (a p) (g.grad p)) * ((f - g) p - cw) :=
    integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by
      beta_reduce
      rw [vecDot_smul_right, mul_comm, hfgx, hwv]
      rfl)
  have e3 : ∫ p in exreplAnnulus x₀ i, ν * vecNormSq ((f - g).grad p) =
      ∫ p in exreplAnnulus x₀ i, ν * vecNormSq (w.grad p) :=
    integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by
      beta_reduce
      rw [H1Function.sub_grad, hgw]
      rfl)
  rw [hXD]
  simp only [vecDot_add_right]
  rw [integral_add (by simpa only [vecDot_add_right] using T1A) (by simpa only [vecDot_add_right] using T2A), e1, e2]
  refine (abs_add_le _ _).trans (add_le_add hcv ?_)
  rw [← e3]
  exact hcw


/-- `exrepl_cube_term` with a constant skew shift `H` of the cube: the bilinear estimate is for the field
`a - H`, and the flux of `a` differs from that of `a - H` by `∇η · H ∇φ`, which integrates to zero
(`exrepl_skew_flux_zero`). -/
private theorem exrepl_cube_term_skew [NeZero d] {D : Set (Vec d)} (hD : IsOpenBoundedConvexDomain D)
    {x₀ : Vec d} {i : ℤ} (hQ : cube x₀ (i + 2) ⊆ D) {a a' : CoeffField d}
    (ha : IsUniformlyElliptic D a) {ν : ℝ} (hga : ∀ᵐ p ∂volume.restrict (exreplAnnulus x₀ i), a p = a' p)
    {u v : H1Function D} (hu : IsDivFormWeakSolutionOn a D u 0)
    (hv : IsDivFormWeakSolutionOn a' D v 0) (w : H10Function D) (hw : w.toH1Function = u - v)
    {H : Mat d} (hH : matTranspose H = -H) {A : ℝ}
    (hBL : ∀ f g : H1Function (exreplAnnulus x₀ i),
      IsDivFormWeakSolutionOn (fun p ↦ a p - H) (exreplAnnulus x₀ i) f 0 →
      IsDivFormWeakSolutionOn (fun p ↦ a p - H) (exreplAnnulus x₀ i) g 0 →
      ∃ c : ℝ, |∫ p in exreplAnnulus x₀ i, vecDot (exreplGrad (exreplCutoff x₀ i) p)
          (matVecMul (a p - H) (f.grad p)) * (g p - c)| ≤
        A * (√(∫ p in exreplAnnulus x₀ i, ν * vecNormSq (f.grad p)) *
          √(∫ p in exreplAnnulus x₀ i, ν * vecNormSq (g.grad p)))) :
    ∃ cv cw : ℝ, Integrable (fun p ↦ vecDot (exreplGrad (exreplCutoff x₀ i) p)
        ((v p - cv) • matVecMul (a p) (u.grad p) + (w p - cw) • matVecMul (a p) (v.grad p)))
        (volume.restrict D) ∧
      |∫ p in D, vecDot (exreplGrad (exreplCutoff x₀ i) p)
        ((v p - cv) • matVecMul (a p) (u.grad p) + (w p - cw) • matVecMul (a p) (v.grad p))| ≤
      A * (√(∫ p in exreplAnnulus x₀ i, ν * vecNormSq (u.grad p)) *
          √(∫ p in exreplAnnulus x₀ i, ν * vecNormSq (v.grad p))) +
      A * (√(∫ p in exreplAnnulus x₀ i, ν * vecNormSq (v.grad p)) *
          √(∫ p in exreplAnnulus x₀ i, ν * vecNormSq (w.grad p))) := by
  have hfinD : IsFiniteMeasure (volume.restrict D) := hD.isBoundedDomain.isFiniteMeasure_restrict_volume
  have hneg : matTranspose (-H) = -(-H) := (Matrix.transpose_neg H).trans (congrArg Neg.neg hH)
  have haH : IsUniformlyElliptic D (fun p ↦ a p - H) := by
    simpa only [sub_eq_add_neg] using ha.add_constant_skew hneg
  obtain ⟨cv, cw, hI, hB⟩ := exrepl_cube_term hD hQ haH (a' := fun p ↦ a' p - H)
    (hga.mono fun p hp ↦ by rw [hp]) ((localBase_solution_sub_skew hH u).2 hu)
    ((localBase_solution_sub_skew hH v).2 hv) w hw hBL
  have hη : MemLp (exreplGrad (exreplCutoff x₀ i)) ⊤ (volume.restrict D) :=
    exreplGrad_memLp (exreplCutoff_contDiff x₀ i) (exreplCutoff_hasCompactSupport x₀ i) ⊤ _
  have hIa : Integrable (fun p ↦ vecDot (exreplGrad (exreplCutoff x₀ i) p)
      ((v p - cv) • matVecMul (a p) (u.grad p) + (w p - cw) • matVecMul (a p) (v.grad p)))
      (volume.restrict D) := by
    simp only [vecDot_add_right]
    exact (exrepl_integrable_weighted hη (v.memL2.sub (memLp_const cv)) (exrepl_memLp_flux ha u)).add
      (exrepl_integrable_weighted hη (w.memL2.sub (memLp_const cw)) (exrepl_memLp_flux ha v))
  have hpt : ∀ p, vecDot (exreplGrad (exreplCutoff x₀ i) p)
      ((v p - cv) • matVecMul (a p) (u.grad p) + (w p - cw) • matVecMul (a p) (v.grad p)) =
      vecDot (exreplGrad (exreplCutoff x₀ i) p) ((v p - cv) • matVecMul (a p - H) (u.grad p) +
        (w p - cw) • matVecMul (a p - H) (v.grad p)) +
      vecDot (exreplGrad (exreplCutoff x₀ i) p) ((v p - cv) • matVecMul H (u.grad p) +
        (w p - cw) • matVecMul H (v.grad p)) := fun p ↦ by
    rw [← vecDot_add_right]
    congr 1
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, show ∀ (A B : Mat d) (x : Vec d),
      matVecMul (A - B) x = matVecMul A x - matVecMul B x from fun A B x ↦ Matrix.sub_mulVec A B x,
      Pi.sub_apply]
    ring
  have hF : Integrable (fun p ↦ vecDot (exreplGrad (exreplCutoff x₀ i) p)
      ((v p - cv) • matVecMul H (u.grad p) + (w p - cw) • matVecMul H (v.grad p)))
      (volume.restrict D) := (hIa.sub hI).congr (Filter.Eventually.of_forall fun p ↦ by
    simp only [Pi.sub_apply]
    rw [hpt p]
    ring)
  have h0 := exrepl_skew_flux_zero hD hH (exreplCutoff_contDiff x₀ i) (exreplCutoff_hasCompactSupport x₀ i)
    ((tsupport_exreplCutoff_subset x₀ i).trans hQ) u v w hw cv cw
  refine ⟨cv, cw, hIa, ?_⟩
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_add hI hF, h0, add_zero]
  exact hB

/-- Absorption for the multi-cube replacement estimate. If the annular energies `Eu_α, Ew_α` are
bounded by `2 I_α + 2 V_α` and `∑ I_α ≤ I`, the bilinear bound for `I` gives
`I ≤ 9 ∑ A_α² V_α`. -/
theorem exrepl_multi_algebra {ι : Type*} [Fintype ι] {A Eu V Ew Ia : ι → ℝ} {I : ℝ}
    (hA : ∀ α, 1 ≤ A α) (hV : ∀ α, 0 ≤ V α) (hIa : ∀ α, 0 ≤ Ia α)
    (hEu : ∀ α, Eu α ≤ 2 * Ia α + 2 * V α) (hEw : ∀ α, Ew α ≤ 2 * Ia α + 2 * V α)
    (hI : ∑ α, Ia α ≤ I)
    (h : I ≤ ∑ α, (A α * (√(Eu α) * √(V α)) + A α * (√(V α) * √(Ew α)))) :
    I ≤ 9 * ∑ α, A α ^ 2 * V α := by
  have h1 : I ≤ ∑ α, (4 * (A α ^ 2 * V α) + (2 * Ia α + 2 * V α) / 4) :=
    h.trans (Finset.sum_le_sum fun α _ ↦ exrepl_sqrt_absorb (by linarith [hA α]) (hV α)
      (by linarith [hIa α, hV α]) (hEu α) (hEw α))
  have h2 : ∑ α, (4 * (A α ^ 2 * V α) + (2 * Ia α + 2 * V α) / 4) =
      4 * ∑ α, A α ^ 2 * V α + (∑ α, Ia α) / 2 + (∑ α, V α) / 2 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have h3 : ∑ α, V α ≤ ∑ α, A α ^ 2 * V α :=
    Finset.sum_le_sum fun α _ ↦ le_mul_of_one_le_left (hV α) (by nlinarith [hA α])
  linarith

private theorem exrepl_cutoff_sum_eq_of_mem {ι : Type*} [Fintype ι] {x : ι → Vec d} {i : ℤ}
    (hdisj : Pairwise (Function.onFun Disjoint fun α ↦ cube (x α) (i + 2)))
    (c : ι → ℝ) (α : ι) {p : Vec d} (hp : p ∈ cube (x α) (i + 2)) :
    ∑ β, c β * exreplCutoff (x β) i p = c α * exreplCutoff (x α) i p := by
  refine Finset.sum_eq_single α (fun β _ hβ ↦ ?_) (by simp)
  have hzero : exreplCutoff (x β) i p = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦
      Set.disjoint_left.1 (hdisj hβ.symm) hp (tsupport_exreplCutoff_subset _ _ h)
  rw [hzero, mul_zero]

private theorem exrepl_cutoff_sum_eq_zero {ι : Type*} [Fintype ι] {x : ι → Vec d} {i : ℤ}
    {p : Vec d} (hp : ∀ α, p ∉ cube (x α) (i + 2)) :
    ∑ α, exreplCutoff (x α) i p = 0 :=
  Finset.sum_eq_zero fun α _ ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hp α (tsupport_exreplCutoff_subset _ _ h)

private theorem exrepl_cutoff_sum_bounds {ι : Type*} [Fintype ι] {x : ι → Vec d} {i : ℤ}
    (hdisj : Pairwise (Function.onFun Disjoint fun α ↦ cube (x α) (i + 2))) (p : Vec d) :
    0 ≤ (∑ α, exreplCutoff (x α) i p) ∧ (∑ α, exreplCutoff (x α) i p) ≤ 1 := by
  by_cases h : ∃ α, p ∈ cube (x α) (i + 2)
  · obtain ⟨α, hα⟩ := h
    have heq := exrepl_cutoff_sum_eq_of_mem hdisj (fun _ ↦ 1) α hα
    simp only [one_mul] at heq
    rw [heq]
    exact exreplCutoff_mem_Icc (x α) i p
  · rw [exrepl_cutoff_sum_eq_zero (fun α hα ↦ h ⟨α, hα⟩)]
    exact ⟨le_rfl, zero_le_one⟩

/-- The full weighted energy estimate in the proof of Lemma 8.3 (e.ex.replace) for several cubes.
With `η` the sum of the cutoffs, it controls the energy of `u - v` with weight `1 - η` and the energy
of `u` with weight `η` over all of `D` by the annular energies of `v`. -/
theorem exrepl_energy_weighted_multi [NeZero d] {D : Set (Vec d)} (hD : IsOpenBoundedConvexDomain D)
    {ι : Type*} [Fintype ι] {x : ι → Vec d} {i : ℤ} (hQ : ∀ α, cube (x α) (i + 2) ⊆ D)
    (hdisj : Pairwise (Function.onFun Disjoint fun α ↦ cube (x α) (i + 2)))
    {a a' : CoeffField d} (ha : IsUniformlyElliptic D a) {ν : ℝ} (hν : 0 ≤ ν)
    (hsym : ∀ᵐ p ∂volume.restrict D, symmPart (a p) = ν • (1 : Mat d))
    (hag : ∀ᵐ p ∂volume.restrict D, (∀ α, p ∉ cube (x α) i) → a p = a' p)
    {u v : H1Function D} (hu : IsDivFormWeakSolutionOn a D u 0)
    (hv : IsDivFormWeakSolutionOn a' D v 0)
    (hw : ∃ w : H10Function D, w.toH1Function = u - v) {H : ι → Mat d}
    (hH : ∀ α, matTranspose (H α) = -H α) {A : ι → ℝ} (hA : ∀ α, 1 ≤ A α)
    (hBL : ∀ α, ∀ f g : H1Function (exreplAnnulus (x α) i),
      IsDivFormWeakSolutionOn (fun p ↦ a p - H α) (exreplAnnulus (x α) i) f 0 →
      IsDivFormWeakSolutionOn (fun p ↦ a p - H α) (exreplAnnulus (x α) i) g 0 →
      ∃ c : ℝ, |∫ p in exreplAnnulus (x α) i, vecDot (exreplGrad (exreplCutoff (x α) i) p)
          (matVecMul (a p - H α) (f.grad p)) * (g p - c)| ≤
        A α * (√(∫ p in exreplAnnulus (x α) i, ν * vecNormSq (f.grad p)) *
          √(∫ p in exreplAnnulus (x α) i, ν * vecNormSq (g.grad p)))) :
    let η := fun p ↦ ∑ α, exreplCutoff (x α) i p
    let L := fun p ↦ (1 - η p) * (ν * vecNormSq ((u - v).grad p)) + η p * (ν * vecNormSq (u.grad p))
    Integrable L (volume.restrict D) ∧
      (∫ p in D, L p) ≤ 9 * ∑ α, A α ^ 2 * ∫ p in exreplAnnulus (x α) i, ν * vecNormSq (v.grad p) := by
  obtain ⟨w, hw⟩ := hw
  have hfinD : IsFiniteMeasure (volume.restrict D) := hD.isBoundedDomain.isFiniteMeasure_restrict_volume
  have : IsFiniteMeasure (volumeMeasureOn D) := hfinD
  have hgw : ∀ p, w.grad p = (u - v).grad p := fun p ↦ by rw [← hw]
  have hgw2 : ∀ p, w.grad p = u.grad p - v.grad p := fun p ↦ by rw [hw, H1Function.sub_grad]
  have hQU : ∀ α, cube (x α) i ⊆ cube (x α) (i + 2) := fun α ↦
    (cube_subset_ball _ _).trans (exrepl_ball_subset _ _)
  have hAU : ∀ α, exreplAnnulus (x α) i ⊆ cube (x α) (i + 2) := fun α ↦ exreplAnnulus_subset _ _
  have hAD : ∀ α, exreplAnnulus (x α) i ⊆ D := fun α ↦ (hAU α).trans (hQ α)
  have hdisj' : ∀ {α β : ι}, α ≠ β → ∀ {p}, p ∈ cube (x α) (i + 2) → p ∉ cube (x β) (i + 2) :=
    fun hne _ hp hq ↦ Set.disjoint_left.1 (hdisj hne) hp hq
  have hηc : ∀ α, HasCompactSupport (exreplCutoff (x α) i) := fun α ↦ exreplCutoff_hasCompactSupport _ _
  have hηD : ∀ α, tsupport (exreplCutoff (x α) i) ⊆ D := fun α ↦
    (tsupport_exreplCutoff_subset _ _).trans (hQ α)
  -- the combinations `Ψ c = ∑ c_α η_α`
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : (ι → ℝ) → Vec d → ℝ, ∀ c p, Ψ c p = ∑ β, c β * exreplCutoff (x β) i p :=
    ⟨fun c p ↦ ∑ β, c β * exreplCutoff (x β) i p, fun _ _ ↦ rfl⟩
  have hΨf : ∀ c, Ψ c = fun p ↦ ∑ β, c β * exreplCutoff (x β) i p := fun c ↦ funext (hΨ c)
  have hΨsm : ∀ c, ContDiff ℝ (⊤ : ℕ∞) (Ψ c) := fun c ↦ by
    rw [hΨf]
    exact ContDiff.sum fun α _ ↦ contDiff_const.mul (exreplCutoff_contDiff _ _)
  have hΨsupp : ∀ c, HasCompactSupport (Ψ c) ∧ tsupport (Ψ c) ⊆ D := fun c ↦ by
    rw [hΨf]
    exact exrepl_sum_support (g := fun α p ↦ c α * exreplCutoff (x α) i p)
      (fun α ↦ (hηc α).mul_left) (fun α ↦ tsupport_mul_subset_right.trans (hηD α))
  have hΨU : ∀ c α, ∀ p ∈ cube (x α) (i + 2), Ψ c p = c α * exreplCutoff (x α) i p := fun c α p hp ↦ by
    rw [hΨ]
    exact exrepl_cutoff_sum_eq_of_mem hdisj c α hp
  have hΨg : ∀ c p, exreplGrad (Ψ c) p = ∑ α, c α • exreplGrad (exreplCutoff (x α) i) p := fun c p ↦ by
    rw [hΨf]
    exact (exreplGrad_sum (f := fun α y ↦ c α * exreplCutoff (x α) i y)
      (fun α ↦ contDiff_const.mul (exreplCutoff_contDiff _ _)) p).trans
      (Finset.sum_congr rfl fun α _ ↦ exreplGrad_const_mul (exreplCutoff_contDiff _ _) _ _)
  have hΨ01 : ∀ p, 0 ≤ Ψ 1 p ∧ Ψ 1 p ≤ 1 := fun p ↦ by
    rw [hΨ]
    simpa only [Pi.one_apply, one_mul] using exrepl_cutoff_sum_bounds hdisj p
  have hΨ1 : ∀ α, ∀ p ∈ Metric.ball (x α) (5 / 4 * (3 : ℝ) ^ i), Ψ 1 p = 1 := fun α p hp ↦ by
    rw [hΨU 1 α p (exrepl_ball_subset _ _ hp), Pi.one_apply, one_mul, exreplCutoff_eq_one _ _ hp]
  -- the constants of the bilinear estimate, cube by cube
  have hga : ∀ α, ∀ᵐ p ∂volume.restrict (exreplAnnulus (x α) i), a p = a' p := fun α ↦ by
    filter_upwards [ae_restrict_mem (isOpen_exreplAnnulus (x α) i).measurableSet,
      ae_restrict_of_ae_restrict_of_subset (hAD α) hag] with p hp hp2
    refine hp2 fun β hpβ ↦ ?_
    by_cases hβ : β = α
    · subst hβ
      rw [mem_cube_iff_norm_sub_lt] at hpβ
      have := hp.1
      have := zpow_pos (three_pos : (0 : ℝ) < 3) i
      linarith
    · exact hdisj' (Ne.symm hβ) (hAU α hp) (hQU β hpβ) |>.elim
  choose cv cw hI hB using fun α ↦ exrepl_cube_term_skew hD (hQ α) ha (hga α) hu hv w hw (hH α) (hBL α)
  -- the identity
  have hOo : IsOpen (⋃ α, Metric.ball (x α) (5 / 4 * (3 : ℝ) ^ i)) :=
    isOpen_iUnion fun α ↦ Metric.isOpen_ball
  have hηO : ∀ p ∈ ⋃ α, Metric.ball (x α) (5 / 4 * (3 : ℝ) ^ i), Ψ 1 p = 1 := fun p hp ↦ by
    obtain ⟨α, hα⟩ := Set.mem_iUnion.1 hp
    exact hΨ1 α p hα
  have hψO : ∀ p ∈ ⋃ α, Metric.ball (x α) (5 / 4 * (3 : ℝ) ^ i), exreplGrad (Ψ cw) p = 0 := fun p hp ↦ by
    obtain ⟨α, hα⟩ := Set.mem_iUnion.1 hp
    exact exreplGrad_eq_zero_of_const (c := cw α) Metric.isOpen_ball (fun q hq ↦ by
      rw [hΨU cw α q (exrepl_ball_subset _ _ hq), exreplCutoff_eq_one _ _ hq, mul_one]) hα
  have hag' : ∀ᵐ p ∂volume.restrict D,
      p ∉ (⋃ α, Metric.ball (x α) (5 / 4 * (3 : ℝ) ^ i)) → a p = a' p :=
    hag.mono fun p hp hpO ↦ hp fun α hQp ↦ hpO (Set.mem_iUnion.2 ⟨α, cube_subset_ball _ _ hQp⟩)
  obtain ⟨L, hLdef⟩ : ∃ L : Vec d → ℝ, ∀ p, L p =
      (1 - Ψ 1 p) * (ν * vecNormSq (w.grad p)) + Ψ 1 p * (ν * vecNormSq (u.grad p)) :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨hLi, hid⟩ := exrepl_identity_multi hD hOo (hΨsm 1) (hΨsupp 1).1 (hΨsupp 1).2 (hΨsm cv)
    (hΨsupp cv).1 (hΨsupp cv).2 (hΨsm cw) (hΨsupp cw).1 (hΨsupp cw).2 hηO hψO ha hsym hag' hu hv w hw
  have hLi' : Integrable L (volume.restrict D) := by
    rw [show L = _ from funext hLdef]
    exact hLi
  have hid2 : ∫ p in D, L p = -∑ α, ∫ p in D, vecDot (exreplGrad (exreplCutoff (x α) i) p)
      ((v p - cv α) • matVecMul (a p) (u.grad p) + (w p - cw α) • matVecMul (a p) (v.grad p)) := by
    simp only [hLdef]
    rw [hid, ← integral_finsetSum Finset.univ fun α _ ↦ hI α]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    beta_reduce
    rw [hΨg 1 p, hΨg cv p, hΨg cw p]
    simp only [exrepl_vecDot_sum_left, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [Pi.one_apply, one_smul, vecDot_smul_left, vecDot_add_right, vecDot_smul_right,
      sub_eq_add_neg, add_smul, neg_smul, vecDot_neg_right]
  -- the weighted energy on the annuli
  have hLnn : ∀ p, 0 ≤ L p := fun p ↦ by
    rw [hLdef]
    exact add_nonneg (mul_nonneg (sub_nonneg.2 (hΨ01 p).2) (mul_nonneg hν (vecNormSq_nonneg _)))
      (mul_nonneg (hΨ01 p).1 (mul_nonneg hν (vecNormSq_nonneg _)))
  have hnu : ∀ h : H1Function D, Integrable (fun p ↦ ν * vecNormSq (h.grad p)) (volume.restrict D) :=
    fun h ↦ (AnomalousScaling.LocalStability.locMeas_integrable_vecDot h.grad_memVectorL2
      h.grad_memVectorL2).const_mul ν
  have hnuw : Integrable (fun p ↦ ν * vecNormSq (w.grad p)) (volume.restrict D) := hnu w.toH1Function
  have hmono : ∀ S, S ⊆ D → Integrable L (volume.restrict S) := fun S hS ↦
    hLi'.mono_measure (Measure.restrict_mono hS le_rfl)
  -- the energies on the annuli
  have hIsum : ∑ α, ∫ p in exreplAnnulus (x α) i, L p ≤ ∫ p in D, L p := by
    rw [← integral_biUnion_finset Finset.univ (fun α _ ↦ (isOpen_exreplAnnulus (x α) i).measurableSet)
      (fun α _ β _ hne ↦ (hdisj hne).mono (hAU α) (hAU β)) (fun α _ ↦ hmono _ (hAD α))]
    exact setIntegral_mono_set hLi' (Filter.Eventually.of_forall hLnn)
      (Filter.Eventually.of_forall (Set.iUnion₂_subset fun α _ ↦ hAD α))
  have hE : ∀ α, (∫ p in exreplAnnulus (x α) i, ν * vecNormSq (u.grad p)) ≤
        2 * (∫ p in exreplAnnulus (x α) i, L p) +
          2 * (∫ p in exreplAnnulus (x α) i, ν * vecNormSq (v.grad p)) ∧
      (∫ p in exreplAnnulus (x α) i, ν * vecNormSq (w.grad p)) ≤
        2 * (∫ p in exreplAnnulus (x α) i, L p) +
          2 * (∫ p in exreplAnnulus (x α) i, ν * vecNormSq (v.grad p)) := fun α ↦ by
    have hr : Measure.restrict volume (exreplAnnulus (x α) i) ≤ Measure.restrict volume D :=
      Measure.restrict_mono (hAD α) le_rfl
    have hLA := (hmono _ (hAD α))
    have hvA := (hnu v).mono_measure hr
    have hi : Integrable (fun p ↦ 2 * L p + 2 * (ν * vecNormSq (v.grad p)))
        (volume.restrict (exreplAnnulus (x α) i)) := (hLA.const_mul 2).add (hvA.const_mul 2)
    have hpt : ∀ p ∈ exreplAnnulus (x α) i,
        ν * vecNormSq (u.grad p) ≤ 2 * L p + 2 * (ν * vecNormSq (v.grad p)) ∧
        ν * vecNormSq (w.grad p) ≤ 2 * L p + 2 * (ν * vecNormSq (v.grad p)) := fun p hp ↦ by
      have hp' := hAU α hp
      have hb := exrepl_energy_bound hν (hΨ01 p).1 (hΨ01 p).2 (u.grad p) (v.grad p)
      rw [hLdef, hgw2]
      exact hb
    have hsplit : ∫ p in exreplAnnulus (x α) i, (2 * L p + 2 * (ν * vecNormSq (v.grad p))) =
        2 * (∫ p in exreplAnnulus (x α) i, L p) +
          2 * (∫ p in exreplAnnulus (x α) i, ν * vecNormSq (v.grad p)) := by
      rw [integral_add (hLA.const_mul 2) (hvA.const_mul 2), integral_const_mul, integral_const_mul]
    rw [← hsplit]
    exact ⟨setIntegral_mono_on ((hnu u).mono_measure hr) hi (isOpen_exreplAnnulus (x α) i).measurableSet
        fun p hp ↦ (hpt p hp).1,
      setIntegral_mono_on (hnuw.mono_measure hr) hi (isOpen_exreplAnnulus (x α) i).measurableSet
        fun p hp ↦ (hpt p hp).2⟩
  have hIbound : ∫ p in D, L p ≤ ∑ α, (A α * (√(∫ p in exreplAnnulus (x α) i, ν * vecNormSq (u.grad p)) *
          √(∫ p in exreplAnnulus (x α) i, ν * vecNormSq (v.grad p))) +
        A α * (√(∫ p in exreplAnnulus (x α) i, ν * vecNormSq (v.grad p)) *
          √(∫ p in exreplAnnulus (x α) i, ν * vecNormSq (w.grad p)))) := by
    rw [hid2]
    exact (neg_le_abs _).trans ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun α _ ↦ hB α))
  have hfin := exrepl_multi_algebra hA
    (V := fun α ↦ ∫ p in exreplAnnulus (x α) i, ν * vecNormSq (v.grad p))
    (fun α ↦ integral_nonneg fun p ↦ mul_nonneg hν (vecNormSq_nonneg _))
    (Ia := fun α ↦ ∫ p in exreplAnnulus (x α) i, L p) (fun α ↦ integral_nonneg hLnn)
    (fun α ↦ (hE α).1) (fun α ↦ (hE α).2) hIsum hIbound
  have hL : L = (fun p ↦
      (1 - (∑ α, exreplCutoff (x α) i p)) * (ν * vecNormSq ((u - v).grad p)) +
      (∑ α, exreplCutoff (x α) i p) * (ν * vecNormSq (u.grad p))) := by
    funext p
    rw [hLdef, hΨ, hgw]
    simp only [Pi.one_apply, one_mul]
  dsimp only
  rw [← hL]
  exact ⟨hLi', hfin⟩

/-- Lemma 8.3 (e.ex.replace) for `r` cubes with a constant skew matrix `H_α` per cube: if the cubes
`x_α + □_i` carry the bilinear estimate for the field `a - H_α` with constants `A_α ≥ 1` on their annuli,
the enlargements `x_α + □_{i+2} ⊆ D` are pairwise disjoint and `a = a'` outside the cubes, then
`∑_α ∫_{Q_α} ν|∇u|² + ∫_{D ∖ ⋃ U_α} ν|∇(u-v)|² ≤ 9 ∑_α A_α² ∫_{𝒜_α} ν|∇v|²`. -/
theorem exrepl_energy_core_multi [NeZero d] {D : Set (Vec d)} (hD : IsOpenBoundedConvexDomain D)
    {ι : Type*} [Fintype ι] {x : ι → Vec d} {i : ℤ} (hQ : ∀ α, cube (x α) (i + 2) ⊆ D)
    (hdisj : Pairwise (Function.onFun Disjoint fun α ↦ cube (x α) (i + 2)))
    {a a' : CoeffField d} (ha : IsUniformlyElliptic D a) {ν : ℝ} (hν : 0 ≤ ν)
    (hsym : ∀ᵐ p ∂volume.restrict D, symmPart (a p) = ν • (1 : Mat d))
    (hag : ∀ᵐ p ∂volume.restrict D, (∀ α, p ∉ cube (x α) i) → a p = a' p)
    {u v : H1Function D} (hu : IsDivFormWeakSolutionOn a D u 0)
    (hv : IsDivFormWeakSolutionOn a' D v 0)
    (hw : ∃ w : H10Function D, w.toH1Function = u - v) {H : ι → Mat d}
    (hH : ∀ α, matTranspose (H α) = -H α) {A : ι → ℝ} (hA : ∀ α, 1 ≤ A α)
    (hBL : ∀ α, ∀ f g : H1Function (exreplAnnulus (x α) i),
      IsDivFormWeakSolutionOn (fun p ↦ a p - H α) (exreplAnnulus (x α) i) f 0 →
      IsDivFormWeakSolutionOn (fun p ↦ a p - H α) (exreplAnnulus (x α) i) g 0 →
      ∃ c : ℝ, |∫ p in exreplAnnulus (x α) i, vecDot (exreplGrad (exreplCutoff (x α) i) p)
          (matVecMul (a p - H α) (f.grad p)) * (g p - c)| ≤
        A α * (√(∫ p in exreplAnnulus (x α) i, ν * vecNormSq (f.grad p)) *
          √(∫ p in exreplAnnulus (x α) i, ν * vecNormSq (g.grad p)))) :
    Integrable (fun p ↦ ν * vecNormSq (u.grad p)) (volume.restrict D) ∧
    Integrable (fun p ↦ ν * vecNormSq ((u - v).grad p)) (volume.restrict D) ∧
    (∑ α, ∫ p in cube (x α) i, ν * vecNormSq (u.grad p)) +
      (∫ p in D \ ⋃ α, cube (x α) (i + 2), ν * vecNormSq ((u - v).grad p)) ≤
    9 * ∑ α, A α ^ 2 * ∫ p in exreplAnnulus (x α) i, ν * vecNormSq (v.grad p) := by
  let η : Vec d → ℝ := fun p ↦ ∑ α, exreplCutoff (x α) i p
  let L : Vec d → ℝ := fun p ↦
    (1 - η p) * (ν * vecNormSq ((u - v).grad p)) + η p * (ν * vecNormSq (u.grad p))
  obtain ⟨hLi, hfin⟩ := exrepl_energy_weighted_multi hD hQ hdisj ha hν hsym hag hu hv hw hH hA hBL
  change Integrable L (volume.restrict D) at hLi
  change (∫ p in D, L p) ≤ _ at hfin
  have hQU : ∀ α, cube (x α) i ⊆ cube (x α) (i + 2) := fun α ↦
    (cube_subset_ball _ _).trans (exrepl_ball_subset _ _)
  have hQD : ∀ α, cube (x α) i ⊆ D := fun α ↦ (hQU α).trans (hQ α)
  have hQo : ∀ α, IsOpen (cube (x α) i) := fun α ↦ exrepl_isOpen_cube _ _
  have hLnn (p : Vec d) : 0 ≤ L p := by
    have hη : 0 ≤ η p ∧ η p ≤ 1 := exrepl_cutoff_sum_bounds hdisj p
    exact add_nonneg (mul_nonneg (sub_nonneg.2 hη.2) (mul_nonneg hν (vecNormSq_nonneg _)))
      (mul_nonneg hη.1 (mul_nonneg hν (vecNormSq_nonneg _)))
  have hLQ (α : ι) (p : Vec d) (hp : p ∈ cube (x α) i) : L p = ν * vecNormSq (u.grad p) := by
    have hη : η p = 1 := by
      simpa only [one_mul, exreplCutoff_eq_one _ _ (cube_subset_ball _ _ hp)] using
        exrepl_cutoff_sum_eq_of_mem hdisj (fun _ ↦ 1) α (hQU α hp)
    dsimp only [L]
    rw [hη, sub_self, zero_mul, one_mul, zero_add]
  have hL0 (p : Vec d) (hp : ∀ α, p ∉ cube (x α) (i + 2)) :
      L p = ν * vecNormSq ((u - v).grad p) := by
    have hη : η p = 0 := exrepl_cutoff_sum_eq_zero hp
    dsimp only [L]
    rw [hη, sub_zero, one_mul, zero_mul, add_zero]
  have hnu (h : H1Function D) : Integrable (fun p ↦ ν * vecNormSq (h.grad p)) (volume.restrict D) :=
    (AnomalousScaling.LocalStability.locMeas_integrable_vecDot h.grad_memVectorL2
      h.grad_memVectorL2).const_mul ν
  have hmono : ∀ S, S ⊆ D → Integrable L (volume.restrict S) := fun S hS ↦
    hLi.mono_measure (Measure.restrict_mono hS le_rfl)
  have hLHS : (∑ α, ∫ p in cube (x α) i, ν * vecNormSq (u.grad p)) +
      (∫ p in D \ ⋃ α, cube (x α) (i + 2), ν * vecNormSq ((u - v).grad p)) ≤ ∫ p in D, L p := by
    have hS1 : ∑ α, ∫ p in cube (x α) i, ν * vecNormSq (u.grad p) =
        ∫ p in ⋃ α ∈ (Finset.univ : Finset ι), cube (x α) i, L p := by
      rw [integral_biUnion_finset Finset.univ (fun α _ ↦ (hQo α).measurableSet)
        (fun α _ β _ hne ↦ (hdisj hne).mono (hQU α) (hQU β)) (fun α _ ↦ hmono _ (hQD α))]
      exact Finset.sum_congr rfl fun α _ ↦
        setIntegral_congr_fun (hQo α).measurableSet fun p hp ↦ (hLQ α p hp).symm
    have hm2 : MeasurableSet (D \ ⋃ α, cube (x α) (i + 2)) :=
      hD.isOpen.measurableSet.diff (isOpen_iUnion fun α ↦ exrepl_isOpen_cube (x α) (i + 2)).measurableSet
    have hS2 : ∫ p in D \ ⋃ α, cube (x α) (i + 2), ν * vecNormSq ((u - v).grad p) =
        ∫ p in D \ ⋃ α, cube (x α) (i + 2), L p :=
      setIntegral_congr_fun hm2 fun p hp ↦ by
        exact (hL0 p fun α hα ↦ hp.2 (Set.mem_iUnion.2 ⟨α, hα⟩)).symm
    rw [hS1, hS2, ← setIntegral_union ?_ hm2 (hmono _ ?_) (hmono _ Set.sdiff_subset)]
    · refine setIntegral_mono_set hLi (Filter.Eventually.of_forall hLnn)
        (Filter.Eventually.of_forall (Set.union_subset ?_ Set.sdiff_subset))
      exact Set.iUnion₂_subset fun α _ ↦ hQD α
    · refine Set.disjoint_left.2 fun p hp1 hp2 ↦ ?_
      obtain ⟨α, -, hα⟩ := Set.mem_iUnion₂.1 hp1
      exact hp2.2 (Set.mem_iUnion.2 ⟨α, hQU α hα⟩)
    · exact Set.iUnion₂_subset fun α _ ↦ hQD α
  exact ⟨hnu u, hnu (u - v), hLHS.trans hfin⟩

end IntermittentField
