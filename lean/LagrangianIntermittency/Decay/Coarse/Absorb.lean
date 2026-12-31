module

public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Prelim.Shared.SineH2
public import AnomalousScaling.Model.Core.Cubes
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import AnomalousScaling.Prelim.Defs.Error
import AnomalousScaling.Prelim.Compare.FaceGeometry
import LagrangianIntermittency.Decay.Coarse.Dual
import LagrangianIntermittency.Decay.Coarse.Cell
import LagrangianIntermittency.Decay.Coarse.Cells
import LagrangianIntermittency.Decay.Coarse.Split

/-!
# Intermediate frequencies: the deterministic absorption (Proposition 4.8, Step 4)

`sections/12-decay.tex:40-61`. `U` is a cube of scale `l`, split into cells of scale `k`, and
`w₁ + i w₂` solves `iμ w − ∇·a∇w = f` in `U` with zero boundary values. Test with the solution of
the dual problem `iμφ − σΔφ = w`, split `a − σ` on each cell into the centered coefficient
`a − c_y` and the drift `h − c_y`, and absorb for `|μ| 3^{2k}/σ ∈ [δ/18, δ]`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open scoped ENNReal

namespace LagrangianIntermittency.Decay

/-- **Intermediate frequencies, deterministic part** (12:40-61, the inequality after
"Absorption"). Cells `V_y` of scale `k` in the cube `U` of scale `l`; `a - c_y` is the centred
coefficient on `V_y`, with error `ℰ ≤ Θ`, and the drift `h - c_y` is of size `σ D_y`. For
`|μ| 3^{2k}/σ ∈ [δ/18, δ]`, only the cells with `D_y > ε` survive in the right side. -/
theorem lldec2_mid_det (d : ℕ) [NeZero d] (Θ : ℝ) (hΘ : 0 ≤ Θ) :
    ∃ δ ε C : ℝ, 0 < δ ∧ 0 < ε ∧ 0 < C ∧
      ∀ (x : Vec d) (k l : ℤ), k ≤ l → ∀ a : CoeffField d, IsUniformlyElliptic (cube x l) a →
      ∀ h : Vec d → Mat d, (∀ i j, ContDiff ℝ 1 fun z ↦ h z i j) →
        (∀ z, matTranspose (h z) = -h z) →
      ∀ c : (Fin d → ℤ) → Mat d, (∀ y, matTranspose (c y) = -c y) →
      ∀ σ μ : ℝ, 0 < σ → δ / 18 ≤ |μ| * ((3 : ℝ) ^ k) ^ 2 / σ →
        |μ| * ((3 : ℝ) ^ k) ^ 2 / σ ≤ δ →
      ∀ (D : (Fin d → ℤ) → ℝ) (I : Finset (Fin d → ℤ)),
        (I : Set (Fin d → ℤ)) = cellIndex d k l →
        (∀ y ∈ I, 0 ≤ D y ∧ D y ≤ Θ ∧
          homogErrorS (1 / 8) 1 (x + (3 : ℝ) ^ k • fun i ↦ (y i : ℝ)) k
            (fun z ↦ a z - c y) σ ≤ Θ) →
        (∀ y ∈ I, ∀ z ∈ cube (x + (3 : ℝ) ^ k • fun i ↦ (y i : ℝ)) k, ∀ i j,
          |h z i j - c y i j| ≤ σ * D y) →
        (∀ y ∈ I, ∀ z ∈ cube (x + (3 : ℝ) ^ k • fun i ↦ (y i : ℝ)) k, ∀ i j m,
          |fderiv ℝ (fun z ↦ h z i j) z (basisVec m)| ≤ (3 : ℝ) ^ (-k) * (σ * D y)) →
      ∀ f₁ f₂ : Vec d → ℝ, MemScalarL2 (cube x l) f₁ → MemScalarL2 (cube x l) f₂ →
      ∀ w₁ w₂ : H10Function (cube x l),
        (∀ v : H10Function (cube x l),
          ∫ z in cube x l, vecDot (matVecMul (a z) (w₁.toH1Function.grad z))
              (v.toH1Function.grad z) =
            ∫ z in cube x l, (f₁ z + μ * w₂.toH1Function.toFun z) * v.toH1Function.toFun z) →
        (∀ v : H10Function (cube x l),
          ∫ z in cube x l, vecDot (matVecMul (a z) (w₂.toH1Function.grad z))
              (v.toH1Function.grad z) =
            ∫ z in cube x l, (f₂ z - μ * w₁.toH1Function.toFun z) * v.toH1Function.toFun z) →
        (∫ z in cube x l, w₁.toH1Function.toFun z ^ 2) +
            ∫ z in cube x l, w₂.toH1Function.toFun z ^ 2 ≤
          C * ((μ ^ 2)⁻¹ * ((∫ z in cube x l, f₁ z ^ 2) + ∫ z in cube x l, f₂ z ^ 2) +
            |μ|⁻¹ * ((∫ z in cube x l, vecDot (w₁.toH1Function.grad z)
                (matVecMul (a z) (w₁.toH1Function.grad z))) +
              ∫ z in cube x l, vecDot (w₂.toH1Function.grad z)
                (matVecMul (a z) (w₂.toH1Function.grad z))) +
            ∑ y ∈ I with ε < D y,
              ((∫ z in cube (x + (3 : ℝ) ^ k • fun i ↦ (y i : ℝ)) k,
                  w₁.toH1Function.toFun z ^ 2) +
                ∫ z in cube (x + (3 : ℝ) ^ k • fun i ↦ (y i : ℝ)) k,
                  w₂.toH1Function.toFun z ^ 2)) := by
  obtain ⟨C₀, hC₀, hcell⟩ := lldec2_cell d
  set A := C₀ * (1 + Θ) ^ 3 + 1 with hA
  have hA1 : 1 ≤ A := le_add_of_nonneg_left (by positivity)
  have hA0 : 0 < A := one_pos.trans_le hA1
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have hd3 : (0 : ℝ) < (d : ℝ) ^ 3 := pow_pos (one_pos.trans_le hd1) 3
  set δ := (256 * A ^ 2)⁻¹ with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith only [hA1])
  set ε := Real.sqrt (δ / (72 * (d : ℝ) ^ 3)) with hε
  have hε0 : 0 < ε := Real.sqrt_pos.2 (by positivity)
  have hε2 : ε ^ 2 = δ / (72 * (d : ℝ) ^ 3) := Real.sq_sqrt (by positivity)
  set C := 8 * (2 + 32 * A ^ 2 + 18 * (d : ℝ) ^ 3 * Θ ^ 2 / δ) with hC
  refine ⟨δ, ε, C, hδ0, hε0, by positivity, ?_⟩
  intro x k l hk a ha h hh hskew c hc σ μ hσ hlow hup D I hI hD hMb hDb f₁ f₂ hf₁ hf₂ w₁ w₂
    he₁ he₂
  have hμ : μ ≠ 0 := by
    rintro rfl
    rw [abs_zero, zero_mul, zero_div] at hlow
    linarith
  have hμ0 : 0 < |μ| := abs_pos.2 hμ
  have hμ2 : |μ| ^ 2 = μ ^ 2 := sq_abs μ
  set τ := (3 : ℝ) ^ k with hτ
  have hτ0 : 0 < τ := zpow_pos three_pos _
  have hU : IsOpenBoundedConvexDomain (cube x l) := (compare_cube_domain x l).1
  set u₁ := w₁.toH1Function with hu₁
  set u₂ := w₂.toH1Function with hu₂
  have hu1 : MemLp u₁.toFun 2 (volume.restrict (cube x l)) := u₁.memL2
  have hu2 : MemLp u₂.toFun 2 (volume.restrict (cube x l)) := u₂.memL2
  have h1L : MemLp f₁ 2 (volume.restrict (cube x l)) := hf₁
  have h2L : MemLp f₂ 2 (volume.restrict (cube x l)) := hf₂
  obtain ⟨P, Q, HP, HQ, hP, hQ, hgrad, hval, hhess⟩ := lldec2_dual x l hσ hμ hu1 hu2
  have hF1 : MemLp (fun z ↦ f₁ z + μ * u₂.toFun z) 2 (volume.restrict (cube x l)) :=
    h1L.add (hu2.const_mul μ)
  have hF2 : MemLp (fun z ↦ f₂ z - μ * u₁.toFun z) 2 (volume.restrict (cube x l)) :=
    h2L.sub (hu1.const_mul μ)
  have ht : 0 < |μ| * σ / (16 * A) := by positivity
  have hs : 0 < |μ| * σ / 4 := by positivity
  have hpair₁ := lldec2_pair d hC₀ hcell hΘ hk ha hh hskew hc hσ I hI hD hMb hDb w₁ P HP hF1 he₁
    ht hs
  have hpair₂ := lldec2_pair d hC₀ hcell hΘ hk ha hh hskew hc hσ I hI hD hMb hDb w₂ Q HQ hF2 he₂
    ht hs
  rw [← hτ, ← hu₁] at hpair₁
  rw [← hτ, ← hu₂] at hpair₂
  have hPL : MemLp P.toH1Function.toFun 2 (volume.restrict (cube x l)) := P.toH1Function.memL2
  have hQL : MemLp Q.toH1Function.toFun 2 (volume.restrict (cube x l)) := Q.toH1Function.memL2
  -- the dual identity
  have iform {w p : H1Function (cube x l)} : Integrable
      (fun z ↦ vecDot (matVecMul (a z) (w.grad z)) (p.grad z)) (volume.restrict (cube x l)) :=
    lldec2_integrable_form ha.1 w.grad_memL2 p.grad_memL2
  have idot {w p : H1Function (cube x l)} :
      Integrable (fun z ↦ vecDot (w.grad z) (p.grad z)) (volume.restrict (cube x l)) :=
    integrable_finsetSum _ fun i _ ↦
      MemLp.integrable_mul (p := 2) (q := 2) (w.grad_memL2 i) (p.grad_memL2 i)
  have hI₁ : ∫ z in cube x l, vecDot (matVecMul (a z) (u₁.grad z) - σ • u₁.grad z) (P.toH1Function.grad z) =
      (∫ z in cube x l, vecDot (matVecMul (a z) (u₁.grad z)) (P.toH1Function.grad z)) -
        σ * ∫ z in cube x l, vecDot (P.toH1Function.grad z) (u₁.grad z) := by
    rw [← integral_const_mul, ← integral_sub iform (idot.const_mul σ)]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp only [vecDot, Finset.mul_sum, ← Finset.sum_sub_distrib, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hI₂ : ∫ z in cube x l, vecDot (matVecMul (a z) (u₂.grad z) - σ • u₂.grad z) (Q.toH1Function.grad z) =
      (∫ z in cube x l, vecDot (matVecMul (a z) (u₂.grad z)) (Q.toH1Function.grad z)) -
        σ * ∫ z in cube x l, vecDot (Q.toH1Function.grad z) (u₂.grad z) := by
    rw [← integral_const_mul, ← integral_sub iform (idot.const_mul σ)]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp only [vecDot, Finset.mul_sum, ← Finset.sum_sub_distrib, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hmul {f g : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict (cube x l)))
      (hg : MemLp g 2 (volume.restrict (cube x l))) :
      Integrable (fun z ↦ f z * g z) (volume.restrict (cube x l)) := hf.integrable_mul hg
  have hlin {f g e : Vec d → ℝ} (m : ℝ) (hf : MemLp f 2 (volume.restrict (cube x l)))
      (hg : MemLp g 2 (volume.restrict (cube x l))) (he : MemLp e 2 (volume.restrict (cube x l))) :
      ∫ z in cube x l, (f z + m * g z) * e z =
        (∫ z in cube x l, f z * e z) + m * ∫ z in cube x l, g z * e z := by
    rw [← integral_const_mul, ← integral_add (hmul hf he) ((hmul hg he).const_mul m)]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)
  have e1 := hP w₁
  have e2 := hQ w₂
  have e3 := he₁ P
  have e4 := he₂ Q
  simp only [← hu₁, ← hu₂] at e1 e2 e3 e4
  have e1' : σ * ∫ z in cube x l, vecDot (P.toH1Function.grad z) (u₁.grad z) =
      (∫ z in cube x l, u₁.toFun z ^ 2) + μ * ∫ z in cube x l, Q.toH1Function.toFun z * u₁.toFun z := by
    rw [e1, hlin μ hu1 hQL hu1]
    simp only [sq]
  have e2' : σ * ∫ z in cube x l, vecDot (Q.toH1Function.grad z) (u₂.grad z) =
      -(∫ z in cube x l, u₂.toFun z ^ 2) - μ * ∫ z in cube x l, P.toH1Function.toFun z * u₂.toFun z := by
    have e : ∫ z in cube x l, (-u₂.toFun z - μ * P.toH1Function.toFun z) * u₂.toFun z =
        ∫ z in cube x l, (-u₂.toFun z + (-μ) * P.toH1Function.toFun z) * u₂.toFun z :=
      integral_congr_ae (ae_of_all _ fun z ↦ by ring)
    have e' : ∫ z in cube x l, -u₂.toFun z * u₂.toFun z = -∫ z in cube x l, u₂.toFun z ^ 2 := by
      rw [← integral_neg]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)
    rw [e2, e, hlin (f := fun z ↦ -u₂.toFun z) (-μ) hu2.neg hPL hu2, e']
    ring
  have e3' : ∫ z in cube x l, vecDot (matVecMul (a z) (u₁.grad z)) (P.toH1Function.grad z) =
      (∫ z in cube x l, f₁ z * P.toH1Function.toFun z) + μ * ∫ z in cube x l, P.toH1Function.toFun z * u₂.toFun z := by
    rw [e3, hlin μ h1L hu2 hPL]
    simp only [mul_comm (P.toH1Function.toFun _)]
  have e4' : ∫ z in cube x l, vecDot (matVecMul (a z) (u₂.grad z)) (Q.toH1Function.grad z) =
      (∫ z in cube x l, f₂ z * Q.toH1Function.toFun z) - μ * ∫ z in cube x l, Q.toH1Function.toFun z * u₁.toFun z := by
    have e : ∫ z in cube x l, (f₂ z - μ * u₁.toFun z) * Q.toH1Function.toFun z =
        ∫ z in cube x l, (f₂ z + (-μ) * u₁.toFun z) * Q.toH1Function.toFun z :=
      integral_congr_ae (ae_of_all _ fun z ↦ by ring)
    rw [e4, e, hlin (-μ) h2L hu1 hQL]
    simp only [mul_comm (Q.toH1Function.toFun _)]
    ring
  set R₁ := ∫ z in cube x l, u₁.toFun z ^ 2 with hR₁
  set R₂ := ∫ z in cube x l, u₂.toFun z ^ 2 with hR₂
  set I₁ := ∫ z in cube x l, vecDot (matVecMul (a z) (u₁.grad z) - σ • u₁.grad z) (P.toH1Function.grad z)
    with hI1
  set I₂ := ∫ z in cube x l, vecDot (matVecMul (a z) (u₂.grad z) - σ • u₂.grad z) (Q.toH1Function.grad z)
    with hI2
  set J := (∫ z in cube x l, f₁ z * P.toH1Function.toFun z) - ∫ z in cube x l, f₂ z * Q.toH1Function.toFun z with hJ
  have hid : R₁ + R₂ = J + I₂ - I₁ := by
    rw [hI₁, hI₂, e1', e2', e3', e4', hJ]
    ring
  -- the bounds
  set Fn := (∫ z in cube x l, f₁ z ^ 2) + ∫ z in cube x l, f₂ z ^ 2 with hFn
  set En := (∫ z in cube x l, vecDot (u₁.grad z) (matVecMul (a z) (u₁.grad z))) +
    ∫ z in cube x l, vecDot (u₂.grad z) (matVecMul (a z) (u₂.grad z)) with hEn
  set G := (∫ z in cube x l, vecNormSq (P.toH1Function.grad z)) + ∫ z in cube x l, vecNormSq (Q.toH1Function.grad z)
    with hG
  set Hs := (∫ z in cube x l, ∑ i, ∑ j, HP.hess i j z ^ 2) +
    ∫ z in cube x l, ∑ i, ∑ j, HQ.hess i j z ^ 2 with hHs
  have hFn0 : 0 ≤ Fn := add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _)
  have hEn0 : 0 ≤ En := by
    obtain ⟨-, lam, hlam, hco⟩ := ha
    have h (w : H1Function (cube x l)) :
        0 ≤ ∫ z in cube x l, vecDot (w.grad z) (matVecMul (a z) (w.grad z)) := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hco] with z hz
      exact (mul_nonneg hlam.le (vecNormSq_nonneg _)).trans (hz _)
    exact add_nonneg (h u₁) (h u₂)
  have hR0 : 0 ≤ R₁ + R₂ := add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _)
  have hHs' : σ ^ 2 * Hs ≤ R₁ + R₂ := by
    refine le_of_eq_of_le ?_ hhess
    have h {p : H1Function (cube x l)} (H : HasWeakHessianOn (cube x l) p) :
        ∫ z in cube x l, ∑ i, ∑ j, H.hess i j z ^ 2 =
          ∑ i, ∑ j, ‖H.hessCoordToScalarL2 i j‖ ^ 2 := by
      have hi (i j : Fin d) : Integrable (fun z ↦ H.hess i j z ^ 2) (volume.restrict (cube x l)) :=
        (show MemLp (H.hess i j) 2 (volume.restrict (cube x l)) from H.hess_memL2 i j).integrable_sq
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi i j]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ hi i j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Homogenization.coeFn_toScalarL2 (H.hess_memL2 i j)] with z hz
      rw [show H.hessCoordToScalarL2 i j z = H.hess i j z from hz, real_inner_eq_re_inner]
      simp [sq]
    rw [hHs, h HP, h HQ]
  have hJb : |J| ≤ (R₁ + R₂) / 8 + 2 * Fn / μ ^ 2 := by
    have h {f p : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict (cube x l)))
        (hp : MemLp p 2 (volume.restrict (cube x l))) :
        |∫ z in cube x l, f z * p z| ≤ μ ^ 2 / 8 * (∫ z in cube x l, p z ^ 2) +
          2 / μ ^ 2 * ∫ z in cube x l, f z ^ 2 := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hp.integrable_sq.const_mul _) (hf.integrable_sq.const_mul _),
        ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le
        ((hp.integrable_sq.const_mul _).add (hf.integrable_sq.const_mul _))
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_le]
      have e1 : μ ^ 2 / 8 * p z ^ 2 + 2 / μ ^ 2 * f z ^ 2 - f z * p z =
          (μ ^ 2 * p z - 4 * f z) ^ 2 / (8 * μ ^ 2) + f z * p z * 0 := by
        field_simp
        ring
      have e2 : μ ^ 2 / 8 * p z ^ 2 + 2 / μ ^ 2 * f z ^ 2 + f z * p z =
          (μ ^ 2 * p z + 4 * f z) ^ 2 / (8 * μ ^ 2) := by
        field_simp
        ring
      have p1 : 0 ≤ (μ ^ 2 * p z - 4 * f z) ^ 2 / (8 * μ ^ 2) := by positivity
      have p2 : 0 ≤ (μ ^ 2 * p z + 4 * f z) ^ 2 / (8 * μ ^ 2) := by positivity
      constructor <;> linarith
    have hv : (∫ z in cube x l, P.toH1Function.toFun z ^ 2) + ∫ z in cube x l, Q.toH1Function.toFun z ^ 2 ≤
        (R₁ + R₂) / μ ^ 2 := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact hval
    have hv' := mul_le_mul_of_nonneg_left hv (show 0 ≤ μ ^ 2 / 8 by positivity)
    have e : μ ^ 2 / 8 * ((R₁ + R₂) / μ ^ 2) = (R₁ + R₂) / 8 := by field_simp
    have e' : 2 * Fn / μ ^ 2 = 2 / μ ^ 2 * Fn := by ring
    rw [e'] at *
    refine (abs_sub _ _).trans ((add_le_add (h h1L hPL) (h h2L hQL)).trans ?_)
    rw [hFn]
    linarith
  have hFF : (∫ z in cube x l, (f₁ z + μ * u₂.toFun z) ^ 2) +
      ∫ z in cube x l, (f₂ z - μ * u₁.toFun z) ^ 2 ≤ 2 * Fn + 2 * μ ^ 2 * (R₁ + R₂) := by
    have h1 : ∫ z in cube x l, (f₁ z + μ * u₂.toFun z) ^ 2 ≤
        2 * (∫ z in cube x l, f₁ z ^ 2) + 2 * μ ^ 2 * R₂ := by
      rw [hR₂, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (h1L.integrable_sq.const_mul _) (hu2.integrable_sq.const_mul _)]
      refine integral_mono hF1.integrable_sq
        ((h1L.integrable_sq.const_mul _).add (hu2.integrable_sq.const_mul _)) fun z ↦ ?_
      exact add_sq_le.trans_eq (by ring)
    have h2 : ∫ z in cube x l, (f₂ z - μ * u₁.toFun z) ^ 2 ≤
        2 * (∫ z in cube x l, f₂ z ^ 2) + 2 * μ ^ 2 * R₁ := by
      rw [hR₁, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (h2L.integrable_sq.const_mul _) (hu1.integrable_sq.const_mul _)]
      refine integral_mono hF2.integrable_sq
        ((h2L.integrable_sq.const_mul _).add (hu1.integrable_sq.const_mul _)) fun z ↦ ?_
      change (f₂ z - μ * u₁.toFun z) ^ 2 ≤ 2 * f₂ z ^ 2 + 2 * μ ^ 2 * u₁.toFun z ^ 2
      nlinarith only [sq_nonneg (f₂ z + μ * u₁.toFun z)]
    rw [hFn]
    linarith
  -- the drift terms
  set Bad := ∑ y ∈ I with ε < D y,
    ((∫ z in cube (x + τ • fun i ↦ (y i : ℝ)) k, u₁.toFun z ^ 2) +
      ∫ z in cube (x + τ • fun i ↦ (y i : ℝ)) k, u₂.toFun z ^ 2) with hBad
  set S₁ := ∑ y ∈ I, D y ^ 2 * ∫ z in cube (x + τ • fun i ↦ (y i : ℝ)) k, u₁.toFun z ^ 2 with hS₁
  set S₂ := ∑ y ∈ I, D y ^ 2 * ∫ z in cube (x + τ • fun i ↦ (y i : ℝ)) k, u₂.toFun z ^ 2 with hS₂
  have hn (y : Fin d → ℤ) (w : Vec d → ℝ) :
      0 ≤ ∫ z in cube (x + τ • fun i ↦ (y i : ℝ)) k, w z ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hBad0 : 0 ≤ Bad := Finset.sum_nonneg fun y _ ↦ add_nonneg (hn y _) (hn y _)
  have hS0 : 0 ≤ S₁ + S₂ := add_nonneg
    (Finset.sum_nonneg fun y _ ↦ mul_nonneg (sq_nonneg _) (hn y _))
    (Finset.sum_nonneg fun y _ ↦ mul_nonneg (sq_nonneg _) (hn y _))
  have hS : S₁ + S₂ ≤ ε ^ 2 * (R₁ + R₂) + Θ ^ 2 * Bad := by
    have hsum : ∑ y ∈ I, ((∫ z in cube (x + τ • fun i ↦ (y i : ℝ)) k, u₁.toFun z ^ 2) +
        ∫ z in cube (x + τ • fun i ↦ (y i : ℝ)) k, u₂.toFun z ^ 2) = R₁ + R₂ := by
      rw [Finset.sum_add_distrib, hR₁, hR₂,
        lldec2_integral_cells hk x I hI hu1.integrable_sq,
        lldec2_integral_cells hk x I hI hu2.integrable_sq]
    rw [← hsum, hBad, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, hS₁, hS₂,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y hy ↦ ?_
    rw [← mul_add]
    have hW := add_nonneg (hn y u₁.toFun) (hn y u₂.toFun)
    obtain ⟨hD0, hDΘ, -⟩ := hD y hy
    split_ifs with hbad
    · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD0 hDΘ 2) hW).trans
        (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) hW))
    · rw [mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD0 (not_lt.1 hbad) 2) hW
  -- absorption
  set m := |μ| * τ ^ 2 / σ with hm
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hlow
  have hdr : (d : ℝ) ^ 3 * σ ^ 2 / (4 * (|μ| * σ / 4) * τ ^ 2) * (S₁ + S₂) ≤
      (R₁ + R₂) / 4 + 18 * (d : ℝ) ^ 3 * Θ ^ 2 / δ * Bad := by
    have e : (d : ℝ) ^ 3 * σ ^ 2 / (4 * (|μ| * σ / 4) * τ ^ 2) = (d : ℝ) ^ 3 / m := by
      rw [hm]
      field_simp
    have h1 : (d : ℝ) ^ 3 / m ≤ 18 * (d : ℝ) ^ 3 / δ := by
      rw [div_le_div_iff₀ hm0 hδ0]
      have h := mul_le_mul_of_nonneg_left hlow (show 0 ≤ 18 * (d : ℝ) ^ 3 by positivity)
      linear_combination h
    rw [e]
    refine (mul_le_mul h1 hS hS0 (by positivity)).trans_eq ?_
    rw [hε2]
    field_simp
    ring
  have hcellb : C₀ * (1 + Θ) ^ 3 * (|μ| * σ / (16 * A) * (G + τ ^ 2 * Hs) +
        (σ * En + τ ^ 2 * (2 * Fn + 2 * μ ^ 2 * (R₁ + R₂))) / (|μ| * σ / (16 * A))) ≤
      (R₁ + R₂) / 4 + 16 * A ^ 2 * (|μ|⁻¹ * En) + 32 * A ^ 2 * ((μ ^ 2)⁻¹ * Fn) := by
    have hHs0 : 0 ≤ Hs := by
      have h {p : H1Function (cube x l)} (H : HasWeakHessianOn (cube x l) p) :
          0 ≤ ∫ z in cube x l, ∑ i, ∑ j, H.hess i j z ^ 2 := integral_nonneg fun _ ↦
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      exact add_nonneg (h HP) (h HQ)
    have hG0 : 0 ≤ G := add_nonneg (integral_nonneg fun _ ↦ vecNormSq_nonneg _)
      (integral_nonneg fun _ ↦ vecNormSq_nonneg _)
    have hGR : |μ| * σ * G ≤ R₁ + R₂ := hgrad
    have hmδ : m ≤ δ := hup
    have h1 : |μ| * σ * (τ ^ 2 * Hs) ≤ R₁ + R₂ := by
      have e : |μ| * σ * (τ ^ 2 * Hs) = m * (σ ^ 2 * Hs) := by
        rw [hm]
        field_simp
      rw [e]
      exact (mul_le_mul (hmδ.trans hδ1) hHs' (mul_nonneg (sq_nonneg _) hHs0)
        zero_le_one).trans_eq (one_mul _)
    have h2 : |μ| * σ / (16 * A) * (G + τ ^ 2 * Hs) ≤ (R₁ + R₂) / (8 * A) := by
      have e : |μ| * σ / (16 * A) * (G + τ ^ 2 * Hs) =
          (|μ| * σ * G + |μ| * σ * (τ ^ 2 * Hs)) / (16 * A) := by ring
      have e' : (R₁ + R₂) / (8 * A) = (2 * (R₁ + R₂)) / (16 * A) := by
        field_simp
        ring
      rw [e, e']
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h3 : (σ * En + τ ^ 2 * (2 * Fn + 2 * μ ^ 2 * (R₁ + R₂))) / (|μ| * σ / (16 * A)) =
        16 * A * (|μ|⁻¹ * En) + 32 * A * (m * ((μ ^ 2)⁻¹ * Fn)) +
          32 * A * (m * (R₁ + R₂)) := by
      rw [hm, ← hμ2]
      field_simp
      ring
    have hX : 0 ≤ (μ ^ 2)⁻¹ * Fn := mul_nonneg (inv_nonneg.2 (sq_nonneg _)) hFn0
    have h4 : 32 * A * (m * ((μ ^ 2)⁻¹ * Fn)) ≤ 32 * A * ((μ ^ 2)⁻¹ * Fn) :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hX (hmδ.trans hδ1)) (by positivity)
    have h5 : 32 * A * (m * (R₁ + R₂)) ≤ (R₁ + R₂) / (8 * A) := by
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmδ hR0)
        (by positivity)).trans_eq ?_
      rw [hδ]
      field_simp
      ring
    have h6 : C₀ * (1 + Θ) ^ 3 ≤ A := le_add_of_nonneg_right zero_le_one
    have h7 : 0 ≤ |μ| * σ / (16 * A) * (G + τ ^ 2 * Hs) +
        (σ * En + τ ^ 2 * (2 * Fn + 2 * μ ^ 2 * (R₁ + R₂))) / (|μ| * σ / (16 * A)) := by
      have := mul_nonneg hσ.le hEn0
      positivity
    refine (mul_le_mul_of_nonneg_right h6 h7).trans ?_
    rw [h3]
    refine (mul_le_mul_of_nonneg_left (add_le_add h2 (add_le_add (add_le_add le_rfl h4) h5))
      hA0.le).trans_eq ?_
    field_simp
    ring
  have hsum : |I₁| + |I₂| ≤ C₀ * (1 + Θ) ^ 3 * (|μ| * σ / (16 * A) * (G + τ ^ 2 * Hs) +
        (σ * En + τ ^ 2 * (2 * Fn + 2 * μ ^ 2 * (R₁ + R₂))) / (|μ| * σ / (16 * A))) +
      (|μ| * σ / 4 * G +
        (d : ℝ) ^ 3 * σ ^ 2 / (4 * (|μ| * σ / 4) * τ ^ 2) * (S₁ + S₂)) := by
    refine (add_le_add hpair₁ hpair₂).trans ?_
    refine le_of_eq_of_le ?_ (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (div_le_div_of_nonneg_right (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hFF (sq_nonneg τ))) ht.le))
      (show 0 ≤ C₀ * (1 + Θ) ^ 3 by positivity)) le_rfl)
    rw [hG, hHs, hEn]
    ring
  have hgr4 : |μ| * σ / 4 * G ≤ (R₁ + R₂) / 4 := by
    have h : |μ| * σ * G ≤ R₁ + R₂ := hgrad
    linear_combination h / 4
  have htot : R₁ + R₂ ≤ J + |I₁| + |I₂| := by
    rw [hid]
    linarith [neg_le_abs I₁, le_abs_self I₂]
  have hfin : R₁ + R₂ ≤ 8 * ((2 + 32 * A ^ 2) * ((μ ^ 2)⁻¹ * Fn) +
      16 * A ^ 2 * (|μ|⁻¹ * En) + 18 * (d : ℝ) ^ 3 * Θ ^ 2 / δ * Bad) := by
    have e : 2 * Fn / μ ^ 2 = 2 * ((μ ^ 2)⁻¹ * Fn) := by ring
    linarith [le_abs_self J]
  refine hfin.trans ?_
  have hX : 0 ≤ (μ ^ 2)⁻¹ * Fn := mul_nonneg (inv_nonneg.2 (sq_nonneg _)) hFn0
  have hY : 0 ≤ |μ|⁻¹ * En := mul_nonneg (inv_nonneg.2 (abs_nonneg _)) hEn0
  have hZ : 0 ≤ 18 * (d : ℝ) ^ 3 * Θ ^ 2 / δ := by positivity
  have h1 : (2 + 32 * A ^ 2) ≤ 2 + 32 * A ^ 2 + 18 * (d : ℝ) ^ 3 * Θ ^ 2 / δ :=
    le_add_of_nonneg_right hZ
  have h2 : 16 * A ^ 2 ≤ 2 + 32 * A ^ 2 + 18 * (d : ℝ) ^ 3 * Θ ^ 2 / δ := by
    linarith [sq_nonneg A]
  have h3 : 18 * (d : ℝ) ^ 3 * Θ ^ 2 / δ ≤ 2 + 32 * A ^ 2 + 18 * (d : ℝ) ^ 3 * Θ ^ 2 / δ :=
    le_add_of_nonneg_left (by positivity)
  rw [hC]
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 8))
    (mul_assoc _ _ _).symm
  rw [mul_add (2 + 32 * A ^ 2 + 18 * (d : ℝ) ^ 3 * Θ ^ 2 / δ),
    mul_add (2 + 32 * A ^ 2 + 18 * (d : ℝ) ^ 3 * Θ ^ 2 / δ)]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right h1 hX)
    (mul_le_mul_of_nonneg_right h2 hY)) (mul_le_mul_of_nonneg_right h3 hBad0)

end LagrangianIntermittency.Decay
