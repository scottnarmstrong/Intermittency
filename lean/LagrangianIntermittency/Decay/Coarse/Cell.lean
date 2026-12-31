module

public import AnomalousScaling.Prelim.Shared.SineH2
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import AnomalousScaling.Prelim.Defs.Error
import SpontaneousStochasticity.FcNorms.CompactTestMean
import AnomalousScaling.Prelim.Compare.FaceGeometry
import LagrangianIntermittency.Decay.Coarse.Dual
import LagrangianIntermittency.Decay.Coarse.Frac
import LagrangianIntermittency.Decay.Coarse.Mul
import AnomalousScaling.Prelim.Shared.ScalarPoisson
import AnomalousScaling.Prelim.Shared.Ellipticity
import AnomalousScaling.Prelim.HomogDet.Energy
import AnomalousScaling.Prelim.HomogDet.FluxResponse
import AnomalousScaling.Prelim.HomogDet.ErrorSubcube
import AnomalousScaling.Prelim.HomogJ.Duality
import AnomalousScaling.Prelim.Compare.OffGrid

/-!
# Coarse graining on one cell (Proposition 4.8, Step 4)

`sections/12-decay.tex:52-56`. On a cube `V` of scale `k`, for `-∇·a∇w = F`, a function `p ∈ H²(V)`
and a `C¹` matrix field `M` with `|M| ≤ B`, `|∇M| ≤ 3^{-k}B`,
`|⨍_V ∇p·(a−σ)∇w| + |⨍_V ∇w·Mᵀ∇p| ≤ C (1+ℰ)² (1 + B/σ) X Y`, with
`X = ‖∇p‖_V + 3^k‖∇²p‖_V`, `Y = σ^{1/2}‖s^{1/2}∇w‖_V + 3^k‖F‖_V` and `ℰ = ℰ_{1/8}(V; a, σ)`.
ABK26 (2.94), (2.79), (C.12) and (2.63) are the AZ results on rotated cubes with `R = 1`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open scoped ENNReal

namespace LagrangianIntermittency.Decay

variable {d : ℕ}

/-- `‖f‖_{L̲²(U)}`-style monotonicity of averages. -/
private theorem lldec2_volumeAverage_mono {U : Set (Vec d)} (hU : MeasurableSet U)
    {f g : Vec d → ℝ} (hf : ∀ y ∈ U, 0 ≤ f y) (hg : IntegrableOn g U volume)
    (h : ∀ y ∈ U, f y ≤ g y) : volumeAverage U f ≤ volumeAverage U g :=
  mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (ae_restrict_of_forall_mem hU hf) hg
    (ae_restrict_of_forall_mem hU h)) (inv_nonneg.2 ENNReal.toReal_nonneg)

/-- **Coarse graining on a cell** (12:52-56). -/
theorem lldec2_cell (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (k : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (cube x k) a → ∀ σ : ℝ, 0 < σ →
      ∀ (w p : H1Function (cube x k)) (H : HasWeakHessianOn (cube x k) p) (F : Vec d → ℝ),
        MemScalarL2 (cube x k) F →
        (∀ v : H10Function (cube x k),
          ∫ y in cube x k, vecDot (matVecMul (a y) (w.grad y)) (v.toH1Function.grad y) =
            ∫ y in cube x k, F y * v.toH1Function.toFun y) →
      ∀ M : Vec d → Mat d, (∀ i j, ContDiff ℝ 1 fun y ↦ M y i j) → ∀ B : ℝ, 0 ≤ B →
        (∀ y ∈ cube x k, ∀ i j, |M y i j| ≤ B) →
        (∀ y ∈ cube x k, ∀ i j l,
          |fderiv ℝ (fun z ↦ M z i j) y (basisVec l)| ≤ (3 : ℝ) ^ (-k) * B) →
        |volumeAverage (cube x k)
            (fun y ↦ vecDot (matVecMul (a y) (w.grad y) - σ • w.grad y) (p.grad y))| +
          |volumeAverage (cube x k)
            (fun y ↦ vecDot (w.grad y) (fun i ↦ ∑ j, M y j i * p.grad y j))| ≤
          C * (1 + homogErrorS (1 / 8) 1 x k a σ) ^ 2 * (1 + B / σ) *
            (Real.sqrt (volumeAverage (cube x k) fun y ↦ vecNormSq (p.grad y)) +
              (3 : ℝ) ^ k * Real.sqrt (volumeAverage (cube x k)
                fun y ↦ ∑ i, ∑ j, H.hess i j y ^ 2)) *
            (Real.sqrt σ * Real.sqrt (volumeAverage (cube x k)
                fun y ↦ vecDot (w.grad y) (matVecMul (a y) (w.grad y))) +
              (3 : ℝ) ^ k * Real.sqrt (volumeAverage (cube x k) fun y ↦ F y ^ 2)) := by
  obtain ⟨Cf, hCf, hfrac⟩ := lldec2_fracSeminorm_vec d
  obtain ⟨C₁, hC₁, hflux⟩ := exists_fluxResponse_forced_rotCube d
  obtain ⟨C₂, hC₂, hpoin⟩ := exists_coarsePoincare_forced_rotCube d
  obtain ⟨C₃, hC₃, hpair⟩ := AnomalousScaling.exists_abs_average_dot_le_besovNegSeminorm d
  have hd : 2 * (d : ℝ) ^ 2 ≥ 0 := by positivity
  set K : ℝ := (d : ℝ) + 2 * (d : ℝ) ^ 2 * Cf with hK
  have hK0 : 0 ≤ K := by positivity
  set A₁ : ℝ := C₁ * (4 + 512 * Cf) * (1 + Cf) with hA₁
  set A₂ : ℝ := C₃ * K * (C₂ * 16 + C₂ * 256 * Cf) with hA₂
  have hA₁0 : 0 < A₁ := by positivity
  have hA₂0 : 0 ≤ A₂ := by positivity
  refine ⟨A₁ + A₂, by positivity, fun x k a ha σ hσ w p H F hF hweak M hM B hB hMb hDb ↦ ?_⟩
  have hU : IsOpenBoundedConvexDomain (cube x k) := (compare_cube_domain x k).1
  have : IsFiniteMeasure (volume.restrict (cube x k)) :=
    isFiniteMeasure_restrict.2 hU.isBoundedDomain.isBounded.measure_lt_top.ne
  have h3k : (0 : ℝ) < (3 : ℝ) ^ k := zpow_pos three_pos _
  -- `g = ∇ζ`, `Δζ = F`
  obtain ⟨ζ, hζ⟩ := AnomalousScaling.Block.Potential.exists_h10_scalar_poisson hU
    (f := fun y ↦ -F y) (MemLp.neg (show MemLp F 2 (volume.restrict (cube x k)) from hF))
  have hζP : WeakPoissonEquationOn (cube x k) ζ.toH1Function (fun y ↦ -F y) := fun z hz hzc hzs ↦
    hζ (H10Function.ofContDiff hU.1 hz hzc hzs)
  have h2 : ∃ Hζ : HasWeakHessianOn (cube x k) ζ.toH1Function,
      ∑ i, ∑ j, ‖Hζ.hessCoordToScalarL2 i j‖ ^ 2 ≤ ∫ y in cube x k, (-F y) ^ 2 :=
    (AnomalousScaling.SineH2.sineH2_poisson_cube x k ζ
      (f := fun y ↦ -F y) (MemLp.neg (show MemLp F 2 (volume.restrict (cube x k)) from hF)) hζP).1
  obtain ⟨Hζ, hHζ⟩ := h2
  have hFsq : ∫ y in cube x k, (-F y) ^ 2 = ∫ y in cube x k, F y ^ 2 :=
    integral_congr_ae (ae_of_all _ fun y ↦ by simp)
  -- averages and the sizes `P = ‖∇p‖`, `Q = ‖∇²p‖`, `N = ‖F‖`
  set V := volumeAverage (cube x k) with hV
  have hVnn {f : Vec d → ℝ} (hf : ∀ y, 0 ≤ f y) : 0 ≤ V f :=
    mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg hf)
  set P := Real.sqrt (V fun y ↦ vecNormSq (p.grad y)) with hP
  set Q := Real.sqrt (V fun y ↦ ∑ i, ∑ j, H.hess i j y ^ 2) with hQ
  set N := Real.sqrt (V fun y ↦ F y ^ 2) with hN
  set en := Real.sqrt (V fun y ↦ vecDot (w.grad y) (matVecMul (a y) (w.grad y))) with hen
  have hP0 : 0 ≤ P := Real.sqrt_nonneg _
  have hQ0 : 0 ≤ Q := Real.sqrt_nonneg _
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  have hen0 : 0 ≤ en := Real.sqrt_nonneg _
  have hHint {U : Set (Vec d)} {u : H1Function U} (G : HasWeakHessianOn U u) (i j : Fin d) :
      Integrable (fun y ↦ G.hess i j y ^ 2) (volume.restrict U) :=
    (show MemLp (G.hess i j) 2 (volume.restrict U) from G.hess_memL2 i j).integrable_sq
  have hQsq : Q ^ 2 = V fun y ↦ ∑ i, ∑ j, H.hess i j y ^ 2 :=
    Real.sq_sqrt (hVnn fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hPsq : P ^ 2 = V fun y ↦ vecNormSq (p.grad y) := Real.sq_sqrt (hVnn fun _ ↦ vecNormSq_nonneg _)
  -- sum of the squared norms of gradients of components
  have hsumV {u : H1Function (cube x k)} (G : HasWeakHessianOn (cube x k) u) :
      ∑ i, V (fun y ↦ vecNormSq (fun j ↦ G.hess i j y)) = V fun y ↦ ∑ i, ∑ j, G.hess i j y ^ 2 := by
    have hi (i : Fin d) : Integrable (fun y ↦ vecNormSq (fun j ↦ G.hess i j y))
        (volume.restrict (cube x k)) := by
      simp only [vecNormSq, vecDot, ← sq]
      exact integrable_finsetSum _ fun j _ ↦ hHint G i j
    simp only [hV, volumeAverage, ← Finset.mul_sum]
    rw [← integral_finsetSum _ fun i _ ↦ hi i]
    simp only [vecNormSq, vecDot, ← sq]
  -- seminorms of `∇p`, `g` and `Ψ = Mᵀ∇p`
  have hpfrac : fracSeminorm (1 / 4) (cube x k) p.grad ≤
      ENNReal.ofReal (Cf * (3 : ℝ) ^ ((3 / 4 : ℝ) * k) * Q) := by
    refine (hfrac x k (H.gradCoordH1Function)).trans_eq ?_
    rw [hQ, ← hsumV H]
    rfl
  have hgfrac : fracSeminorm (1 / 4) (cube x k) ζ.toH1Function.grad ≤
      ENNReal.ofReal (Cf * (3 : ℝ) ^ ((3 / 4 : ℝ) * k) * N) := by
    refine (hfrac x k (Hζ.gradCoordH1Function)).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
      (mul_nonneg hCf.le (Real.rpow_nonneg three_pos.le _))
    change ∑ i, V (fun y ↦ vecNormSq (fun j ↦ Hζ.hess i j y)) ≤ V fun y ↦ F y ^ 2
    rw [hsumV Hζ]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 ENNReal.toReal_nonneg)
    dsimp only
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hHint Hζ i j, ← hFsq]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans_le hHζ
    rw [integral_finsetSum _ fun j _ ↦ hHint Hζ i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Homogenization.coeFn_toScalarL2 (Hζ.hess_memL2 i j)] with y hy
    rw [show Hζ.hessCoordToScalarL2 i j y = Hζ.hess i j y from hy, real_inner_eq_re_inner]
    simp [sq]
  choose Φ hΦ hΦg using fun i ↦ lldec2_exists_mul hU H hM i
  set Ψ : Vec d → Vec d := fun y i ↦ ∑ j, M y j i * p.grad y j with hΨ
  have hΦΨ : (fun y i ↦ (Φ i).toFun y) = Ψ := funext fun y ↦ funext fun i ↦ hΦ i y
  have hpt := fun y (hy : y ∈ cube x k) ↦ lldec2_mul_sq_le (fun j ↦ p.grad y j)
    (fun j l ↦ H.hess j l y) (fun j i ↦ M y j i)
    (fun j i l ↦ fderiv ℝ (fun z ↦ M z j i) y (basisVec l)) (hMb y hy) (hDb y hy)
  have hpL (j : Fin d) : Integrable (fun y ↦ p.grad y j ^ 2) (volume.restrict (cube x k)) :=
    (show MemLp (fun y ↦ p.grad y j) 2 (volume.restrict (cube x k)) from
      p.grad_memL2 j).integrable_sq
  have hpI : IntegrableOn (fun y ↦ ∑ j, p.grad y j ^ 2) (cube x k) volume :=
    integrable_finsetSum _ fun j _ ↦ hpL j
  have hHI : IntegrableOn (fun y ↦ ∑ j, ∑ l, H.hess j l y ^ 2) (cube x k) volume :=
    integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun l _ ↦ hHint H j l
  have hPv : V (fun y ↦ ∑ j, p.grad y j ^ 2) = P ^ 2 := by
    rw [hPsq]
    simp only [vecNormSq, vecDot, ← sq]
  have hQv : V (fun y ↦ ∑ j, ∑ l, H.hess j l y ^ 2) = Q ^ 2 := hQsq.symm
  have hΨL2 : Real.sqrt (V fun y ↦ vecNormSq (Ψ y)) ≤ d * B * P := by
    rw [Real.sqrt_le_left (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hB) hP0)]
    have h : V (fun y ↦ vecNormSq (Ψ y)) ≤
        V (fun y ↦ (d : ℝ) ^ 2 * B ^ 2 * ∑ j, p.grad y j ^ 2) := by
      refine lldec2_volumeAverage_mono hU.isOpen.measurableSet (fun _ _ ↦ vecNormSq_nonneg _)
        (Integrable.const_mul hpI _) fun y hy ↦ ?_
      simp only [vecNormSq, vecDot, ← sq, hΨ]
      exact (hpt y hy).1
    refine h.trans_eq ?_
    rw [mul_pow, mul_pow, ← hPv]
    simp only [hV, volumeAverage, integral_const_mul]
    ring
  have hΨfrac : fracSeminorm (1 / 4) (cube x k) Ψ ≤ ENNReal.ofReal
      (Cf * (3 : ℝ) ^ ((3 / 4 : ℝ) * k) * (2 * (d : ℝ) ^ 2 * B * ((3 : ℝ) ^ (-k) * P + Q))) := by
    rw [← hΦΨ]
    refine (hfrac x k Φ).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCf.le (Real.rpow_nonneg three_pos.le _))
    have h3n : (0 : ℝ) ≤ (3 : ℝ) ^ (-k) := (zpow_pos three_pos _).le
    have hR : 0 ≤ 2 * (d : ℝ) ^ 2 * B * ((3 : ℝ) ^ (-k) * P + Q) :=
      mul_nonneg (mul_nonneg hd hB) (add_nonneg (mul_nonneg h3n hP0) hQ0)
    rw [Real.sqrt_le_left hR]
    have hi (i : Fin d) : Integrable (fun y ↦ vecNormSq ((Φ i).grad y))
        (volume.restrict (cube x k)) := by
      simp only [vecNormSq, vecDot, ← sq]
      exact integrable_finsetSum _ fun l _ ↦
        (show MemLp (fun y ↦ (Φ i).grad y l) 2 (volume.restrict (cube x k)) from
          (Φ i).gradMemL2 l).integrable_sq
    have e : ∑ i, V (fun y ↦ vecNormSq ((Φ i).grad y)) =
        V fun y ↦ ∑ i, vecNormSq ((Φ i).grad y) := by
      simp only [hV, volumeAverage, ← Finset.mul_sum]
      rw [integral_finsetSum _ fun i _ ↦ hi i]
    rw [e]
    have h : V (fun y ↦ ∑ i, vecNormSq ((Φ i).grad y)) ≤
        V (fun y ↦ 2 * (d : ℝ) ^ 3 * B ^ 2 * (((3 : ℝ) ^ (-k)) ^ 2 * (∑ j, p.grad y j ^ 2) +
          ∑ j, ∑ l, H.hess j l y ^ 2)) := by
      refine lldec2_volumeAverage_mono hU.isOpen.measurableSet
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ vecNormSq_nonneg _)
        (((hpI.const_mul _).add hHI).const_mul _) fun y hy ↦ ?_
      simp only [vecNormSq, vecDot, ← sq, hΦg]
      exact (hpt y hy).2
    refine h.trans ?_
    have e2 : V (fun y ↦ 2 * (d : ℝ) ^ 3 * B ^ 2 * (((3 : ℝ) ^ (-k)) ^ 2 *
          (∑ j, p.grad y j ^ 2) + ∑ j, ∑ l, H.hess j l y ^ 2)) =
        2 * (d : ℝ) ^ 3 * B ^ 2 * (((3 : ℝ) ^ (-k)) ^ 2 * P ^ 2 + Q ^ 2) := by
      rw [← hPv, ← hQv]
      simp only [hV, volumeAverage]
      rw [integral_const_mul, integral_add (Integrable.const_mul hpI _) hHI, integral_const_mul]
      ring
    rw [e2]
    have h1 : ((3 : ℝ) ^ (-k)) ^ 2 * P ^ 2 + Q ^ 2 ≤ ((3 : ℝ) ^ (-k) * P + Q) ^ 2 := by
      nlinarith only [mul_nonneg (mul_nonneg h3n hP0) hQ0]
    have h2 : 2 * (d : ℝ) ^ 3 ≤ (2 * (d : ℝ) ^ 2) ^ 2 := by
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
      have h3 : (d : ℝ) ^ 3 ≤ (d : ℝ) ^ 4 := pow_le_pow_right₀ hd1 (by norm_num)
      nlinarith only [h3, pow_nonneg (le_trans zero_le_one hd1) 4]
    calc 2 * (d : ℝ) ^ 3 * B ^ 2 * (((3 : ℝ) ^ (-k)) ^ 2 * P ^ 2 + Q ^ 2)
        ≤ (2 * (d : ℝ) ^ 2) ^ 2 * B ^ 2 * ((3 : ℝ) ^ (-k) * P + Q) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)) h1
            (add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
            (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = _ := by ring
  -- pass to the rotated cube with `R = 1`
  have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hrot : rotCube (1 : Mat d) x k = cube x k := compare_rotCube_one x k
  have haR : IsUniformlyElliptic (rotCube (1 : Mat d) x k) a := hrot.symm ▸ ha
  set g := ζ.toH1Function.grad with hg
  have hgL : MemVectorL2 (rotCube (1 : Mat d) x k) g := hrot.symm ▸ ζ.toH1Function.grad_memVectorL2
  have hpL2 : MemVectorL2 (rotCube (1 : Mat d) x k) p.grad := hrot.symm ▸ p.grad_memVectorL2
  have hwL2 : MemVectorL2 (rotCube (1 : Mat d) x k) w.grad := hrot.symm ▸ w.grad_memVectorL2
  have hΨL : MemVectorL2 (rotCube (1 : Mat d) x k) Ψ := by
    rw [hrot, ← hΦΨ]
    exact MemLp.of_eval fun i ↦ (Φ i).memL2
  have hgfin : fracSeminorm (1 / 4) (rotCube (1 : Mat d) x k) g ≠ ∞ :=
    hrot.symm ▸ ne_top_of_le_ne_top ENNReal.ofReal_ne_top hgfrac
  have hpfin : fracSeminorm (1 / 4) (rotCube (1 : Mat d) x k) p.grad ≠ ∞ :=
    hrot.symm ▸ ne_top_of_le_ne_top ENNReal.ofReal_ne_top hpfrac
  have hΨfin : fracSeminorm (1 / 4) (rotCube (1 : Mat d) x k) Ψ ≠ ∞ :=
    hrot.symm ▸ ne_top_of_le_ne_top ENNReal.ofReal_ne_top hΨfrac
  have hopen : IsOpen (rotCube (1 : Mat d) x k) := hrot.symm ▸ hU.isOpen
  set u : H1Function (rotCube (1 : Mat d) x k) := w.restrict hopen hrot.le with hu
  have hsol : IsDivFormWeakSolutionOn a (rotCube (1 : Mat d) x k) u g := by
    change ∀ φ : H10Function (rotCube (1 : Mat d) x k),
      ∫ y in rotCube (1 : Mat d) x k, vecDot (matVecMul (a y) (w.grad y)) (φ.toH1Function.grad y) =
        -∫ y in rotCube (1 : Mat d) x k, vecDot (g y) (φ.toH1Function.grad y)
    rw [hrot]
    intro φ
    rw [hweak φ, hζ φ, ← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
  have hflux' := hflux 1 h1 x k a haR σ hσ (1 / 4) (by norm_num) (by norm_num) g hgL hgfin u hsol
    p.grad hpL2 hpfin
  have hpoin' := (hpoin 1 h1 x k a haR (1 / 4) (by norm_num) (by norm_num) g hgL hgfin u hsol).1
  have hpair' := hpair 1 h1 x k (1 / 4) (by norm_num) (by norm_num) w.grad Ψ hwL2 hΨL hΨfin
  change |volumeAverage (rotCube (1 : Mat d) x k)
    (fun y ↦ vecDot (matVecMul (a y) (w.grad y) - σ • w.grad y) (p.grad y))| ≤ _ at hflux'
  change besovNegSeminorm (1 / 4) 1 x k w.grad ≤ _ at hpoin'
  change _ ≤ C₁ * ((1 / 4 : ℝ)⁻¹ * Real.sqrt σ * Real.sqrt (volumeAverage
      (rotCube (1 : Mat d) x k) fun y ↦ vecDot (w.grad y) (matVecMul (a y) (w.grad y))) *
        homogError (1 / 4) .infinity (.finite 1) 1 x k a σ +
      (1 / 4 : ℝ) ^ (-(9 / 2) : ℝ) *
        (1 + homogError (1 / 4 / 2) .infinity (.finite 2) 1 x k a σ ^ 2) *
        ((3 : ℝ) ^ ((1 / 4 : ℝ) * k) *
          (fracSeminorm (1 / 4) (rotCube (1 : Mat d) x k) g).toReal)) *
      ((3 : ℝ) ^ ((1 / 4 : ℝ) * k) * fracFullNorm (1 / 4) k (rotCube (1 : Mat d) x k) p.grad)
    at hflux'
  change besovNegSeminorm (1 / 4) 1 x k w.grad ≤ ENNReal.ofReal ((3 : ℝ) ^ ((1 / 4 : ℝ) * k) *
    (C₂ * (1 / 4 : ℝ) ^ (-(3 / 2) : ℝ) *
        lowerEllipticity (1 / 4 / 2) (.finite 2) 1 x k a ^ (-(1 / 2) : ℝ) *
        Real.sqrt (volumeAverage (rotCube (1 : Mat d) x k)
          fun y ↦ vecDot (w.grad y) (matVecMul (a y) (w.grad y))) +
      C₂ * (1 / 4 : ℝ) ^ (-3 : ℝ) * (lowerEllipticity (1 / 4 / 2) (.finite 2) 1 x k a)⁻¹ *
        ((3 : ℝ) ^ ((1 / 4 : ℝ) * k) *
          (fracSeminorm (1 / 4) (rotCube (1 : Mat d) x k) g).toReal))) at hpoin'
  rw [hrot, ← hV, ← hen, show (1 / 4 : ℝ) / 2 = 1 / 8 by norm_num] at hflux' hpoin'
  rw [hrot, ← hV] at hpair'
  unfold fracFullNorm at hflux' hpair'
  rw [← hV, ← hP] at hflux'
  rw [← hV] at hpair'
  -- the error and the ellipticity
  set E := homogErrorS (1 / 8) 1 x k a σ with hE
  have hE0 : 0 ≤ E := homogErrorS_nonneg (by norm_num) _ _ _ _ _
  have hE2 : homogError (1 / 8) .infinity (.finite 2) 1 x k a σ = E := rfl
  rw [hE2] at hflux'
  obtain ⟨Fam, hFam⟩ := exists_isFamilyOn_rigidPull h1 haR
  have hE1 : homogError (1 / 4) .infinity (.finite 1) 1 x k a σ ≤ E := by
    have h := homogenizationErrorOnCube_one_le_two_half Fam (originCube d k) (σ • (1 : Mat d))
      (s := 1 / 4) (by norm_num)
    rwa [show (1 / 4 : ℝ) / 2 = 1 / 8 by norm_num, ← homogError_eq hFam,
      ← homogError_eq hFam] at h
  have h2adm : (Homogenization.Book.Ch02.MultiscaleExponent.finite 2).IsAdmissible := by
    norm_num [Homogenization.Book.Ch02.MultiscaleExponent.IsAdmissible]
  set lam := lowerEllipticity (1 / 8) (.finite 2) 1 x k a with hlam
  have hlam0 : 0 < lam := by
    rw [hlam, lowerEllipticity_eq hFam]
    exact Homogenization.Book.Ch02.lambdaSq_pos _ _ (by norm_num) h2adm
  have hLam0 : 0 ≤ upperEllipticity (1 / 8) (.finite 2) 1 x k a := by
    rw [upperEllipticity_eq hFam]
    exact Homogenization.Book.Ch02.LambdaSq_nonneg _ _ (by norm_num) h2adm
  have hlaminv : lam⁻¹ ≤ 4 * (1 + E) ^ 2 / σ := by
    have h := AnomalousScaling.LocalStability.ellipticity_le_of_homogErrorS (r := 1 / 8)
      (τ := 1 / 8) (q := 2) (σ := σ) (by norm_num) hσ (Or.inl ⟨rfl, le_rfl⟩) 1 x k a
    rw [← hE, ← hlam] at h
    rw [le_div_iff₀ hσ, mul_comm]
    exact (le_add_of_nonneg_left (mul_nonneg (inv_nonneg.2 hσ.le) hLam0)).trans h
  set sσ := Real.sqrt σ with hsσ
  have hsσ0 : 0 < sσ := Real.sqrt_pos.2 hσ
  have hsσ2 : sσ ^ 2 = σ := Real.sq_sqrt hσ.le
  have hlamh : lam ^ (-(1 / 2) : ℝ) ≤ 2 * (1 + E) / sσ := by
    rw [Real.rpow_neg hlam0.le, ← Real.inv_rpow hlam0.le, ← Real.sqrt_eq_rpow,
      Real.sqrt_le_left (div_nonneg (by linarith) hsσ0.le), div_pow, hsσ2, mul_pow]
    exact hlaminv.trans_eq (by norm_num)
  set Y := sσ * en + (3 : ℝ) ^ k * N with hY
  have hY0 : 0 ≤ Y := add_nonneg (mul_nonneg hsσ0.le hen0) (mul_nonneg h3k.le hN0)
  set X := P + (3 : ℝ) ^ k * Q with hX
  have hX0 : 0 ≤ X := add_nonneg hP0 (mul_nonneg h3k.le hQ0)
  set τ := (3 : ℝ) ^ ((1 / 4 : ℝ) * k) with hτ
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos three_pos _
  have hneg : (3 : ℝ) ^ (-((1 / 4 : ℝ) * k)) = τ⁻¹ := Real.rpow_neg three_pos.le _
  have h34 : τ * (3 : ℝ) ^ ((3 / 4 : ℝ) * k) = (3 : ℝ) ^ k := by
    rw [hτ, ← Real.rpow_add three_pos, ← Real.rpow_intCast]
    congr 1
    ring
  have hs92 : (1 / 4 : ℝ) ^ (-(9 / 2) : ℝ) = 512 := by
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num [Real.rpow_neg],
      ← Real.rpow_mul zero_le_two]
    norm_num
  have hs32 : (1 / 4 : ℝ) ^ (-(3 / 2) : ℝ) = 8 := by
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num [Real.rpow_neg],
      ← Real.rpow_mul zero_le_two]
    norm_num
  have hs3 : (1 / 4 : ℝ) ^ (-3 : ℝ) = 64 := by
    rw [show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    norm_num
  rw [hs92, show (1 / 4 : ℝ)⁻¹ = 4 by norm_num, hneg] at hflux'
  rw [hs32, hs3] at hpoin'
  rw [hneg] at hpair'
  have hτg : τ * (fracSeminorm (1 / 4) (cube x k) g).toReal ≤ Cf * ((3 : ℝ) ^ k * N) := by
    have h := ENNReal.toReal_le_of_le_ofReal (mul_nonneg (mul_nonneg hCf.le
      (Real.rpow_nonneg three_pos.le _)) hN0) hgfrac
    refine (mul_le_mul_of_nonneg_left h hτ0.le).trans_eq ?_
    rw [← h34]
    ring
  -- (A): the flux
  have hA : |V (fun y ↦ vecDot (matVecMul (a y) (w.grad y) - σ • w.grad y) (p.grad y))| ≤
      A₁ * (1 + E) ^ 2 * X * Y := by
    have hτp : τ * (τ⁻¹ * P + (fracSeminorm (1 / 4) (cube x k) p.grad).toReal) ≤ (1 + Cf) * X := by
      have h := ENNReal.toReal_le_of_le_ofReal (mul_nonneg (mul_nonneg hCf.le
        (Real.rpow_nonneg three_pos.le _)) hQ0) hpfrac
      have h' : τ * (fracSeminorm (1 / 4) (cube x k) p.grad).toReal ≤ Cf * ((3 : ℝ) ^ k * Q) := by
        refine (mul_le_mul_of_nonneg_left h hτ0.le).trans_eq ?_
        rw [← h34]
        ring
      rw [mul_add, mul_inv_cancel_left₀ hτ0.ne']
      have h3Q := mul_nonneg h3k.le hQ0
      have h5 := mul_nonneg hCf.le hP0
      rw [hX]
      nlinarith only [h', h3Q, h5]
    refine hflux'.trans ?_
    have hmid : 4 * sσ * en * homogError (1 / 4) .infinity (.finite 1) 1 x k a σ +
        512 * (1 + E ^ 2) * (τ * (fracSeminorm (1 / 4) (cube x k) g).toReal) ≤
        (4 + 512 * Cf) * (1 + E) ^ 2 * Y := by
      have h1E : E ≤ (1 + E) ^ 2 := by nlinarith only [hE0, sq_nonneg E]
      have h2E : 1 + E ^ 2 ≤ (1 + E) ^ 2 := by nlinarith only [hE0]
      have t1 : 4 * sσ * en * homogError (1 / 4) .infinity (.finite 1) 1 x k a σ ≤
          4 * (1 + E) ^ 2 * (sσ * en) := by
        have h := mul_le_mul_of_nonneg_left (hE1.trans h1E)
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (mul_nonneg hsσ0.le hen0))
        linear_combination h
      have t2 : 512 * (1 + E ^ 2) * (τ * (fracSeminorm (1 / 4) (cube x k) g).toReal) ≤
          512 * (1 + E) ^ 2 * (Cf * ((3 : ℝ) ^ k * N)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2E (by norm_num)) hτg
          (mul_nonneg hτ0.le ENNReal.toReal_nonneg) (by positivity)
      have h3 : 0 ≤ (1 + E) ^ 2 * (sσ * en) := mul_nonneg (sq_nonneg _) (mul_nonneg hsσ0.le hen0)
      have h4 : 0 ≤ (1 + E) ^ 2 * ((3 : ℝ) ^ k * N) :=
        mul_nonneg (sq_nonneg _) (mul_nonneg h3k.le hN0)
      have h5 := mul_nonneg hCf.le h3
      rw [hY]
      nlinarith only [t1, t2, h4, h5]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hmid hC₁.le) hτp
      (mul_nonneg hτ0.le (add_nonneg (mul_nonneg (inv_nonneg.2 hτ0.le) hP0)
        ENNReal.toReal_nonneg)) (by positivity)).trans_eq (by rw [hA₁]; ring)
  -- (B): the antisymmetric part
  have hBb : |V (fun y ↦ vecDot (w.grad y) (Ψ y))| ≤ A₂ * (1 + E) ^ 2 * (B / σ) * X * Y := by
    have hfull : τ⁻¹ * Real.sqrt (V fun y ↦ vecNormSq (Ψ y)) +
        (fracSeminorm (1 / 4) (cube x k) Ψ).toReal ≤ τ⁻¹ * (K * B * X) := by
      have h := ENNReal.toReal_le_of_le_ofReal (mul_nonneg (mul_nonneg hCf.le
        (Real.rpow_nonneg three_pos.le _)) (mul_nonneg (mul_nonneg hd hB)
          (add_nonneg (mul_nonneg (zpow_pos three_pos _).le hP0) hQ0))) hΨfrac
      have h' : (fracSeminorm (1 / 4) (cube x k) Ψ).toReal ≤
          τ⁻¹ * (Cf * (2 * (d : ℝ) ^ 2 * B * X)) := by
        refine h.trans_eq ?_
        rw [hX, zpow_neg, ← h34]
        have h34' : (3 : ℝ) ^ ((3 / 4 : ℝ) * k) ≠ 0 := (Real.rpow_pos_of_pos three_pos _).ne'
        field_simp
      refine (add_le_add (mul_le_mul_of_nonneg_left (hΨL2.trans
        (mul_le_mul_of_nonneg_left (show P ≤ X by
          rw [hX]; exact le_add_of_nonneg_right (mul_nonneg h3k.le hQ0))
          (mul_nonneg (Nat.cast_nonneg _) hB))) (inv_nonneg.2 hτ0.le)) h').trans_eq ?_
      rw [hK]
      ring
    have hbes : besovNegSeminorm (1 / 4) 1 x k w.grad ≤ ENNReal.ofReal
        (τ * ((C₂ * 16 + C₂ * 256 * Cf) * ((1 + E) ^ 2 / σ) * Y)) := by
      refine hpoin'.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hτ0.le))
      have t1 : C₂ * 8 * lam ^ (-(1 / 2) : ℝ) * en ≤
          C₂ * 16 * ((1 + E) ^ 2 / σ) * (sσ * en) := by
        have h1E : 1 + E ≤ (1 + E) ^ 2 := by nlinarith only [hE0, sq_nonneg E]
        have e : (1 + E) ^ 2 / σ * sσ = (1 + E) ^ 2 / sσ := by
          rw [← hsσ2]
          field_simp
        have h : lam ^ (-(1 / 2) : ℝ) ≤ 2 * ((1 + E) ^ 2 / σ * sσ) := by
          rw [e]
          refine hlamh.trans ?_
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1E hsσ0.le) zero_le_two
        have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ C₂ * 8 * en by positivity)
        linear_combination h'
      have t2 : C₂ * 64 * lam⁻¹ * (τ * (fracSeminorm (1 / 4) (cube x k) g).toReal) ≤
          C₂ * 64 * (4 * (1 + E) ^ 2 / σ) * (Cf * ((3 : ℝ) ^ k * N)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hlaminv (by positivity)) hτg
          (mul_nonneg hτ0.le ENNReal.toReal_nonneg) (by positivity)
      have h3 : 0 ≤ C₂ * ((1 + E) ^ 2 / σ) * ((3 : ℝ) ^ k * N) :=
        mul_nonneg (mul_nonneg hC₂.le (div_nonneg (sq_nonneg _) hσ.le)) (mul_nonneg h3k.le hN0)
      have h4 : 0 ≤ C₂ * Cf * ((1 + E) ^ 2 / σ) * (sσ * en) :=
        mul_nonneg (mul_nonneg (mul_nonneg hC₂.le hCf.le) (div_nonneg (sq_nonneg _) hσ.le))
          (mul_nonneg hsσ0.le hen0)
      refine (add_le_add t1 t2).trans ?_
      have e : C₂ * 64 * (4 * (1 + E) ^ 2 / σ) * (Cf * ((3 : ℝ) ^ k * N)) =
          C₂ * 256 * Cf * ((1 + E) ^ 2 / σ) * ((3 : ℝ) ^ k * N) := by ring
      rw [e, hY]
      nlinarith only [h3, h4]
    have h := hpair'.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hfull hC₃.le)) hbes)
    rw [← ENNReal.ofReal_mul (mul_nonneg hC₃.le (mul_nonneg (inv_nonneg.2 hτ0.le)
        (mul_nonneg (mul_nonneg hK0 hB) hX0))),
      ENNReal.ofReal_le_ofReal_iff (by
        have h5 : 0 ≤ (1 + E) ^ 2 / σ := div_nonneg (sq_nonneg _) hσ.le
        have h6 : 0 ≤ C₂ * 16 + C₂ * 256 * Cf := by positivity
        exact mul_nonneg (mul_nonneg hC₃.le (mul_nonneg (inv_nonneg.2 hτ0.le)
          (mul_nonneg (mul_nonneg hK0 hB) hX0))) (mul_nonneg hτ0.le
            (mul_nonneg (mul_nonneg h6 h5) hY0)))] at h
    refine h.trans_eq ?_
    rw [hA₂]
    field_simp
  refine (add_le_add hA hBb).trans ?_
  have hBσ : 0 ≤ B / σ := div_nonneg hB hσ.le
  have h1 : 0 ≤ (1 + E) ^ 2 * X * Y := mul_nonneg (mul_nonneg (sq_nonneg _) hX0) hY0
  have h2 := mul_nonneg (mul_nonneg hA₁0.le hBσ) h1
  have h3 := mul_nonneg hA₂0 h1
  nlinarith only [h2, h3]

end LagrangianIntermittency.Decay
