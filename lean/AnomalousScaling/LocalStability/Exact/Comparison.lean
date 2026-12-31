module

public import AnomalousScaling.Frozen.Defs.coarseSlope
public import AnomalousScaling.Frozen.Defs.solutionGrad
public import AnomalousScaling.LocalStability.Defs.Region
public import AnomalousScaling.LocalStability.Defs.Slope
public import AnomalousScaling.LocalStability.Exact.Adjoint
import AnomalousScaling.Frozen.eq_coarseSlope_iff
import AnomalousScaling.Frozen.eq_solution_iff

/-!
# The exact comparison

AZ Lemma `l.loc.exact`, display `(e.loc.exact)`, `sections/12-local-stability.tex:239-243`:
`ζ·(Σ_i - Σ̃_i)ξ = -∫_{N_δ} ∇φ·Δa∇w - ∫_{N_δ} ∇ψ·Δa∇u`, where `Δa` is `patchDefect`, `N_δ` is
`patch W' L'`, `φ`, `φ⁺` are the adjoint solutions of `AnomalousScaling.LocalStability.Exact.Adjoint` and
`∇ψ = ∇φ⁺ - ∇φ`.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.LocalStability.Whitney

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

private theorem exact_memLp_solutionGrad [NeZero d] {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) {a : CoeffField d}
    (ha : IsUniformlyElliptic U a) (ξ : Vec d) (g : VectorL2 U) :
    MemLp (solutionGrad U hU a ha ξ g) 2 (volume.restrict U) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU.2.1.measure_lt_top.ne
  exact (memLp_const ξ).add (Lp.memLp _)

/-- The two solutions with slope `ξ` of the fields `a` and `a'`, paired with `f_ζ`, through the
adjoint solution of `a'`. -/
private theorem exact_pair [NeZero d] {U : Set (Vec d)} (hU : IsOpenBoundedConvexDomain U)
    (hUd : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) {z' : Vec d} {L' : ℤ}
    (hsub : cube z' L' ⊆ U) {a a' : CoeffField d} (ha : IsUniformlyElliptic U a)
    (ha' : IsUniformlyElliptic U a') (ξ ζ : Vec d) (φ : ZeroTraceSobolev U)
    (hφ : ∀ t : ZeroTraceSobolev U,
      ∫ x in U, vecDot (matVecMul (matTranspose (a' x))
          (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ) x))
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient t) x) =
        ∫ x in U, readoutDensity z' L' ζ x * ZeroTraceSobolev.toL2 t x) :
    ∫ x in cube z' L', readoutDensity z' L' ζ x *
        (ZeroTraceSobolev.toL2 (solutionZeroTrace U hUd a ha ξ 0) x -
          ZeroTraceSobolev.toL2 (solutionZeroTrace U hUd a' ha' ξ 0) x) =
      -∫ x in U, vecDot (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ) x)
        (matVecMul (a x - a' x) (solutionGrad U hUd a ha ξ 0 x)) := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 hUd.2.1.measure_lt_top.ne
  set s := solutionZeroTrace U hUd a ha ξ 0 with hs
  set s' := solutionZeroTrace U hUd a' ha' ξ 0 with hs'
  set Dφ : Vec d → Vec d := ⇑(hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ)) with hDφ
  have hDφL : MemLp Dφ 2 (volume.restrict U) := Lp.memLp _
  set G := solutionGrad U hUd a ha ξ 0 with hG
  set G' := solutionGrad U hUd a' ha' ξ 0 with hG'
  have hGL : MemLp G 2 (volume.restrict U) := exact_memLp_solutionGrad hUd ha ξ 0
  have hG'L : MemLp G' 2 (volume.restrict U) := exact_memLp_solutionGrad hUd ha' ξ 0
  -- the two equations, tested with `φ`
  have heq (b : CoeffField d) (hb : IsUniformlyElliptic U b) :
      ∫ x in U, vecDot (matVecMul (b x) (solutionGrad U hUd b hb ξ 0 x)) (Dφ x) = 0 := by
    refine ((eq_solution_iff U hUd b hb ξ 0 _).1 rfl φ).trans (neg_eq_zero.2
      (integral_eq_zero_of_ae ?_))
    filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict U)] with x hx
    rw [hx]
    simp [vecDot]
  have hgrad : (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (s - s')) : Vec d → Vec d)
      =ᵐ[volume.restrict U] fun x ↦ G x - G' x := by
    rw [map_sub, map_sub]
    filter_upwards [Lp.coeFn_sub (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient s))
      (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient s'))] with x hx
    rw [hx, hG, hG']
    exact (add_sub_add_left_eq_sub _ _ ξ).symm
  have hval : (ZeroTraceSobolev.toL2 (s - s') : Vec d → ℝ) =ᵐ[volume.restrict U]
      fun x ↦ ZeroTraceSobolev.toL2 s x - ZeroTraceSobolev.toL2 s' x := by
    rw [map_sub]
    exact Lp.coeFn_sub _ _
  have hI1 := integrable_vecDot_matVecMul ha'.1 hGL hDφL
  have hI2 := integrable_vecDot_matVecMul ha'.1 hG'L hDφL
  have hI3 := integrable_vecDot_matVecMul ha.1 hGL hDφL
  have hleft : ∫ x in U, vecDot (matVecMul (matTranspose (a' x)) (Dφ x))
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (s - s')) x) =
      (∫ x in U, vecDot (matVecMul (a' x) (G x)) (Dφ x)) -
        ∫ x in U, vecDot (matVecMul (a' x) (G' x)) (Dφ x) := by
    rw [← integral_sub hI1 hI2]
    refine integral_congr_ae ?_
    filter_upwards [hgrad] with x hx
    rw [vecDot_comm, vecDot_matVecMul_transpose, hx]
    simp only [vecDot, matVecMul, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, sub_mul]
  have hright : ∫ x in U, vecDot (Dφ x) (matVecMul (a x - a' x) (G x)) =
      (∫ x in U, vecDot (matVecMul (a x) (G x)) (Dφ x)) -
        ∫ x in U, vecDot (matVecMul (a' x) (G x)) (Dφ x) := by
    rw [← integral_sub hI3 hI1]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only
    rw [vecDot_comm]
    simp only [vecDot, matVecMul, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have h := hφ (s - s')
  rw [hleft, heq a' ha', sub_zero] at h
  rw [hright, heq a ha, zero_sub, neg_neg, h]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.isOpen.measurableSet hsub
    fun x hx ↦ by rw [readoutDensity, Set.indicator_of_notMem hx.2, zero_mul]]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hval] with x hx
  rw [hx]

/-- `(e.loc.exact)` for two pairs of fields `(a_U, a_W)`, `(b_U, b_W)` on `U ⊇ W ⊇ W'` whose
differences are one field `Δ` supported in `N ⊆ W`. -/
private theorem exact_core [NeZero d] {U W N : Set (Vec d)} {z' : Vec d} {L' : ℤ}
    (hUc : IsOpenBoundedConvexDomain U) (hWc : IsOpenBoundedConvexDomain W)
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (hW : IsOpen W ∧ Bornology.IsBounded W ∧ W.Nonempty)
    (hW' : IsOpen (cube z' L') ∧ Bornology.IsBounded (cube z' L') ∧ (cube z' L').Nonempty)
    (h₁ : cube z' L' ⊆ W) (h₂ : W ⊆ U) (hNW : N ⊆ W)
    {aU bU aW bW Δ : CoeffField d} (haU : IsUniformlyElliptic U aU)
    (hbU : IsUniformlyElliptic U bU) (haW : IsUniformlyElliptic W aW)
    (hbW : IsUniformlyElliptic W bW) (hΔU : ∀ x, aU x - bU x = Δ x)
    (hΔW : ∀ x, aW x - bW x = Δ x) (hΔ0 : ∀ x ∉ N, Δ x = 0) (T : Mat d) (ζ ξ : Vec d)
    (φ : ZeroTraceSobolev W) (φp : ZeroTraceSobolev U)
    (hφ : ∀ t : ZeroTraceSobolev W,
      ∫ x in W, vecDot (matVecMul (matTranspose (bW x))
          (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ) x))
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient t) x) =
        ∫ x in W, readoutDensity z' L' ζ x * ZeroTraceSobolev.toL2 t x)
    (hφp : ∀ t : ZeroTraceSobolev U,
      ∫ x in U, vecDot (matVecMul (matTranspose (bU x))
          (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φp) x))
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient t) x) =
        ∫ x in U, readoutDensity z' L' ζ x * ZeroTraceSobolev.toL2 t x) :
    let Dφ : Vec d → Vec d := hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ)
    let Dφp : Vec d → Vec d := hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φp)
    let Du := solutionGrad U hU aU haU ξ 0
    let Dv := solutionGrad W hW aW haW (matVecMul (1 + T) ξ) 0
    IntegrableOn (fun x ↦ vecDot (Dφ x) (matVecMul (Δ x) (Du x - Dv x))) N ∧
      IntegrableOn (fun x ↦ vecDot (Dφp x - Dφ x) (matVecMul (Δ x) (Du x))) N ∧
      vecDot ζ (matVecMul (compareSlope hU hW hW' h₁ h₂ haU haW T -
          compareSlope hU hW hW' h₁ h₂ hbU hbW T) ξ) =
        -(∫ x in N, vecDot (Dφ x) (matVecMul (Δ x) (Du x - Dv x))) -
          ∫ x in N, vecDot (Dφp x - Dφ x) (matVecMul (Δ x) (Du x)) := by
  intro Dφ Dφp Du Dv
  have hDφ : MemLp Dφ 2 (volume.restrict W) := Lp.memLp _
  have hDφp : MemLp Dφp 2 (volume.restrict U) := Lp.memLp _
  have hDu : MemLp Du 2 (volume.restrict U) := exact_memLp_solutionGrad _ _ _ _
  have hDv : MemLp Dv 2 (volume.restrict W) := exact_memLp_solutionGrad _ _ _ _
  have hres {V V' : Set (Vec d)} (h : V ⊆ V') {f : Vec d → Vec d}
      (hf : MemLp f 2 (volume.restrict V')) : MemLp f 2 (volume.restrict V) :=
    hf.mono_measure (Measure.restrict_mono h le_rfl)
  have hΔN (k l : Fin d) : MemLp (fun x ↦ Δ x k l) ⊤ (volume.restrict N) := by
    have h : MemLp (fun x ↦ Δ x k l) ⊤ (volume.restrict W) := by
      simp only [← hΔW]
      exact (haW.1 k l).sub (hbW.1 k l)
    exact h.mono_measure (Measure.restrict_mono hNW le_rfl)
  have hpair {F G : Vec d → Vec d} (hF : MemLp F 2 (volume.restrict N))
      (hG : MemLp G 2 (volume.restrict N)) :
      IntegrableOn (fun x ↦ vecDot (F x) (matVecMul (Δ x) (G x))) N :=
    (integrable_vecDot_matVecMul hΔN hG hF).congr (ae_of_all _ fun x ↦ vecDot_comm _ _)
  have hDφN := hres hNW hDφ
  have hDφpN := hres (hNW.trans h₂) hDφp
  have hDuN := hres (hNW.trans h₂) hDu
  have hDvN := hres hNW hDv
  have hI1 : IntegrableOn (fun x ↦ vecDot (Dφ x) (matVecMul (Δ x) (Du x - Dv x))) N :=
    hpair hDφN (hDuN.sub hDvN)
  have hI2 : IntegrableOn (fun x ↦ vecDot (Dφp x - Dφ x) (matVecMul (Δ x) (Du x))) N :=
    hpair (hDφpN.sub hDφN) hDuN
  refine ⟨hI1, hI2, ?_⟩
  -- the two pairs of solutions, localized to `N`
  have hu := exact_pair hUc hU (h₁.trans h₂) haU hbU ξ ζ φp hφp
  have hv := exact_pair hWc hW h₁ haW hbW (matVecMul (1 + T) ξ) ζ φ hφ
  have hloc {V : Set (Vec d)} (hV : MeasurableSet V) (hNV : N ⊆ V) (F G : Vec d → Vec d) :
      ∫ x in V, vecDot (F x) (matVecMul (Δ x) (G x)) =
        ∫ x in N, vecDot (F x) (matVecMul (Δ x) (G x)) := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hV hNV fun x hx ↦ ?_
    rw [hΔ0 x hx.2]
    simp [vecDot, matVecMul]
  simp only [hΔU] at hu
  simp only [hΔW] at hv
  rw [hloc hU.1.measurableSet (hNW.trans h₂)] at hu
  rw [hloc hW.1.measurableSet hNW] at hv
  change _ = -∫ x in N, vecDot (Dφp x) (matVecMul (Δ x) (Du x)) at hu
  change _ = -∫ x in N, vecDot (Dφ x) (matVecMul (Δ x) (Dv x)) at hv
  -- the two slopes
  have hSig (cU cW : CoeffField d) (hcU : IsUniformlyElliptic U cU)
      (hcW : IsUniformlyElliptic W cW) :
      vecDot ζ (matVecMul (compareSlope hU hW hW' h₁ h₂ hcU hcW T) ξ) =
        ∫ x in cube z' L', readoutDensity z' L' ζ x *
          compareDifference hU hW hW' h₁ h₂ hcU hcW T ξ x := by
    rw [(eq_compareSlope_iff hU hW hW' h₁ h₂ hcU hcW T _).1 rfl ξ]
    exact (integral_readoutDensity_mul_eq_vecDot_affineSlope hW' _ ζ).symm
  have hint (w : ScalarL2 (cube z' L')) :
      Integrable (fun x ↦ readoutDensity z' L' ζ x * w x) (volume.restrict (cube z' L')) :=
    ((memLp_readoutDensity z' L' ζ).restrict _).integrable_mul (Lp.memLp w)
  have hL2 {V : Set (Vec d)} (h : cube z' L' ⊆ V) (w : ScalarL2 V) :
      MemLp (fun x ↦ readoutDensity z' L' ζ x * w x) 1 (volume.restrict (cube z' L')) :=
    memLp_one_iff_integrable.2 (((memLp_readoutDensity z' L' ζ).restrict _).integrable_mul
      ((Lp.memLp w).mono_measure (Measure.restrict_mono h le_rfl)))
  have hsub : vecDot ζ (matVecMul (compareSlope hU hW hW' h₁ h₂ haU haW T -
        compareSlope hU hW hW' h₁ h₂ hbU hbW T) ξ) =
      vecDot ζ (matVecMul (compareSlope hU hW hW' h₁ h₂ haU haW T) ξ) -
        vecDot ζ (matVecMul (compareSlope hU hW hW' h₁ h₂ hbU hbW T) ξ) := by
    simp only [vecDot, matVecMul, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]
  have hdiff : vecDot ζ (matVecMul (compareSlope hU hW hW' h₁ h₂ haU haW T) ξ) -
        vecDot ζ (matVecMul (compareSlope hU hW hW' h₁ h₂ hbU hbW T) ξ) =
      -(∫ x in N, vecDot (Dφp x) (matVecMul (Δ x) (Du x))) -
        -∫ x in N, vecDot (Dφ x) (matVecMul (Δ x) (Dv x)) := by
    rw [hSig, hSig, ← hu, ← hv, ← integral_sub (hint _) (hint _), ← integral_sub]
    · refine integral_congr_ae ?_
      filter_upwards [coeFn_compareDifference hU hW hW' h₁ h₂ haU haW T ξ,
        coeFn_compareDifference hU hW hW' h₁ h₂ hbU hbW T ξ] with x hc hct
      rw [hc, hct]
      ring
    all_goals
      refine memLp_one_iff_integrable.1 ?_
      simp only [mul_sub]
    · exact (hL2 (h₁.trans h₂) _).sub (hL2 (h₁.trans h₂) _)
    · exact (hL2 h₁ _).sub (hL2 h₁ _)
  rw [hsub, hdiff]
  have hI3 : IntegrableOn (fun x ↦ vecDot (Dφ x) (matVecMul (Δ x) (Du x))) N := hpair hDφN hDuN
  have hI4 : IntegrableOn (fun x ↦ vecDot (Dφ x) (matVecMul (Δ x) (Dv x))) N := hpair hDφN hDvN
  have e1 : ∫ x in N, vecDot (Dφ x) (matVecMul (Δ x) (Du x - Dv x)) =
      (∫ x in N, vecDot (Dφ x) (matVecMul (Δ x) (Du x))) -
        ∫ x in N, vecDot (Dφ x) (matVecMul (Δ x) (Dv x)) := by
    rw [← integral_sub hI3 hI4]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [vecDot, matVecMul, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have e2 : ∫ x in N, vecDot (Dφp x) (matVecMul (Δ x) (Du x)) =
      (∫ x in N, vecDot (Dφ x) (matVecMul (Δ x) (Du x))) +
        ∫ x in N, vecDot (Dφp x - Dφ x) (matVecMul (Δ x) (Du x)) := by
    rw [← integral_add hI3 hI2]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [e1, e2]
  ring

/-- **`(e.loc.exact)`** (AZ Lemma `l.loc.exact`, `12:239-243`): for the pair `i = (z, z')` with
`L - L' ≥ a₁ + 3`,
`ζ·(Σ_i - Σ̃_i)ξ = -∫_{N_δ} ∇φ·Δa∇w - ∫_{N_δ} ∇ψ·Δa∇u`, with absolutely convergent integrals. -/
theorem loc_exact [NeZero d] (M : ABKModel d) {n L' L m : ℤ} (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) (hfar : farOffset d + 3 ≤ L - L') {σbar : ℤ → ℝ}
    (hlo : ∃ c > 0, ∀ l, c ≤ σbar l) (hhi : ∃ B, ∀ l ≤ L' + 1, σbar l ≤ B)
    (h₁ : cube (latticePt n i.1.2) L' ⊆ cube (latticePt n i.1.1) L)
    (h₂ : cube (latticePt n i.1.1) L ⊆ cube (0 : Vec d) m) (ω : ℤ → ShellField d) (ζ ξ : Vec d)
    (φ : ZeroTraceSobolev (cube (latticePt n i.1.1) L))
    (φp : ZeroTraceSobolev (cube (latticePt n (0 : Fin d → ℤ)) m))
    (hφ : ∀ t : ZeroTraceSobolev (cube (latticePt n i.1.1) L),
      ∫ x in cube (latticePt n i.1.1) L, vecDot (matVecMul (matTranspose
          (patchCoeff M.nu σbar (cube (latticePt n i.1.2) L') L' L ω x))
          (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ) x))
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient t) x) =
        ∫ x in cube (latticePt n i.1.1) L,
          readoutDensity (latticePt n i.1.2) L' ζ x * ZeroTraceSobolev.toL2 t x)
    (hφp : ∀ t : ZeroTraceSobolev (cube (latticePt n (0 : Fin d → ℤ)) m),
      ∫ x in cube (latticePt n (0 : Fin d → ℤ)) m, vecDot (matVecMul (matTranspose
          (patchCoeffFine M.nu σbar (cube (latticePt n i.1.2) L') L' L m ω x))
          (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φp) x))
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient t) x) =
        ∫ x in cube (latticePt n (0 : Fin d → ℤ)) m,
          readoutDensity (latticePt n i.1.2) L' ζ x * ZeroTraceSobolev.toL2 t x) :
    let N := patch (cube (latticePt n i.1.2) L') L'
    let Δa := patchDefect M.nu σbar (cube (latticePt n i.1.2) L') L' L ω
    let Dφ : Vec d → Vec d := hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ)
    let Dφp : Vec d → Vec d := hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φp)
    let Du := solutionGrad (cube (latticePt n (0 : Fin d → ℤ)) m) (cube_isDomain _ m)
      (coeffField M.nu m ω)
      (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain _ m).2.1) ξ 0
    let Dv := solutionGrad (cube (latticePt n i.1.1) L) (cube_isDomain _ L)
      (coeffField M.nu L ω)
      (coeffField_isUniformlyElliptic M.nu_pos L ω (cube_isDomain _ L).2.1)
      (matVecMul (1 + blockFresh M hs i ω) ξ) 0
    IntegrableOn (fun x ↦ vecDot (Dφ x) (matVecMul (Δa x) (Du x - Dv x))) N ∧
      IntegrableOn (fun x ↦ vecDot (Dφp x - Dφ x) (matVecMul (Δa x) (Du x))) N ∧
      vecDot ζ (matVecMul (coarseSlope M hs i ω -
          modifiedSlope M.nu_pos hlo hhi h₁ h₂ (blockFresh M hs i ω) ω) ξ) =
        -(∫ x in N, vecDot (Dφ x) (matVecMul (Δa x) (Du x - Dv x))) -
          ∫ x in N, vecDot (Dφp x - Dφ x) (matVecMul (Δa x) (Du x)) := by
  have hx0 : latticePt n (0 : Fin d → ℤ) = (0 : Vec d) := by
    funext k
    simp [latticePt]
  have h₂' : cube (latticePt n i.1.1) L ⊆ cube (latticePt n (0 : Fin d → ℤ)) m := by rwa [hx0]
  have hcentre : latticePt n i.1.2 ∈ cube (latticePt n i.1.1) (L - 2) := by
    have h : latticePt n i.1.2 - latticePt n i.1.1 = latticePt n (i.1.2 - i.1.1) := by
      funext k
      simp [latticePt, mul_sub]
    rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub, h]
    exact i.2.2.2
  have haL := coeffField_isUniformlyElliptic M.nu_pos L ω
    (cube_isDomain (latticePt n i.1.1) L).2.1
  have ham := coeffField_isUniformlyElliptic M.nu_pos m ω
    (cube_isDomain (latticePt n (0 : Fin d → ℤ)) m).2.1
  have htL := isUniformlyElliptic_patchCoeff (W' := cube (latticePt n i.1.2) L') (L := L)
    (ω := ω) M.nu_pos hlo hhi (cube_isDomain (latticePt n i.1.1) L).2.1
  have htm := isUniformlyElliptic_patchCoeffFine (W' := cube (latticePt n i.1.2) L') (L := L)
    (m := m) (ω := ω) M.nu_pos hlo hhi (cube_isDomain (latticePt n (0 : Fin d → ℤ)) m).2.1
  -- `Σ_i` and `Σ̃_i` are comparison slopes on the same three cubes
  have hSig : coarseSlope M hs i ω = compareSlope (cube_isDomain (latticePt n 0) m)
      (cube_isDomain (latticePt n i.1.1) L) (cube_isDomain (latticePt n i.1.2) L') h₁ h₂' ham haL
      (blockFresh M hs i ω) := by
    refine (eq_compareSlope_iff _ _ _ h₁ h₂' ham haL _ _).2 fun ξ' ↦ ?_
    rw [(eq_coarseSlope_iff M hs i ω _).1 rfl ξ']
    refine congrArg _ (Lp.ext ?_)
    exact (MemLp.coeFn_toLp _).trans (coeFn_compareDifference _ _ _ h₁ h₂' ham haL _ ξ').symm
  have hmod : ∀ (y : Vec d) (_ : y = 0) (h : cube (latticePt n i.1.1) L ⊆ cube y m)
      (hy : IsUniformlyElliptic (cube y m)
        (patchCoeffFine M.nu σbar (cube (latticePt n i.1.2) L') L' L m ω)),
      modifiedSlope M.nu_pos hlo hhi h₁ h₂ (blockFresh M hs i ω) ω =
        compareSlope (cube_isDomain y m) (cube_isDomain (latticePt n i.1.1) L)
          (cube_isDomain (latticePt n i.1.2) L') h₁ h hy htL (blockFresh M hs i ω) := by
    rintro y rfl h hy
    rfl
  rw [hSig, hmod _ hx0 h₂' htm]
  exact exact_core (isOpenBoundedConvexDomain_cube _ m) (isOpenBoundedConvexDomain_cube _ L)
    (cube_isDomain _ m) (cube_isDomain _ L) (cube_isDomain _ L') h₁ h₂'
    (subset_closure.trans (closure_patch_subset_cube hcentre hfar)) ham htm haL htL
    (fun x ↦ (patchDefect_eq_sub_fine (m := m)).symm) (fun _ ↦ rfl)
    (fun x hx ↦ patchDefect_of_notMem hx) (blockFresh M hs i ω) ζ ξ φ φp hφ hφp

end AnomalousScaling.LocalStability
