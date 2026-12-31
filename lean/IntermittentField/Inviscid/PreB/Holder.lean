module

public import IntermittentField.Inviscid.PreB.Grid
import SpontaneousStochasticity.Gridholder.Holder
import SpontaneousStochasticity.Gridholder.ABK
import SpontaneousStochasticity.CutoffRegularity.DepthProperties
import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Fresh.InnerBound.Solution
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Closed-cube Hölder bounds for the affine Dirichlet solution -/

public section

open MeasureTheory AnomalousScaling Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open SpontaneousStochasticity SpontaneousStochasticity.Classical SpontaneousStochasticity.Gridholder
open SpontaneousStochasticity.CutoffRegularity

namespace IntermittentField

private theorem ivpre_holder_amplitude {d : ℕ} [NeZero d] {ν : ℝ} (hν : 0 < ν)
    (ω : ℤ → ShellField d) (ξ : Vec d) {u h : H1Function (openCubeSet (originCube d 0))}
    (hu : IsDirichletSolutionOn (coeffField ν 0 ω) (originCube d 0) u h 0)
    (hf : ∀ x, h.toFun x = vecDot ξ x) (hg : ∀ x, h.grad x = ξ) :
    ∀ᵐ x ∂volume.restrict (openCubeSet (originCube d 0)),
      |u.toFun x| ≤ (1 + 2 * d) * vecNorm ξ := by
  let D := openCubeSet (originCube d 0)
  obtain ⟨w, hw, hwg⟩ := hu.hasZeroTraceDifferenceOn
  have heq (φ : H10Function D) :
      ∫ x in D, vecDot (matVecMul (coeffField ν 0 ω x) (ξ + w.toH1Function.grad x))
          (φ.toH1Function.grad x) = 0 := by
    have hh := hu.isDivFormWeakSolutionOn φ
    simp only [hwg, hg, Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] at hh
    exact hh
  have hmax := frInner_abs_le_ae hν
    (fun x ζ ↦ vecDot_matVecMul_of_add_swap (coeffField_add_swap ν 0 ω x) ζ) heq
  have hcoord (i : Fin d) : |ξ i| ≤ vecNorm ξ := by
    have h := HilbertVec.norm_le_norm_ofVec ξ
    exact (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm ξ i : |ξ i| ≤ ‖ξ‖).trans h
  have hsum : ∑ i, |ξ i| ≤ d * vecNorm ξ := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hcoord i)
  filter_upwards [hmax, ae_restrict_mem ((isOpen_openCubeSet _).measurableSet)] with x hx hD
  have hxc (i : Fin d) : |x i| ≤ 1 := by
    have hxi := (mem_openCubeSet_originCube_iff.mp hD) i
    norm_num at hxi
    exact abs_le.2 ⟨by linarith only [hxi.1], by linarith only [hxi.2]⟩
  have hlin : |vecDot ξ x| ≤ ∑ i, |ξ i| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hxc i)
  rw [hw, hf]
  have hw' : |w.toH1Function.toFun x| ≤ ∑ i, |ξ i| := by simpa only [zpow_zero, mul_one] using hx
  calc
    _ ≤ |vecDot ξ x| + |w.toH1Function.toFun x| := abs_add_le _ _
    _ ≤ d * vecNorm ξ + d * vecNorm ξ := add_le_add (hlin.trans hsum) (hw'.trans hsum)
    _ ≤ _ := by
      have hh := vecNorm_nonneg ξ
      linarith only [hh]

/-- The quantifier prefix shared by `ivpre_holder` and `ivpre_adj_holder`: a conclusion `R` that
holds below a threshold `γG` of a grid estimate, given `θ < 1` and the full probability of the
literal depth event, holds with the tail constant of the literal depth and `γ ≤ γA ≤ 1/32`. -/
theorem ivpre_depth_threshold (d : ℕ) [NeZero d] (cstar : ℝ) (hc : 0 < cstar) {floor : ℝ} {kFloor : ℕ}
    (hfloor : 2 ≤ floor) (hkFloor : 11 ≤ kFloor)
    {R : ℝ → ℕ → ℝ → ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → {v : ℝ // 0 < v} → ℝ → Prop}
    (h : ∀ C1 : ℝ, floor ≤ C1 → ∀ Creg : ℝ, 0 < Creg → ∃ γG : ℝ, 0 < γG ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γG → γ ≤ 1 / 32 → ∀ M : ABKModel d, ∀ hM : IsShellModel M γ cstar,
        ∀ (ν : {v : ℝ // 0 < v}) (θ : ℝ), 0 < θ → θ ≤ 1 - Creg * Real.sqrt γ → θ < 1 →
        ∀ kC : ℕ, kFloor ≤ kC →
        M.P.toMeasure (literalCutoffDepthEvent (ivbridge_shellLaw M hM hc) ν C1 θ 0 0) = 1 →
        R C1 kC Creg γ M hM ν θ) :
    ∀ C1 : ℝ, floor ≤ C1 → ∀ kC : ℕ, kFloor ≤ kC →
      ∃ Ctail : ℝ, 1 ≤ Ctail ∧ ∀ Creg : ℝ, Ctail ≤ Creg →
        ∃ γA : ℝ, 0 < γA ∧ γA ≤ 1 / 32 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
          ∀ M : ABKModel d, ∀ hM : IsShellModel M γ cstar,
            ∀ (ν : {v : ℝ // 0 < v}) (θ : ℝ), 0 < θ → θ ≤ 1 - Creg * Real.sqrt γ →
              R C1 kC Creg γ M hM ν θ := by
  intro C1 hC1 kC hkC
  obtain ⟨Ctail, hCtail, hdepth⟩ := literalCutoffDepth_properties d cstar hc kC
    (hkFloor.trans hkC) C1 (hfloor.trans hC1)
  refine ⟨Ctail, hCtail, fun Creg hCreg ↦ ?_⟩
  have hCr : 0 < Creg := zero_lt_one.trans_le (hCtail.trans hCreg)
  obtain ⟨γG, hγG, h⟩ := h C1 hC1 Creg hCr
  obtain ⟨γD, hγD, hγ32, _, hdepth⟩ := hdepth Creg hCreg
  refine ⟨min γG γD, lt_min hγG hγD, (min_le_right _ _).trans hγ32,
    fun γ hγ hsmall M hM ν θ hθ hθ₁ ↦ ?_⟩
  have hh := mul_pos hCr (Real.sqrt_pos.mpr hγ)
  exact h γ hγ (hsmall.trans (min_le_left _ _)) ((hsmall.trans (min_le_right _ _)).trans hγ32) M hM
    ν θ hθ hθ₁ (by linarith only [hθ₁, hh]) kC hkC
    (hdepth (ivbridge_shellLaw M hM hc) (hsmall.trans (min_le_right _ _)) ν θ hθ hθ₁ 0 0).2.1

/-- Lemma 7.1(ii) on the closed unit cube, in the two-point form of the
Hölder seminorm. Both the exponent of (7.4) and exponent one half use
the same separation parameters. -/
theorem ivpre_holder (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ (floor C : ℝ) (kFloor : ℕ), 2 ≤ floor ∧ 0 < C ∧ 11 ≤ kFloor ∧
      ∀ C1 : ℝ, floor ≤ C1 → ∀ kC : ℕ, kFloor ≤ kC →
      ∃ Ctail : ℝ, 1 ≤ Ctail ∧ ∀ Creg : ℝ, Ctail ≤ Creg →
        ∃ γA : ℝ, 0 < γA ∧ γA ≤ 1 / 32 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
          ∀ M : ABKModel d, ∀ hM : IsShellModel M γ cstar,
            let hP := ivbridge_shellLaw M hM hc
            ∀ (ν : {v : ℝ // 0 < v}) (θ : ℝ), 0 < θ → θ ≤ 1 - Creg * Real.sqrt γ →
              ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d,
                let D := cube (0 : Vec d) 0
                let a := coeffField ν.1 0 ω
                let ha := coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1
                let X := literalCutoffDepth hP ν C1 θ kC 0 0 ω
                ∃ v : Vec d → ℝ, ContinuousOn v (closure D) ∧
                  v =ᵐ[volume.restrict D] TwoLevel.solutionFun D (cube_isDomain 0 0) a ha ξ 0 ∧
                  (∀ x ∈ frontier D, v x = vecDot ξ x) ∧
                  ∀ x ∈ closure D, ∀ y ∈ closure D,
                    |v x - v y| ≤ C * (3 : ℝ) ^ ((1 - θ) * (X : ℝ) / 2) *
                      vecNorm ξ * euclideanDist x y ^ θ := by
  obtain ⟨floor, K, kFloor, hfloor, hK, hkFloor, hgrid⟩ := ivpre_affineGrid_belowDepth d
  obtain ⟨H, hH, hholder⟩ := gridholder_regularity_step d
  let B : ℝ := 1 + 2 * d
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  refine ⟨floor, H * (K * B), kFloor, hfloor, by positivity, hkFloor,
    ivpre_depth_threshold d cstar hc hfloor hkFloor fun C1 hC1 Creg hCr ↦ ?_⟩
  obtain ⟨γG, hγG, hgrid⟩ := hgrid C1 hC1 cstar Creg hc hCr
  refine ⟨γG, hγG, fun γ hγ hsmall hγ32 M hM ν θ hθ hθ₁ hθlt kC hkC hE ↦ ?_⟩
  let hP := ivbridge_shellLaw M hM hc
  have hMγ : M.gamma = γ := hM.1
  obtain ⟨hm, hfull, -⟩ := ivbridge_regEvent_properties M hM hc
  have hreg : ∀ᵐ ω ∂M.P.toMeasure, ω ∈ ivbridge_regEvent M := (mem_ae_iff_prob_eq_one hm).2 hfull
  filter_upwards [hreg, hgrid hP hsmall ν θ hθ hθ₁ kC hkC hE]
    with ω hω hG
  intro ξ D a ha X
  have hcub := cube_zero_eq (d := d) 0
  have hQ : openCube (0 : Vec d) ((3 : ℝ) ^ (0 : ℤ)) = openCubeSet (originCube d 0) := by
    rw [← gridholder_cubeSetAt_eq_openCube]
    exact Algsuperdiff.Section5.Support.cubeSetAt_zero_eq_openCubeSet _
  have hDQ : openCube (0 : Vec d) ((3 : ℝ) ^ (0 : ℤ)) = D := hQ.trans hcub.symm
  obtain ⟨u, h, hsol, hf, hg, hgrad, huv, -⟩ := ivpre_affineDirichlet ν ω ξ
  have hA := le_mul_of_one_le_left (vecNorm_nonneg ξ) hB
  have hbound := ivpre_holder_amplitude ν.2 ω ξ hsol hf hg
  have hgrid' := hG ξ (B * vecNorm ξ) hA u h hsol hg hgrad hbound
  have huLp : MemLp u.toFun 2 (volume.restrict (openCube (0 : Vec d) ((3 : ℝ) ^ (0 : ℤ)))) :=
    hQ.symm ▸ u.memL2
  obtain ⟨v, hva, hvc, hvb⟩ := hholder 0 0 _ (Or.inr rfl) u.toFun huLp θ ⟨hθ, hθlt⟩ X
    (K * (B * vecNorm ξ)) (mul_nonneg hK.le (mul_nonneg (zero_le_one.trans hB)
      (vecNorm_nonneg ξ))) hgrid'
  rw [Set.inter_eq_right.mpr subset_closure, hDQ] at hva
  rw [hDQ] at hvc hvb
  have hv : v =ᵐ[volume.restrict D] TwoLevel.solutionFun D (cube_isDomain 0 0) a ha ξ 0 :=
    hva.trans (by
      have he := congrArg (fun S : Set (Vec d) ↦ volume.restrict S) hcub
      exact he.symm ▸ huv)
  have hsmall' : 0 < M.gamma ∧ M.gamma ≤ 1 / 32 := by
    rw [hMγ]
    exact ⟨hγ, hγ32⟩
  obtain ⟨w, hwc, hwa, hwb⟩ := ivbridge_continuous_solution hd M hsmall' hω ν ξ
  have hEq := Measure.eqOn_open_of_ae_eq (hv.trans hwa.symm) (cube_isDomain 0 0).1
    (hvc.mono subset_closure) (hwc.mono subset_closure)
  have hclose := hEq.of_subset_closure hvc hwc subset_closure Set.Subset.rfl
  refine ⟨v, hvc, hv, fun x hx ↦ (hclose hx.1).trans (hwb x hx), ?_⟩
  intro x hx y hy
  have hb := hvb x hx y hy
  simp only [Int.cast_zero, mul_zero, Real.rpow_zero, one_mul] at hb
  exact hb.trans_eq (by ring)

end IntermittentField
