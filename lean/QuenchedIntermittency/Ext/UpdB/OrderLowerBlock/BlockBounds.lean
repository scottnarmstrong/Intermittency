module

public import QuenchedIntermittency.Ext.UpdB.OrderLowerBlock.SharpAmplitude
public import QuenchedIntermittency.Ext.UpdB.OrderTilt.Shells
public import QuenchedIntermittency.Ext.UpdB.OrderTilt.TiltedMatrix
public import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.GoodSample
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import IntermittentField.Propagation.Law.Scales
import QuenchedIntermittency.Ext.UpdB.OrderLowerBlock.BlockErrors
import QuenchedIntermittency.Ext.UpdB.OrderLowerBlock.BlockResponses
import QuenchedIntermittency.Ext.UpdB.OrderLowerBlock.MeanResponse
import QuenchedIntermittency.Ext.UpdB.OrderLowerBlock.Thresholds
import QuenchedIntermittency.Ext.UpdB.OrderLowerBlock.TiltBounds

/-! # All the errors of one tilted block

Section 11, Step 6e (`12-order.tex:331–346`) with the choice of the constants of Step 6f (`12-order.tex:349`):
for a sample with the bounds of Step 6d, the defects of the responses, the drifts and the sums of the
homogenization errors of a block are at most `κ x_*`, `x_* = L_act √γ`. The order of the choice is `r₀`, `δ`,
`(L_s, J)`, the size `T` of the variables, `(ε, L_hom)`, `D_sp`, `L_act`, and then `γ` and the molecular ratio
at the fine cutoff.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.TwoLevel IntermittentField
open QuenchedIntermittency.OrderTilt QuenchedIntermittency.OrderTiltEvent
open QuenchedIntermittency.Separation

namespace QuenchedIntermittency.OrderLowerBlock

/-- The number `Λ_r'(K)`, the mean of the truncated strain under the tilted law of the shell
zero. -/
@[expose] noncomputable def tiltedMean {d : ℕ} [NeZero d] (M : ABKModel d) (cstar : ℝ) (r : ℕ) (K : ℝ) : ℝ :=
  deriv (cgf (truncatedStrain (d := d) cstar r) (ShellField.zeroShellLaw M.P).toMeasure) K

/-- The response bounds of one block and one direction `ξ`: a solution `ψa` with the mean fields of
the active shells and a solution `ψb` with the centred shells, whose oscillations on `□_l`, and whose
defects on `□_v`, are at most `t`. -/
@[expose] def ResponseBounds {d : ℕ} [NeZero d] (l v : ℤ) (hv : v ≤ l) (fa fb : Vec d → Vec d)
    (e : Vec d) (t : ℝ) : Prop :=
  ∃ ψa ψb : H10Function (cube (0 : Vec d) l),
    IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube (0 : Vec d) l) ψa.toH1Function fa ∧
    IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube (0 : Vec d) l) ψb.toH1Function fb ∧
    let ua := ψa.toH1Function.restrict (cube_isDomain (0 : Vec d) v).1 (chainA_cube_subset 0 hv)
    let ub := ψb.toH1Function.restrict (cube_isDomain (0 : Vec d) v).1 (chainA_cube_subset 0 hv)
    cubeOscillation (cube (0 : Vec d) l) l ψa.toH1Function.toFun ≤ t ∧
    vecNorm (affineSlope (cube (0 : Vec d) v) (cube_isDomain (0 : Vec d) v)
        (ua.memL2.toLp ua.toFun) - e) + affineExcessScaled v (cube (0 : Vec d) v) ua.toFun ≤ t ∧
    cubeOscillation (cube (0 : Vec d) l) l ψb.toH1Function.toFun ≤ t ∧
    vecNorm (affineSlope (cube (0 : Vec d) v) (cube_isDomain (0 : Vec d) v)
        (ub.memL2.toLp ub.toFun)) + affineExcessScaled v (cube (0 : Vec d) v) ub.toFun ≤ t

/-- The two linear responses (i) and (ii) of Step 6e are at most `κ x_*`. -/
theorem exists_responseBounds (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {K₁ κ : ℝ} (hK₁ : 0 ≤ K₁) (hκ : 0 < κ) :
    ∃ r₁ : ℕ, Real.sqrt d ≤ 3 ^ r₁ ∧ ∀ r : ℕ, r₁ ≤ r → ∀ C : ℝ, 1 ≤ C →
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ ∈ Set.Ioc (0 : ℝ) (1 / 2), δ ≤ δ₁ →
    ∃ o₁ : ℕ, r + 3 ≤ o₁ ∧ ∃ J₁ : ℕ, 1 ≤ J₁ ∧ ∀ outer inner hom spacer : ℤ,
      o₁ ≤ outer → J₁ ≤ inner → 1 ≤ hom → outer + inner + hom ≤ spacer + 1 →
    ∃ a₁ : ℕ, ∀ act : ℤ, a₁ ≤ act → ∃ γ₁ ϱ₁ : ℝ, 0 < γ₁ ∧ 0 < ϱ₁ ∧
    ∀ (γ : ℝ) (M : ABKModel d), 0 < γ → γ ≤ γ₁ → IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ count : ℕ, let G : BlockScales := ⟨act, outer, inner, hom, spacer, count⟩
    ∀ K ∈ Set.Icc 0 K₁, ∀ mean : ℤ → ShellField d,
      (∀ k x i j, mean k x i j = ∫ ω, ω k x i j ∂shellTilt M cstar r 0 G.active K) →
    ∀ j ∈ Finset.Icc (1 : ℤ) G.count, molecularRatio M.nu γ cstar (G.cutoff j) ≤ ϱ₁ →
    ∀ (hv : G.innerScale j ≤ G.outerScale j) (ω : ℤ → ShellField d),
      BlockFluctuationBound M C (δ * (1 - δ) ^ ((G.outerScale j - G.cutoff j).toNat + r + 4))
        (b := G.cutoff j) hv mean ω →
    ∀ ξ : Vec d, vecNorm ξ = 1 →
      ResponseBounds (G.outerScale j) (G.innerScale j) hv
        (fun y ↦ (sigmaBar M (G.cutoff j) : ℝ)⁻¹ •
          matVecMul (∑ k ∈ Finset.Icc (G.first j) (G.last j), mean k y) ξ)
        (fun y ↦ (sigmaBar M (G.cutoff j) : ℝ)⁻¹ •
          matVecMul (∑ k ∈ Finset.Ioc (G.cutoff j) (G.outerScale j), (ω k y - mean k y)) ξ)
        (blockAmplitude M G j • matVecMul (tiltedStrainMatrix d cstar (tiltedMean M cstar r K)) ξ)
        (κ * (act * Real.sqrt γ)) := by
  obtain ⟨rs, Cm, hrs, hCm, hmean⟩ := exists_meanResponse d cstar hcstar
  set a₁ : ℝ := cstar ^ (-(1 / 2 : ℝ)) with ha₁
  have ha₁0 : 0 < a₁ := Real.rpow_pos_of_pos hcstar.1 _
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  obtain ⟨r₂, hr₂⟩ := exists_mul_rpow_neg_le (2 * a₁ * (Cm * (1 + K₁))) (c := d / 2) (by positivity)
    (half_pos hκ)
  refine ⟨max rs r₂, hrs.trans (pow_le_pow_right₀ (by norm_num) (le_max_left _ _)), ?_⟩
  intro r hr C hC
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  refine ⟨(κ / (4 * C)) ^ 2 / 2, by positivity, fun δ hδ hδ₁ ↦ ?_⟩
  obtain ⟨o₂, ho₂⟩ := exists_mul_rpow_neg_le (2 * a₁ * (Cm * K₁)) (c := d / 2) (by positivity) hκ
  obtain ⟨J₂, hJ₂⟩ := exists_mul_one_add_zpow_le (P := 2 * a₁ * (Cm * (1 + K₁))) (by positivity)
    (half_pos hκ)
  refine ⟨o₂ + r + 3, by omega, J₂ + 1, by omega, fun outer inner hom spacer ho hJ hh hs ↦ ?_⟩
  obtain ⟨a₂, ha₂⟩ := exists_nat_ge (Real.log (4 * d / δ) / (2 * δ))
  refine ⟨a₂ + (outer + inner + hom).toNat + r + 4, fun act hact ↦ ?_⟩
  have hact : (a₂ : ℤ) + (outer + inner + hom) + r + 4 ≤ act := by omega
  obtain ⟨γ₁, ϱ₁, hγ₁, hϱ₁, hamp⟩ := exists_blockAmplitude d hd cstar hcstar one_pos
    (act + inner + hom).toNat
  refine ⟨γ₁, ϱ₁, hγ₁, hϱ₁, ?_⟩
  intro γ M hγ hγ₁' hM hR count G K hK mean hme j hj hmol hv ω hfl ξ hξ
  have hg : M.gamma = γ := hM.1
  have hσ : (0 : ℝ) < sigmaBar M (G.cutoff j) := (Annealed.sigmaBar M (G.cutoff j)).2
  have hact0 : (0 : ℝ) < act := by exact_mod_cast (show 0 < act by omega)
  have hsq := Real.sqrt_nonneg γ
  set x : ℝ := act * Real.sqrt γ with hx
  have hx0 : 0 ≤ x := by positivity
  -- the amplitude
  obtain ⟨-, hη⟩ := hamp γ M hγ hγ₁' hM hR G (by change 0 ≤ act; omega) (by change 0 ≤ inner; omega)
    (by change 0 ≤ hom; omega)
    (by change act + inner + hom ≤ _; rw [Int.toNat_of_nonneg (by omega)]) j hmol
  have hη0 : 0 ≤ blockAmplitude M G j :=
    Finset.sum_nonneg fun k _ ↦ div_nonneg (Real.rpow_nonneg three_pos.le _) hσ.le
  have hη' : blockAmplitude M G j ≤ 2 * a₁ * x := by
    have e : (G.act : ℝ) = act := rfl
    rw [e] at hη
    linarith only [hη]
  -- the mean fields
  obtain ⟨ψa, ha1, ha2, ha3⟩ := hmean γ M hM hR r ((le_max_left _ _).trans hr) G.active K hK.1 mean
    hme (G.first j) (G.last j) (G.outerScale j) (G.innerScale j) inner
    (fun k hk ↦ Finset.mem_biUnion.2 ⟨j, hj, hk⟩)
    (by change G.last j + r + 3 ≤ G.last j + outer; omega) (by omega)
    (by change G.first j - inner + inner ≤ _; omega) hv _ hσ ξ
  have hηeq : ∑ k ∈ Finset.Icc (G.first j) (G.last j), (3 : ℝ) ^ (γ * (k : ℝ)) /
      (sigmaBar M (G.cutoff j) : ℝ) = blockAmplitude M G j := by rw [blockAmplitude, hg]
  rw [hηeq, hξ, mul_one] at ha2 ha3
  -- the centred shells
  obtain ⟨ψb, hb1, hb2⟩ := exists_fluctuationResponse hfl ξ
  have hfluct : C * Real.sqrt (((G.outerScale j : ℝ) - G.cutoff j) * Real.log (4 * d /
      (δ * (1 - δ) ^ ((G.outerScale j - G.cutoff j).toNat + r + 4)))) * Real.sqrt M.gamma *
        vecNorm ξ ≤ κ * x := by
    have hN := G.outerScale_sub_cutoff j
    change G.outerScale j - G.cutoff j = outer + act + inner + hom - 1 at hN
    set N := (G.outerScale j - G.cutoff j).toNat with hNdef
    have hN' : (N : ℤ) = outer + act + inner + hom - 1 := by
      rw [hNdef, Int.toNat_of_nonneg (by omega), hN]
    have hNr : (G.outerScale j : ℝ) - G.cutoff j = N := by
      rw [← Int.cast_sub, hN, ← hN', Int.cast_natCast]
    have h1 := sqrt_blockWeight_le_act (D := 4 * d) (δ := δ) (act := act) (by
        have : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
        linarith only [this]) hδ N (r + 4) (by omega)
      (by exact_mod_cast (show (N : ℤ) + (r + 4 : ℕ) ≤ 2 * act by push_cast; omega))
      (by exact_mod_cast (show act ≤ (N : ℤ) by omega))
      (ha₂.trans (by exact_mod_cast (show (a₂ : ℤ) ≤ act by omega)))
    rw [hNr, hξ, mul_one, hg, show N + r + 4 = N + (r + 4) by ring]
    have h2 : Real.sqrt (2 * δ) ≤ κ / (4 * C) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      linarith only [hδ₁]
    have h3 := (le_div_iff₀ (by positivity)).1 h2
    calc _ ≤ C * (4 * Real.sqrt (2 * δ) * act) * Real.sqrt γ := by gcongr
      _ = Real.sqrt (2 * δ) * (4 * C) * x := by rw [hx]; ring
      _ ≤ κ * x := mul_le_mul_of_nonneg_right h3 hx0
  have hb2' := hb2.trans hfluct
  have hob : 0 ≤ cubeOscillation (cube (0 : Vec d) (G.outerScale j)) (G.outerScale j)
      ψb.toH1Function.toFun := mul_nonneg (zpow_nonneg three_pos.le _) (normalizedL2On_nonneg _ _)
  refine ⟨ψa, ψb, ha1, hb1, ha2.trans ?_, ha3.trans ?_, ?_, ?_⟩
  · -- the oscillation of the mean response
    have h1 := ho₂ ((outer : ℝ) - r - 2) (by
      have : (o₂ : ℤ) + r + 3 ≤ outer := by exact_mod_cast ho
      have : (o₂ : ℝ) + r + 3 ≤ outer := by exact_mod_cast this
      linarith only [this])
    have h2 : (G.outerScale j : ℝ) - G.last j = outer := by
      rw [← Int.cast_sub]; congr 1; change G.last j + outer - G.last j = outer; ring
    have h3 : (3 : ℝ) ^ (-((d : ℝ) * ((G.outerScale j : ℝ) - G.last j - r - 2) / 2)) =
        (3 : ℝ) ^ (-(d / 2 * ((outer : ℝ) - r - 2))) := by rw [h2]; congr 1; ring
    rw [h3]
    have h4 : (0 : ℝ) < (3 : ℝ) ^ (-(d / 2 * ((outer : ℝ) - r - 2))) := Real.rpow_pos_of_pos three_pos _
    have hK0 := hK.1
    calc _ ≤ 2 * a₁ * x * (Cm * K₁ * (3 : ℝ) ^ (-(d / 2 * ((outer : ℝ) - r - 2)))) := by
          have := hK.2
          gcongr
      _ = 2 * a₁ * (Cm * K₁) * (3 : ℝ) ^ (-(d / 2 * ((outer : ℝ) - r - 2))) * x := by ring
      _ ≤ κ * x := mul_le_mul_of_nonneg_right h1 hx0
  · -- the readout of the mean response
    have h1 := hr₂ r (by exact_mod_cast (le_max_right _ _).trans hr)
    have h2 := hJ₂ inner (by omega)
    have h3 : (3 : ℝ) ^ (-((d : ℝ) * r / 2)) = (3 : ℝ) ^ (-(d / 2 * (r : ℝ))) := by congr 1; ring
    rw [h3]
    have hK0 := hK.1
    have hin : (0 : ℝ) ≤ inner := by exact_mod_cast (show 0 ≤ inner by omega)
    calc _ ≤ 2 * a₁ * x * (Cm * (1 + K₁) * ((3 : ℝ) ^ (-(d / 2 * (r : ℝ))) +
            (1 + (inner : ℝ)) * (3 : ℝ) ^ (-inner))) := by
          have := hK.2
          gcongr
      _ = (2 * a₁ * (Cm * (1 + K₁)) * (3 : ℝ) ^ (-(d / 2 * (r : ℝ))) +
            2 * a₁ * (Cm * (1 + K₁)) * ((1 + (inner : ℝ)) * (3 : ℝ) ^ (-inner))) * x := by ring
      _ ≤ κ * x := mul_le_mul_of_nonneg_right (by linarith only [h1, h2]) hx0
  · have h1 := vecNorm_nonneg (affineSlope (cube (0 : Vec d) (G.innerScale j))
      (cube_isDomain (0 : Vec d) (G.innerScale j))
      ((ψb.toH1Function.restrict (cube_isDomain (0 : Vec d) (G.innerScale j)).1
        (chainA_cube_subset 0 hv)).memL2.toLp _))
    have h2 : 0 ≤ affineExcessScaled (G.innerScale j) (cube (0 : Vec d) (G.innerScale j))
        (ψb.toH1Function.restrict (cube_isDomain (0 : Vec d) (G.innerScale j)).1
          (chainA_cube_subset 0 hv)).toFun :=
      mul_nonneg (zpow_nonneg three_pos.le _)
        (affineExcessRaw_nonneg _ _)
    linarith only [hb2', h1, h2]
  · linarith only [hb2', hob]

end QuenchedIntermittency.OrderLowerBlock
