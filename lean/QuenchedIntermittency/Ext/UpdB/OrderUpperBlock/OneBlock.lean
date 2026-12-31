module

public import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.Defects
public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import AnomalousScaling.TwoLevel.Defs.Skew
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.Collect
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.Descent
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.InnerChain
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.Splitting
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import AnomalousScaling.TwoLevel.ChainC.HarmonicSplit

/-! # One block, for fixed fields

Step 5d of Section 11 (`sections/12-order.tex:174–218`) for deterministic fields: on
`x + □_l` the field `a + F` splits into a homogeneous part `a`, the active shells
`Fa`, the buffer shells `Fb` and the outer shells `Fo`. The slope and excess of a
solution pass from `x + □_{l+2}` to `x + □_{l-N-g}` with the factor
`|1 + T| e^{C₇ R}`. The gap `g`, the excess weight `K` and `C₇` depend only on the
dimension; the volume factors of the depth `N` occur only in `C₅`, which multiplies
products of two small quantities.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open DivergenceFormProcess.Decay
open AnomalousScaling AnomalousScaling.TwoLevel

namespace QuenchedIntermittency.OrderBlock

/-- One homogenization error is at most a sum containing it. -/
theorem homogErrorS_le_sum_Icc {d : ℕ} [NeZero d] (x : Vec d) (a : CoeffField d) (σ : ℝ) {v l : ℤ}
    (h : v ≤ l) : 0 ≤ homogErrorS (1 / 64) 1 x l a σ ∧
      homogErrorS (1 / 64) 1 x l a σ ≤ ∑ r ∈ Finset.Icc v l, homogErrorS (1 / 64) 1 x r a σ :=
  have he (r : ℤ) : 0 ≤ homogErrorS (1 / 64) 1 x r a σ := homogErrorS_nonneg (by norm_num) ..
  ⟨he l, Finset.single_le_sum (f := fun r ↦ homogErrorS (1 / 64) 1 x r a σ) (fun r _ ↦ he r)
    (Finset.mem_Icc.2 ⟨h, le_rfl⟩)⟩

/-- The first bound at `sections/12-order.tex:216`, on the inner cube `x + □_v`, with
`v = l - N`: the new slope is `(1 + T) ξ` up to `C (E + R Φ)`. -/
theorem exists_block_inner (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ ε C : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 1 ≤ C ∧ ∀ N : ℕ, ∃ C₅ : ℝ, 1 ≤ C₅ ∧
      ∀ (x : Vec d) (l v : ℤ), l = v + N →
      ∀ (a : CoeffField d) (F Fa Fb Fo : Vec d → Mat d),
      (∀ i j, ContDiff ℝ 2 fun y ↦ F y i j) → (∀ i j, ContDiff ℝ 2 fun y ↦ Fa y i j) →
      (∀ i j, ContDiff ℝ 2 fun y ↦ Fb y i j) → (∀ i j, ContDiff ℝ 2 fun y ↦ Fo y i j) →
      (∀ y, matTranspose (F y) = -F y) → (∀ y, F y = Fa y + Fb y + Fo y) →
      IsUniformlyElliptic (cube x l) a → IsUniformlyElliptic (cube x (l + 2)) (fun y ↦ a y + F y) →
      ∀ ν : ℝ, 0 < ν → (∀ᵐ p ∂volume.restrict (cube x l), symmPart (a p) = ν • (1 : Mat d)) →
      (∀ᵐ p ∂volume.restrict (cube x (l + 2)), symmPart (a p + F p) = ν • (1 : Mat d)) →
      ∀ σ s s' : ℝ, 0 < σ → 0 < s → 0 < s' → s' ≤ 2 * s →
      ∀ H H' : Mat d, matTranspose H = -H → matTranspose H' = -H' →
      homogErrorS (1 / 64) 1 x l (fun y ↦ a y + F y - H) s ≤ 1 →
      homogErrorS (1 / 64) 1 x (l + 2) (fun y ↦ a y + F y - H') s' ≤ 1 →
      let S := ∑ r ∈ Finset.Icc v l, homogErrorS (1 / 64) 1 x r a σ
      S ≤ ε →
      ∀ β βo : ℝ, 0 ≤ β → 0 ≤ βo → C₅ * β ≤ 1 → βo ≤ 1 →
      (∀ y ∈ cube x l, vecNorm (skewFieldDiv F y) ≤ σ * β * (3 : ℝ) ^ (-l)) →
      (∀ y ∈ cube x l, ∀ z ∈ cube x l, vecNorm (skewFieldDiv F y - skewFieldDiv F z) ≤
        σ * β * (3 : ℝ) ^ (-(2 * l)) * vecNorm (y - z)) →
      (∀ y ∈ cube x l, vecNorm (skewFieldDiv Fo y) ≤ σ * βo * (3 : ℝ) ^ (-l)) →
      ∀ ψa ψb : Fin d → H10Function (cube x l),
      (∀ i, IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube x l) (ψa i).toH1Function
        (fun y ↦ σ⁻¹ • matVecMul (Fa y) (basisVec i))) →
      (∀ i, IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube x l) (ψb i).toH1Function
        (fun y ↦ σ⁻¹ • matVecMul (Fb y) (basisVec i))) →
      ∀ T : Mat d,
      let A := activeDefect x v T fun i ↦ (ψa i).toH1Function.toFun
      let τ := bufferDefect x v fun i ↦ (ψb i).toH1Function.toFun
      let m := innerOscillation x l (fun i ↦ (ψa i).toH1Function.toFun)
        fun i ↦ (ψb i).toH1Function.toFun
      m ≤ 1 →
      ∀ u : H1Function (cube x (l + 2)),
      IsDivFormWeakSolutionOn (fun y ↦ a y + F y) (cube x (l + 2)) u 0 →
      vecNorm (cubeSlope x v u.toFun - matVecMul (1 + T) (cubeSlope x (l + 2) u.toFun)) +
          cubeExcess x v u.toFun ≤
        C * (cubeExcess x (l + 2) u.toFun +
          (A + τ + m + βo + C₅ * (homogErrorS (1 / 64) 1 x l a σ * β) + S) *
            cubeFit 1 x (l + 2) u.toFun) := by
  obtain ⟨C₁, hC₁, hsplit⟩ := exists_block_splitting d hd
  obtain ⟨ε, C₂, hε, hε₁, hC₂, hchain⟩ := exists_inner_chain d
  have hC₁₀ := zero_le_one.trans hC₁
  have hC₂₀ := zero_le_one.trans hC₂
  let D := ((3 : ℝ) ^ (d + 1)) ^ 2
  have hD : 1 ≤ D := one_le_pow₀ (one_le_pow₀ (by norm_num))
  -- the constant of the distance `Y` and the level `α = B Φ`
  let Y₀ := D + 3 + C₁
  have hY₀ : 1 ≤ Y₀ := by dsimp only [Y₀]; linarith only [hD, hC₁]
  refine ⟨ε, C₂ * (100 * Y₀) + 16 * C₁ + 2, hε, hε₁, by nlinarith only [hC₂, hY₀, hC₁], ?_⟩
  intro N
  let DN := ((3 : ℝ) ^ (d + 1)) ^ N
  have hDN : 1 ≤ DN := one_le_pow₀ (one_le_pow₀ (by norm_num))
  refine ⟨15 * DN * C₁, by nlinarith only [hDN, hC₁], ?_⟩
  intro x l v hlv a F Fa Fb Fo hF hFa hFb hFo hsk hsum ha haF ν hν has hasF σ s s' hσ hs hs' hss
    H H' hH hH' hEl hEl' S hS β βo hβ hβo hβ₁ hβo₁ hb hbL hbo ψa ψb hψa hψb T A τ m hm u hu
  have hvl : v ≤ l := by omega
  obtain ⟨he₀', hef⟩ := homogErrorS_le_sum_Icc x a σ hvl
  have hS₀ : 0 ≤ S := he₀'.trans hef
  let e := homogErrorS (1 / 64) 1 x l a σ
  have he₁ : e ≤ 1 := hef.trans (hS.trans hε₁)
  have he₀ : 0 ≤ e := he₀'
  let ψ (i : Fin d) : H10Function (cube x l) := ψa i + ψb i
  have hψ (i : Fin d) : IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube x l)
      (ψ i).toH1Function (fun y ↦ σ⁻¹ • matVecMul (Fa y + Fb y) (basisVec i)) := by
    have hmem {K : Vec d → Mat d} (hK : ∀ i j, ContDiff ℝ 2 fun y ↦ K y i j) :
        MemVectorL2 (cube x l) fun y ↦ σ⁻¹ • matVecMul (K y) (basisVec i) :=
      (memVectorL2_matVecMul x l (fun i j ↦ (hK i j).continuous) (basisVec i)).const_smul σ⁻¹
    have h := laplacian_add (σ := 1) (hmem hFa) (hmem hFb)
      (by simpa only [one_smul] using hψa i) (by simpa only [one_smul] using hψb i)
    simp only [one_smul] at h
    have hf : (fun y ↦ σ⁻¹ • matVecMul (Fa y + Fb y) (basisVec i)) =
        (fun y ↦ σ⁻¹ • matVecMul (Fa y) (basisVec i)) +
          fun y ↦ σ⁻¹ • matVecMul (Fb y) (basisVec i) := by
      funext y
      simp only [Pi.add_apply, add_matVecMul, smul_add]
    rw [hf]
    exact h
  obtain ⟨w, φ, ψo, ρ, hw, hdec, hφ, hψo, hρ⟩ := hsplit x l a F (fun y ↦ Fa y + Fb y) Fo hF
    (fun i j ↦ (hFa i j).add (hFb i j)) hFo hsk hsum ha haF ν hν has hasF σ s s' hσ hs hs' hss
    H H' hH hH' he₁ hEl hEl' β βo hβ hβo hb hbL hbo ψ hψ u hu
  set ξ := cubeSlope x (l + 2) u.toFun with hξdef
  set E := cubeExcess x (l + 2) u.toFun with hEdef
  set Φ := cubeFit 1 x (l + 2) u.toFun with hΦdef
  have hΦ : Φ = vecNorm ξ + E := by rw [hΦdef, cubeFit, one_mul]
  have hξ₀ := vecNorm_nonneg ξ
  have hE₀ : 0 ≤ E := cubeExcess_nonneg _ _ _
  have hΦ₀ : 0 ≤ Φ := by rw [hΦ]; positivity
  let h := 15 * DN * C₁ * (e * β)
  have hh₀ : 0 ≤ h := by dsimp only [h]; positivity
  have hm₀ : 0 ≤ m := innerOscillation_nonneg _ _ _ _
  have hA₀ : 0 ≤ A := activeDefect_nonneg _ _ _ _
  have hτ₀ : 0 ≤ τ := bufferDefect_nonneg _ _ _
  -- the functions
  let fa := fun y ↦ ∑ i, ξ i * (ψa i).toH1Function.toFun y
  let fb := fun y ↦ ∑ i, ξ i * (ψb i).toH1Function.toFun y
  have hfa : MemLp fa 2 (volume.restrict (cube x l)) :=
    memLp_finsetSum _ fun i _ ↦ (ψa i).toH1Function.memL2.const_mul (ξ i)
  have hfb : MemLp fb 2 (volume.restrict (cube x l)) :=
    memLp_finsetSum _ fun i _ ↦ (ψb i).toH1Function.memL2.const_mul (ξ i)
  have hsumψ (y : Vec d) : ∑ i, ξ i * (ψ i).toH1Function.toFun y = fa y + fb y := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ mul_add _ _ _
  have hwm := w.memL2
  have hψom := ψo.toH1Function.memL2
  have hφm := φ.toH1Function.memL2
  have hρm := ρ.toH1Function.memL2
  -- smallness
  have hC₁β : C₁ * β ≤ 1 := by
    refine le_trans ?_ hβ₁
    have h₁ := mul_le_mul_of_nonneg_right hDN (mul_nonneg hC₁₀ hβ)
    have h₂ := mul_nonneg hC₁₀ hβ
    linarith only [h₁, h₂]
  have hhe : h ≤ 1 := by
    have h₁ := mul_le_mul_of_nonneg_left hβ₁ he₀
    dsimp only [h]
    linarith only [h₁, he₁]
  have hC₁h : C₁ * (e * β) ≤ h := by
    have h₁ := mul_nonneg hC₁₀ (mul_nonneg he₀ hβ)
    have h₂ := mul_le_mul_of_nonneg_right hDN h₁
    dsimp only [h]
    linarith only [h₁, h₂]
  -- the oscillations on the large cube
  have oφ : cubeOscillation (cube x l) l φ.toH1Function.toFun ≤ E := by
    refine hφ.trans ?_
    have h₁ := mul_le_mul_of_nonneg_right hC₁β hE₀
    linarith only [h₁]
  have oρ : cubeOscillation (cube x l) l ρ.toH1Function.toFun ≤ h * Φ := by
    refine hρ.trans ?_
    have h₁ := mul_le_mul_of_nonneg_right hC₁h hΦ₀
    linarith only [h₁]
  have oψo := hψo l le_rfl
  have oψ : cubeOscillation (cube x l) l (fun y ↦ fa y + fb y) ≤ m * vecNorm ξ := by
    have h₁ := innerOscillation_combination (x := x) (l := l)
      (ψ := fun i ↦ (ψa i).toH1Function.toFun) (ψ' := fun i ↦ (ψb i).toH1Function.toFun)
      (fun i ↦ (ψa i).toH1Function.memL2.add (ψb i).toH1Function.memL2) ξ
    refine le_of_eq_of_le (congrArg _ (funext fun y ↦ ?_)) h₁
    rw [← hsumψ]
    rfl
  have hξΦ : vecNorm ξ ≤ Φ := by linarith only [hΦ, hE₀]
  have hEΦ : E ≤ Φ := by linarith only [hΦ, hξ₀]
  let Y := D * E + E + (m + C₁ * βo + h) * Φ
  obtain ⟨κ, hκ⟩ := exists_affine_oscillation (f := fun y ↦ fa y + fb y) u.memL2 (hfa.add hfb)
    hψom hφm hρm fun y ↦ by rw [hdec y, hsumψ]
  have hY : cubeOscillation (cube x l) l
      (fun y ↦ w.toFun y + (-1 : ℝ) * affineEval κ ξ y) ≤ Y := by
    have h₆ := mul_le_mul_of_nonneg_left hξΦ hm₀
    have h₇ := mul_le_mul_of_nonneg_left hξΦ (mul_nonneg hC₁₀ hβo)
    dsimp only [Y]
    linarith only [hκ, oψ, oψo, oφ, oρ, h₆, h₇]
  have hYΦ : Y ≤ Y₀ * Φ := collect_distance (zero_le_one.trans hD) hC₁₀ hEΦ hΦ₀ hm hβo₁ hhe
  have hα : vecNorm ξ + 15 * Y ≤ 16 * Y₀ * Φ := by
    have h₁ := mul_le_mul_of_nonneg_right hY₀ hΦ₀
    linarith only [hYΦ, hξΦ, h₁]
  have pw := hchain x v l hvl a ha σ hσ w hw hS κ ξ Y _ hY hα
  change _ ≤ C₂ * (Y + 16 * Y₀ * Φ * S) at pw
  -- the readouts on the inner cube
  have pa := activeDefect_combination (x := x) (v := v)
    (fun i ↦ memLp_child hvl (ψa i).toH1Function.memL2) T ξ
  have pb := bufferDefect_combination (x := x) (v := v)
    (fun i ↦ memLp_child hvl (ψb i).toH1Function.memL2) ξ
  change vecNorm (cubeSlope x v fa - _) + cubeExcess x v fa ≤ A * vecNorm ξ at pa
  change cubeFit 1 x v fb ≤ τ * vecNorm ξ at pb
  have hfit {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict (cube x l))) :
      cubeFit 1 x v f ≤ 15 * DN * cubeOscillation (cube x l) l f := by
    have h₁ := cubeFit_le_oscillation (memLp_child hvl hf)
    have h₂ := oscillation_child_le hlv hf
    dsimp only [DN]
    linarith only [h₁, h₂]
  have pφ : cubeFit 1 x v φ.toH1Function.toFun ≤ E := by
    refine (hfit hφm).trans ((mul_le_mul_of_nonneg_left hφ (by positivity)).trans ?_)
    have h₁ := mul_le_mul_of_nonneg_right hβ₁ hE₀
    linarith only [h₁]
  have pρ : cubeFit 1 x v ρ.toH1Function.toFun ≤ h * Φ := by
    refine (hfit hρm).trans ((mul_le_mul_of_nonneg_left hρ (by positivity)).trans_eq ?_)
    dsimp only [h]
    ring
  have pψo : cubeFit 1 x v ψo.toH1Function.toFun ≤ 15 * (C₁ * (βo * vecNorm ξ)) :=
    (cubeFit_le_oscillation (memLp_child hvl hψom)).trans
      (mul_le_mul_of_nonneg_left (hψo v hvl) (by norm_num))
  -- collecting
  have hv {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict (cube x l))) :
      MemLp f 2 (volume.restrict (cube x v)) := memLp_child hvl hf
  have total := slope_excess_collect (u := u.toFun) (hv hwm) (hv hfa) (hv hfb) (hv hψom) (hv hφm) (hv hρm)
    (fun y ↦ by rw [hdec y, hsumψ]) T ξ
  have h₁ := mul_le_mul_of_nonneg_left hξΦ hA₀
  have h₂ := mul_le_mul_of_nonneg_left hξΦ hτ₀
  have h₃ := mul_le_mul_of_nonneg_left hξΦ (mul_nonneg hC₁₀ hβo)
  refine le_trans ?_ (collect_total (zero_le_one.trans hD) hC₁₀ hC₂₀ hE₀ hΦ₀ hA₀ hτ₀ hm₀ hβo
    hh₀ hS₀)
  linarith only [total, pw, pa, pb, pψo, pφ, pρ, h₁, h₂, h₃]

end QuenchedIntermittency.OrderBlock
