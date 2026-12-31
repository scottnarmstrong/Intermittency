module

public import AnomalousScaling.FirstOrder.Defs.Lattice
public import AnomalousScaling.FirstOrder.Defs.Quantities
public import AnomalousScaling.FirstOrder.Shell.Forcing
public import AnomalousScaling.Root.Defs.Shell
public import AnomalousScaling.TwoLevel.Defs.Partition
public import Algsuperdiff.Section4.Support.Dirichlet
import AnomalousScaling.FirstOrder.Good.Good
import AnomalousScaling.FirstOrder.OneShell3.Differences
import AnomalousScaling.FirstOrder.Shell.Whole
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.ChainA.Boxes

/-!
# Response to a resampled shell in the band

The same estimates apply on the parent and the child, where the boundary datum
is unchanged by resampling. This is the use of Lemma l.fo.good(b,c) at AZ 13:388–390.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open Homogenization.Book.Ch02 (vecNorm)
open AnomalousScaling.TwoLevel (partitionForcing)
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

/-- The good-event bounds for a response between two members of a family of shell fields
on the same cube. The shell size bound (B) includes the factor (sigma^{-1}). -/
theorem oneShell_band_good_response (d : ℕ) [NeZero d] (hd : 2 ≤ d) {κ : ℝ}
    (hκ : 2 / 3 < κ) (hκ1 : κ < 1) (j Nstar : ℕ) (hj : 2 ≤ j) (hN : j + 1 ≤ Nstar)
    {s : ℝ} (hs : 0 < s) (hsN : s * (128 * Nstar) ≤ 1) :
    ∃ C εbar : ℝ, 0 < C ∧ 0 < εbar ∧ εbar ≤ 1 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 256 → ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
      ∀ σ ν : ℝ, 0 < σ → 0 < ν → ∀ L' m : ℤ, m - L' = (j + 1) * h →
      ∀ (xV : Fin 2 → Vec d) (mV : Fin 2 → ℤ) (η : Fin 3 × Fin 2 → CoeffField d),
      let x := fun a : Fin 3 × Fin 2 ↦ xV a.2
      let l := fun a : Fin 3 × Fin 2 ↦ mV a.2
      (∀ b, ∃ w : Fin d → ℤ, xV b = latticePt (L' - 2) w) →
      (∀ b, L' ≤ mV b ∧ mV b ≤ m) →
      (∀ a, IsUniformlyElliptic (cube (x a) (l a)) (η a)) →
      (∀ a, ∀ᵐ y ∂volume.restrict (cube (x a) (l a)), symmPart (η a y) = ν • (1 : Mat d)) →
      IsFoGood s σ L' (εbar / (2 * j * h)) x l η →
      ∀ (a a' : Fin 3) (b : Fin 2) (k : ℤ), L' < k → k ≤ mV b →
      ∀ (J J' : ShellField d), (∀ y, η (a, b) y = η (a', b) y + (J y - J' y)) →
      ∀ B : ℝ, 0 ≤ B →
      (∀ I ∈ ({J, J'} : Set (ShellField d)),
        σ⁻¹ * (Root.shellSize 0 k (foNbhd k (cube (xV b) (mV b))) I).toReal ≤ B) →
      ∀ (ξ : Vec d) (u u' : H1Function (cube (xV b) (mV b))),
      IsDivFormWeakSolutionOn (η (a, b)) (cube (xV b) (mV b)) u 0 →
      IsDivFormWeakSolutionOn (η (a', b)) (cube (xV b) (mV b)) u' 0 →
      (∃ z : H10Function (cube (xV b) (mV b)), z.toH1Function.toFun
        =ᵐ[volume.restrict (cube (xV b) (mV b))] fun y ↦ u.toFun y - vecDot ξ y) →
      (∃ z : H10Function (cube (xV b) (mV b)), z.toH1Function.toFun
        =ᵐ[volume.restrict (cube (xV b) (mV b))] fun y ↦ u'.toFun y - vecDot ξ y) →
      let X := xV b
      let l := mV b
      let ς := foSigma s σ L' m x (fun a ↦ mV a.2) η
      let Y := 1 + γ ^ (-(1 / 128) : ℝ) * ς
      let θ := C * B * vecNorm ξ
      let g := fun y ↦ partitionForcing J k X l u'.toFun y - partitionForcing J' k X l u'.toFun y
      ∃ δ : H10Function (cube X l),
        (δ.toH1Function.toFun =ᵐ[volume.restrict (cube X l)] (u - u').toFun) ∧
        IsDivFormWeakSolutionOn (η (a, b)) (cube X l) δ.toH1Function g ∧
        HasFoAmplitude σ s θ X l k g ∧
        (∀ y t, IsFoInner 3 L' X l y t → HasFoAmplitude σ s θ y t k g) ∧
        ENNReal.ofReal (foEnergy σ ν (cube X l) δ.toH1Function.grad) +
          foBbar s X l k δ.toH1Function.toFun ≤ ENNReal.ofReal θ ∧
        (∀ y t, IsFoInner 3 L' X l y t →
          foEnergy σ ν (cube y t) δ.toH1Function.grad ≤ θ * h * Y) ∧
        ∀ y t, IsFoInner 2 L' X l y t →
          foB s X l k y t δ.toH1Function.toFun ≤ ENNReal.ofReal (θ * h * Y) := by
  have hN1 : (1 : ℝ) ≤ Nstar := by exact_mod_cast (show 1 ≤ Nstar by omega)
  have hs2 : s ≤ 1 / 2 := by
    have := le_mul_of_one_le_right (show 0 ≤ s * 128 by positivity) hN1
    linarith only [this, hsN]
  obtain ⟨Cg, ε, hCg, hε, hε1, HG⟩ := fo_good d hd hκ hκ1 j Nstar hj hN hs hsN
  obtain ⟨Ca, hCa, HA⟩ := os3_amplitude d hs hs2
  let C := (1 + Cg) * (Ca * Cg)
  refine ⟨C, ε, by positivity, hε, hε1, ?_⟩
  intro γ hγ hγ256 h hh σ ν hσ hν L' m hm xV mV η x l hx hl hη hsymm hgood
    a a' b k hk hkl J J' hdiff B hB hsize ξ u u' hu hu' hb hb' X l₀ ς Y θ g
  have G := HG γ hγ hγ256 h hh σ ν hσ hν L' m hm x l η
    (fun p ↦ hx p.2) (fun p ↦ hl p.2) hη hsymm hgood
  have H := ((G (a', b)).2 k hk hkl).1 ξ u' hu' hb'
  have hξ : 0 ≤ vecNorm ξ := Homogenization.Book.Ch02.vecNorm_nonneg _
  have hJ := hsize J (Set.mem_insert _ _)
  have hJ' := hsize J' (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have A := HA X l₀ k L' hkl σ hσ J J' B hJ hJ' u' (Cg * vecNorm ξ) (by positivity)
    (le_add_self.trans H.1) (fun y t hy ↦ (H.2.2.2 y t hy).1)
  let θ₀ := Ca * B * (Cg * vecNorm ξ)
  change HasFoAmplitude σ s θ₀ X l₀ k g ∧
    ∀ y t, IsFoInner 3 L' X l₀ y t → HasFoAmplitude σ s θ₀ y t k g at A
  have hθ₀ : 0 ≤ θ₀ := by dsimp only [θ₀]; positivity
  have hθ : θ₀ ≤ θ := by
    dsimp only [θ, C, θ₀]
    nlinarith only [mul_nonneg hCg.le hθ₀]
  have hθ' : Cg * θ₀ ≤ θ := by
    dsimp only [θ, C, θ₀]
    nlinarith only [hθ₀]
  obtain ⟨δ, hδ, heq⟩ := os3_difference (k := k) (hη (a, b)) (hη (a', b)) hdiff hu hu' hb hb'
  have R := ((G (a, b)).2 k hk hkl).2 3 (Or.inr rfl) θ₀ g δ heq A.1 A.2
  have hY : 0 ≤ Y := by
    dsimp only [Y]
    exact add_nonneg zero_le_one (mul_nonneg (Real.rpow_nonneg hγ.le _) (foSigma_nonneg hs ..))
  have hscale := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hθ' (Nat.cast_nonneg h)) hY
  have enlarge {y : Vec d} {t : ℤ} (ha : HasFoAmplitude σ s θ₀ y t k g) :
      HasFoAmplitude σ s θ y t k g :=
    ⟨ha.1, ha.2.1, ha.2.2.1.trans hθ, fun ht ↦ (ha.2.2.2 ht).trans hθ⟩
  refine ⟨δ, by simpa only [H1Function.sub_toFun] using hδ, heq, enlarge A.1,
    fun y t hy ↦ enlarge (A.2 y t hy),
    R.1.trans (ENNReal.ofReal_le_ofReal hθ'), ?_, ?_⟩
  · intro y t hy
    have hmem := δ.toH1Function.memL2.mono_measure (Measure.restrict_mono hy.1.2.2.2 le_rfl)
    have hosc : 0 ≤ cubeOscillation (cube y t) t δ.toH1Function.toFun :=
      mul_nonneg (zpow_nonneg zero_le_three _) (normalizedL2On_nonneg _ _)
    exact (le_add_of_nonneg_left (add_nonneg hosc
      (Homogenization.Book.Ch02.vecNorm_nonneg _))).trans ((R.2.2 y t hy hmem).1.trans hscale)
  · intro y t hy
    have hy' : IsFoInner 3 L' X l₀ y t := by
      refine ⟨hy.1, hy.2.1, hy.2.2.trans ?_⟩
      exact mul_le_mul_of_nonneg_right (by norm_num) (zpow_nonneg (a := (3 : ℝ)) zero_le_three _)
    have hmem := δ.toH1Function.memL2.mono_measure (Measure.restrict_mono hy.1.2.2.2 le_rfl)
    exact le_add_self.trans (((R.2.2 y t hy' hmem).2 hy).trans (ENNReal.ofReal_le_ofReal hscale))

end AnomalousScaling.FirstOrder
