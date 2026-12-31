module

public import AnomalousScaling.FirstOrder.Defs.Lattice
public import AnomalousScaling.Frozen.Defs.pairIndex
public import Algsuperdiff.Section4.Support.Dirichlet
import AnomalousScaling.FirstOrder.Good.Good
import AnomalousScaling.FirstOrder.Good.Cubes
import AnomalousScaling.FirstOrder.OneShellA.Family
import AnomalousScaling.FirstOrder.OneShell4.CoverOscillation
import AnomalousScaling.FirstOrder.OneShell4.Geometry

/-!
# Good-event oscillations of the child difference

AZ 13:392–398 bounds the two cell oscillation controls used in the
partition forcing of the parent-minus-child solution.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg)
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

/-- On the good event the scalar oscillation control retains the small
affine mismatch, while the fractional oscillation control is bounded
by the sizes of the two datums. -/
theorem exists_oneShell_band_good_osc_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {κ : ℝ}
    (hκ : 2 / 3 < κ) (hκ1 : κ < 1) (j Nstar : ℕ) (hj : 2 ≤ j) (hN : j + 1 ≤ Nstar)
    {s : ℝ} (hs : 0 < s) (hsN : s * (128 * Nstar) ≤ 1) :
    ∃ C εbar : ℝ, 0 < C ∧ 0 < εbar ∧ εbar ≤ 1 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 256 → ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
      ∀ σ ν : ℝ, 0 < σ → 0 < ν → ∀ n L' L m : ℤ, m - L' = (j + 1) * h →
      ∀ (_hsc : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m), L + 2 ≤ m →
      ∀ (i : pairIndex d n L' L m) (η : Fin 3 × Fin 2 → CoeffField d),
      let xV := fun b : Fin 3 × Fin 2 ↦ (![latticePt n 0, latticePt n i.1.1] : Fin 2 → Vec d) b.2
      let mV := fun b : Fin 3 × Fin 2 ↦ (![m, L] : Fin 2 → ℤ) b.2
      (∀ a, IsUniformlyElliptic (cube (xV a) (mV a)) (η a)) →
      (∀ a, ∀ᵐ y ∂volume.restrict (cube (xV a) (mV a)), symmPart (η a y) = ν • (1 : Mat d)) →
      IsFoGood s σ L' (εbar / (2 * j * h)) xV mV η →
      ∀ (a : Fin 3) (ξ ζ : Vec d) (u : H1Function (cube (xV (a, 0)) m))
        (v : H1Function (cube (xV (a, 1)) L)),
      IsDivFormWeakSolutionOn (η (a, 0)) (cube (xV (a, 0)) m) u 0 →
      IsDivFormWeakSolutionOn (η (a, 1)) (cube (xV (a, 1)) L) v 0 →
      (∃ w : H10Function (cube (xV (a, 0)) m), w.toH1Function.toFun
        =ᵐ[volume.restrict (cube (xV (a, 0)) m)] fun x ↦ u.toFun x - vecDot ξ x) →
      (∃ w : H10Function (cube (xV (a, 1)) L), w.toH1Function.toFun
        =ᵐ[volume.restrict (cube (xV (a, 1)) L)] fun x ↦ v.toFun x - vecDot ζ x) →
      ∀ k t : ℤ, L' < k → k ≤ L → L' ≤ t → t ≤ L - 6 →
      let w := fun p ↦ u.toFun p - v.toFun p
      let x := latticePt n i.1.2
      foB0 (xV (a, 1)) L k x t w ≤
        ENNReal.ofReal (C * ((vecNorm ξ + vecNorm ζ) * foSigma s σ L' m xV mV η + vecNorm (ζ - ξ))) ∧
      foB s (xV (a, 1)) L k x t w ≤ ENNReal.ofReal (C * (vecNorm ξ + vecNorm ζ)) := by
  obtain ⟨Cg, εbar, hCg, hε, hε1, Hg⟩ := fo_good.{0} d hd hκ hκ1 j Nstar hj hN hs hsN
  have hs4 : s ≤ 1 / 4 := by
    have hN' : (1 : ℝ) ≤ Nstar := by exact_mod_cast (show 1 ≤ Nstar by omega)
    have h := mul_le_mul_of_nonneg_left hN' (show 0 ≤ s * 128 by positivity)
    linarith only [h, hsN]
  obtain ⟨Co, hCo, Ho⟩ := foGood_osc_solution d hs hs4
  let K : ℝ := (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * (5 : ℕ))
  let C := K * Cg + d + 2 * K * Co * Cg
  have hK : 0 < K := Real.rpow_pos_of_pos three_pos _
  refine ⟨C, εbar, by positivity, hε, hε1, ?_⟩
  intro γ hγ hγ1 h hh σ ν hσ hν n L' L m hm hsc hmL i η xV mV he ha hgood
    a ξ ζ u v hu hv hub hvb k t hklo hk ht₀ ht₁ w x
  let xp := latticePt n (0 : Fin d → ℤ)
  let xv := latticePt n i.1.1
  let S := foSigma s σ L' m xV mV η
  have hS : 0 ≤ S := foSigma_nonneg hs ..
  have hlat : ∀ a, ∃ w : Fin d → ℤ, xV a = latticePt (L' - 2) w :=
    fun a ↦ (osa_geometry hsc i).1 a.2
  have hrange (a : Fin 3 × Fin 2) : L' ≤ mV a ∧ mV a ≤ m := by
    rcases a with ⟨b, q⟩
    fin_cases q
    · exact ⟨hsc.2.1.trans hsc.2.2, le_rfl⟩
    · exact hsc.2
  have H := Hg γ hγ hγ1 h hh σ ν hσ hν L' m hm xV mV η hlat hrange he ha hgood
  obtain ⟨herrorP, -, -⟩ := (H (a, 0)).1
  obtain ⟨herrorV, -, -⟩ := (H (a, 1)).1
  have hgoodP := ((H (a, 0)).2 k hklo (hk.trans hsc.2.2)).1 ξ u hu hub
  have hgoodV := ((H (a, 1)).2 k hklo hk).1 ζ v hv hvb
  have hone (z : Vec d) (l : ℤ) :
      foForcing σ s z l (0 : Vec d → Vec d) = 0 := by
    simp only [foForcing, foGood_fracSeminorm_zero, ENNReal.toReal_zero, mul_zero]
  have hoscP := Ho xp m (η (a, 0)) (he (a, 0)) ν hν (ha (a, 0)) σ hσ 0 MemLp.zero
    (by rw [foGood_fracSeminorm_zero]; exact ENNReal.zero_ne_top) u hu
  have hoscV := Ho xv L (η (a, 1)) (he (a, 1)) ν hν (ha (a, 1)) σ hσ 0 MemLp.zero
    (by rw [foGood_fracSeminorm_zero]; exact ENNReal.zero_ne_top) v hv
  have hlocal (q : Vec d × ℤ) (hq : q ∈ foCubes xv L k x t) :
      ENNReal.ofReal (cubeOscillation (cube q.1 q.2) q.2 w) ≤
          ENNReal.ofReal (C * ((vecNorm ξ + vecNorm ζ) * S + vecNorm (ζ - ξ))) ∧
      foOsc s q.1 q.2 w ≤ ENNReal.ofReal (C * (vecNorm ξ + vecNorm ζ)) := by
    obtain ⟨y, l, hsub, hgap, hP, hV⟩ := oneShell_band_cover hsc hmL i hklo ht₀ ht₁ hq
    have hVm : IsFoLatticeCube L' xv L y l := by
      rcases hV with ⟨rfl, rfl⟩ | hin
      · exact ⟨hsc.2.1, le_rfl, hlat (a, 1), Set.Subset.rfl⟩
      · exact hin.1
    have hum := u.memL2.mono_measure (Measure.restrict_mono hP.1.2.2.2 le_rfl)
    have hvm := v.memL2.mono_measure (Measure.restrict_mono hVm.2.2.2 le_rfl)
    have hvdef : cubeOscillation (cube y l) l (fun x ↦ v.toFun x - vecDot ζ x) ≤ Cg * vecNorm ζ * S := by
      rcases hV with ⟨rfl, rfl⟩ | hin
      · exact hgoodV.2.1
      · have hin4 : IsFoInner 4 L' xv L y l :=
          ⟨hin.1, hin.2.1, hin.2.2.trans
            (mul_le_mul_of_nonneg_right (by norm_num) (zpow_nonneg zero_le_three _))⟩
        exact (le_add_of_nonneg_right (vecNorm_nonneg _)).trans (hgoodV.2.2.1 y l hin4 hvm).2
    have hVeng : foEnergy σ ν (cube y l) v.grad ≤ Cg * vecNorm ζ := by
      rcases hV with ⟨rfl, rfl⟩ | hin
      · exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCg.le (vecNorm_nonneg _))).1
          (le_self_add.trans hgoodV.1)
      · have hin4 : IsFoInner 4 L' xv L y l :=
          ⟨hin.1, hin.2.1, hin.2.2.trans
            (mul_le_mul_of_nonneg_right (by norm_num) (zpow_nonneg zero_le_three _))⟩
        exact (le_add_of_nonneg_left
          (mul_nonneg (zpow_nonneg zero_le_three _) (normalizedL2On_nonneg _ _))).trans
            (hgoodV.2.2.1 y l hin4 hvm).1
    have hPdef := (le_add_of_nonneg_right (vecNorm_nonneg _)).trans (hgoodP.2.2.1 y l hP hum).2
    have hPeng : foEnergy σ ν (cube y l) u.grad ≤ Cg * vecNorm ξ :=
      (le_add_of_nonneg_left
        (mul_nonneg (zpow_nonneg zero_le_three _) (normalizedL2On_nonneg _ _))).trans
        (hgoodP.2.2.1 y l hP hum).1
    obtain ⟨hm0, hm1⟩ := oneShell_band_cover_osc_le hs.le hsub (N := 5) hgap hum hvm ξ ζ hPdef hvdef
    constructor
    · refine ENNReal.ofReal_le_ofReal (hm0.trans ?_)
      have hz := vecNorm_nonneg (ζ - ξ)
      have hξζ := add_nonneg (vecNorm_nonneg ξ) (vecNorm_nonneg ζ)
      change K * (Cg * vecNorm ξ * S + Cg * vecNorm ζ * S) + d * vecNorm (ζ - ξ) ≤ _
      dsimp only [C]
      nlinarith only [mul_nonneg (by positivity : 0 ≤ (d : ℝ) + 2 * K * Co * Cg) (mul_nonneg hξζ hS),
        mul_nonneg (by positivity : 0 ≤ K * Cg + 2 * K * Co * Cg) hz]
    · have hp := hoscP y l hP.1.2.2.2 (herrorP y l hP.1)
      have hv := hoscV y l hVm.2.2.2 (herrorV y l hVm)
      rw [hone, add_zero] at hp hv
      have hp' := hp.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hPeng hCo.le))
      have hv' := hv.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hVeng hCo.le))
      refine hm1.trans ((mul_le_mul' le_rfl (add_le_add hp' hv')).trans ?_)
      rw [← ENNReal.ofReal_add (mul_nonneg hCo.le (mul_nonneg hCg.le (vecNorm_nonneg ξ)))
        (mul_nonneg hCo.le (mul_nonneg hCg.le (vecNorm_nonneg ζ))), ← ENNReal.ofReal_ofNat (n := 2),
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      dsimp only [C]
      change 2 * K * (Co * (Cg * vecNorm ξ) + Co * (Cg * vecNorm ζ)) ≤ _
      nlinarith only [mul_nonneg (by positivity : 0 ≤ K * Cg + (d : ℝ))
        (add_nonneg (vecNorm_nonneg ξ) (vecNorm_nonneg ζ))]
  exact ⟨iSup₂_le fun q hq ↦ (hlocal q hq).1, iSup₂_le fun q hq ↦ (hlocal q hq).2⟩

end AnomalousScaling.FirstOrder
