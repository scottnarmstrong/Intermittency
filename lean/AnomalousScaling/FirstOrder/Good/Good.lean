module

public import AnomalousScaling.FirstOrder.Defs.Lattice
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import AnomalousScaling.Frozen.Defs.affineSlope
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.TwoLevel.ChainA.Boxes
public import Algsuperdiff.Section4.Support.Dirichlet
import AnomalousScaling.FirstOrder.Defs.Input
import AnomalousScaling.FirstOrder.Good.Affine
import AnomalousScaling.FirstOrder.Good.Forced

/-!
# Consequences of the good event

AZ Lemma `l.fo.good` (`sections/13-first-order.tex:191-226`), as
`AnomalousScaling.FirstOrder.fo_good`.

The domains of the family are the cubes `V_i = x_i + □_{m_i}`, with `x_i ∈ 3^{L'-2} ℤ^d` and
`L' ≤ m_i ≤ m`, where `m - L' = (j+1) h` (they are `□_m` and the children `W_z`); `j` and `N_*`
are the integers of Appendix `s.a-constants`, `s = s_f` and `σ > 0` stands for `σ̄_{L'}`. A field
of the family is uniformly elliptic on its domain with symmetric part `ν I`. The solution
`F(V,ξ,0;η)` is any `w ∈ H¹(V)` solving the equation with `w - ℓ_ξ ∈ H¹₀(V)`. The number `ε̄` is
chosen with `C`; the good event is `AnomalousScaling.FirstOrder.IsFoGood` at the threshold `ε̄/(2jh)`, and
`ς = AnomalousScaling.FirstOrder.foSigma`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn normalizedL2On normalizedL2On_nonneg)
open Homogenization.Book.Ch02 (vecNorm)
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

/-- **`l.fo.good`(a)-(c)** (`13:191-209`): consequences of the good event of a family. -/
theorem fo_good (d : ℕ) [NeZero d] (hd : 2 ≤ d) {κ : ℝ} (hκ : 2 / 3 < κ) (hκ1 : κ < 1)
    (j Nstar : ℕ) (hj : 2 ≤ j) (hN : j + 1 ≤ Nstar) {s : ℝ} (hs : 0 < s)
    (hsN : s * (128 * Nstar) ≤ 1) :
    ∃ C εbar : ℝ, 0 < C ∧ 0 < εbar ∧ εbar ≤ 1 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 256 → ∀ h : ℕ, (h : ℤ) = AnomalousScaling.blockLength κ γ →
      ∀ σ ν : ℝ, 0 < σ → 0 < ν → ∀ L' m : ℤ, m - L' = (j + 1) * h →
      ∀ {ι : Type*} [Finite ι] (xV : ι → Vec d) (mV : ι → ℤ) (η : ι → CoeffField d),
      (∀ i, ∃ w : Fin d → ℤ, xV i = latticePt (L' - 2) w) → (∀ i, L' ≤ mV i ∧ mV i ≤ m) →
      (∀ i, IsUniformlyElliptic (cube (xV i) (mV i)) (η i)) →
      (∀ i, ∀ᵐ y ∂volume.restrict (cube (xV i) (mV i)), symmPart (η i y) = ν • (1 : Mat d)) →
      IsFoGood s σ L' (εbar / (2 * j * h)) xV mV η →
      let ς := foSigma s σ L' m xV mV η
      ∀ i,
        -- (a)
        ((∀ y l, IsFoLatticeCube L' (xV i) (mV i) y l → foError (s / 8) σ y l (η i) ≤ 1) ∧
          (∀ (y : Vec d) (T : Finset ℤ), (∀ t ∈ T, IsFoLatticeCube L' (xV i) (mV i) y t) →
            ∑ t ∈ T, foError (s / 8) σ y t (η i) ≤ ς) ∧
          ς ≤ εbar) ∧
        ∀ k : ℤ, L' < k → k ≤ mV i →
          -- (b)
          (∀ (ξ : Vec d) (w : H1Function (cube (xV i) (mV i))),
            IsDivFormWeakSolutionOn (η i) (cube (xV i) (mV i)) w 0 →
            (∃ z : H10Function (cube (xV i) (mV i)), z.toH1Function.toFun
              =ᵐ[volume.restrict (cube (xV i) (mV i))] fun y ↦ w.toFun y - vecDot ξ y) →
              ENNReal.ofReal (foEnergy σ ν (cube (xV i) (mV i)) w.grad) +
                    foBbar s (xV i) (mV i) k w.toFun ≤ ENNReal.ofReal (C * vecNorm ξ) ∧
                cubeOscillation (cube (xV i) (mV i)) (mV i) (fun y ↦ w.toFun y - vecDot ξ y) ≤
                  C * vecNorm ξ * ς ∧
                (∀ (y : Vec d) (l : ℤ), IsFoInner 4 L' (xV i) (mV i) y l →
                  ∀ hw : MemLp w.toFun 2 (volume.restrict (cube y l)),
                    cubeOscillation (cube y l) l w.toFun + foEnergy σ ν (cube y l) w.grad ≤
                        C * vecNorm ξ ∧
                      cubeOscillation (cube y l) l (fun p ↦ w.toFun p - vecDot ξ p) +
                          vecNorm (affineSlope (cube y l)
                            (AnomalousScaling.TwoLevel.isBox_cube y l).affineDomain (hw.toLp w.toFun) - ξ) ≤
                        C * vecNorm ξ * ς) ∧
                ∀ (y : Vec d) (l : ℤ), IsFoInner 3 L' (xV i) (mV i) y l →
                  foB s (xV i) (mV i) k y l w.toFun ≤ ENNReal.ofReal (C * vecNorm ξ) ∧
                    foB0 (xV i) (mV i) k y l (fun p ↦ w.toFun p - vecDot ξ p) ≤
                      ENNReal.ofReal (C * vecNorm ξ * ς)) ∧
          -- (c)
          ∀ r : ℕ, r = 2 ∨ r = 3 → ∀ (θ : ℝ) (g : Vec d → Vec d)
            (v : H10Function (cube (xV i) (mV i))),
            IsDivFormWeakSolutionOn (η i) (cube (xV i) (mV i)) v.toH1Function g →
            HasFoAmplitude σ s θ (xV i) (mV i) k g →
            (∀ y l, IsFoInner r L' (xV i) (mV i) y l → HasFoAmplitude σ s θ y l k g) →
              ENNReal.ofReal (foEnergy σ ν (cube (xV i) (mV i)) v.toH1Function.grad) +
                    foBbar s (xV i) (mV i) k v.toH1Function.toFun ≤ ENNReal.ofReal (C * θ) ∧
                (3 : ℝ) ^ (-mV i) * normalizedL2On (cube (xV i) (mV i)) v.toH1Function.toFun ≤
                  C * θ * (1 + γ ^ (-(1 / 128) : ℝ) * ς) ∧
                ∀ (y : Vec d) (l : ℤ), IsFoInner r L' (xV i) (mV i) y l →
                  ∀ hv : MemLp v.toH1Function.toFun 2 (volume.restrict (cube y l)),
                    cubeOscillation (cube y l) l v.toH1Function.toFun +
                        vecNorm (affineSlope (cube y l)
                          (AnomalousScaling.TwoLevel.isBox_cube y l).affineDomain
                          (hv.toLp v.toH1Function.toFun)) +
                        foEnergy σ ν (cube y l) v.toH1Function.grad ≤
                      C * θ * h * (1 + γ ^ (-(1 / 128) : ℝ) * ς) ∧
                    (IsFoInner (r - 1) L' (xV i) (mV i) y l →
                      ENNReal.ofReal (cubeOscillation (cube y l) l v.toH1Function.toFun +
                            vecNorm (affineSlope (cube y l)
                              (AnomalousScaling.TwoLevel.isBox_cube y l).affineDomain
                              (hv.toLp v.toH1Function.toFun)) +
                            foEnergy σ ν (cube y l) v.toH1Function.grad) +
                          foB s (xV i) (mV i) k y l v.toH1Function.toFun ≤
                        ENNReal.ofReal
                          (C * θ * h * (1 + γ ^ (-(1 / 128) : ℝ) * ς))) := by
  have hNr : (1 : ℝ) ≤ Nstar := by exact_mod_cast (show 1 ≤ Nstar by omega)
  have hs8 : s ≤ 1 / 8 := by
    have := le_mul_of_one_le_right (show 0 ≤ s * 128 by positivity) hNr
    linarith only [this, hsN, hs]
  obtain ⟨Cb, εb, hCb, hεb, hεb1, Hb⟩ := foGood_affine d hd hs hs8
  obtain ⟨Cc, εc, hCc, hεc, -, Hc⟩ := foGood_forced d hd hs hs8
  set C : ℝ := Cb + Cc * (j + 5) with hC
  have hC0 : 0 < C := by positivity
  refine ⟨C, min εb εc, hC0, lt_min hεb hεc, (min_le_left _ _).trans hεb1, ?_⟩
  intro γ hγ hγ256 h hh σ ν hσ hν L' m hm ι _ xV mV η hx hmV hη hsymm hgood ς i
  have hγ1 : γ ≤ 1 := hγ256.trans (by norm_num)
  have hh1 : 1 ≤ h := by
    have hlog : Real.logb 3 γ < 0 :=
      Real.logb_neg (by norm_num) hγ (hγ256.trans_lt (by norm_num))
    have : 0 < AnomalousScaling.blockLength κ γ :=
      Int.ceil_pos.2 (mul_pos (by linarith only [hκ]) (abs_pos.2 hlog.ne))
    omega
  have hh1r : (1 : ℝ) ≤ h := by exact_mod_cast hh1
  have hj2r : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hs8' : 0 < s / 8 := by linarith only [hs]
  set εbar := min εb εc with hεbar
  have hεbar0 : 0 < εbar := lt_min hεb hεc
  set δ : ℝ := εbar / (2 * j * h) with hδ
  have hden : (1 : ℝ) ≤ 2 * j * h :=
    one_le_mul_of_one_le_of_one_le (by linarith only [hj2r]) hh1r
  have hδ0 : 0 ≤ δ := div_nonneg hεbar0.le (zero_le_one.trans hden)
  have hsmall : ∀ y l, IsFoLatticeCube L' (xV i) (mV i) y l →
      foError (s / 8) σ y l (η i) ≤ 1 := fun y l hy ↦
    (hgood i y l hy).trans ((div_le_self hεbar0.le hden).trans
      ((min_le_left _ _).trans hεb1))
  have hchain : ∀ (y : Vec d) (T : Finset ℤ), (∀ t ∈ T, IsFoLatticeCube L' (xV i) (mV i) y t) →
      ∑ t ∈ T, foError (s / 8) σ y t (η i) ≤ ς := fun y T hT ↦ by
    refine (Finset.sum_le_sum fun t ht ↦ le_foScaleMax (hT t ht)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (fun t ht ↦ ?_)
        fun _ _ _ ↦ foScaleMax_nonneg hs ..)
    exact Finset.mem_Icc.2 ⟨(hT t ht).1, (hT t ht).2.1.trans (hmV i).2⟩
  have hς : ς ≤ εbar := by
    have h1 : ∀ l ∈ Finset.Icc L' m, foScaleMax s σ L' xV mV η l ≤ δ := fun l _ ↦
      Real.iSup_le (fun p ↦ hgood p.1.1 p.1.2 l p.2) hδ0
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
    have hcard : (Finset.Icc L' m).card = (j + 1) * h + 1 := by
      rw [Int.card_Icc, show m + 1 - L' = (((j + 1) * h + 1 : ℕ) : ℤ) by push_cast; omega,
        Int.toNat_natCast]
    have hnum : (((j + 1) * h + 1 : ℕ) : ℝ) ≤ 2 * j * h := by
      have h2 := mul_le_mul (show (1 : ℝ) ≤ j - 1 by linarith only [hj2r]) hh1r zero_le_one
        (by linarith only [hj2r])
      push_cast
      linarith only [h2]
    rw [hcard, nsmul_eq_mul, hδ, ← mul_div_assoc, div_le_iff₀ (zero_lt_one.trans_le hden),
      mul_comm εbar]
    exact mul_le_mul_of_nonneg_right hnum hεbar0.le
  have hς0 : 0 ≤ ς := foSigma_nonneg hs ..
  have hCbC : Cb ≤ C := le_add_of_nonneg_right (by positivity)
  have hCcC : Cc * (j + 5) ≤ C := le_add_of_nonneg_left hCb.le
  refine ⟨⟨hsmall, hchain, hς⟩, fun k hLk hk ↦ ⟨fun ξ w hw hbc ↦ ?_, ?_⟩⟩
  · have H := Hb L' (xV i) (mV i) (hx i) (hmV i).1 (η i) (hη i) ν hν (hsymm i) σ hσ hsmall ς
      (hς.trans (min_le_left _ _)) hchain k hLk hk ξ w hw hbc
    have hle : Cb * vecNorm ξ ≤ C * vecNorm ξ :=
      mul_le_mul_of_nonneg_right hCbC (Homogenization.Book.Ch02.vecNorm_nonneg ξ)
    have hleς := mul_le_mul_of_nonneg_right hle hς0
    obtain ⟨H1, H2, H3, H4⟩ := H
    refine ⟨H1.trans (ENNReal.ofReal_le_ofReal hle), H2.trans hleς, fun y l hU hwU ↦ ?_,
      fun y l hU ↦ ?_⟩
    · exact ⟨(H3 y l hU hwU).1.trans hle, (H3 y l hU hwU).2.trans hleς⟩
    · exact ⟨(H4 y l hU).1.trans (ENNReal.ofReal_le_ofReal hle),
        (H4 y l hU).2.trans (ENNReal.ofReal_le_ofReal hleς)⟩
  intro r hr θ g v hv hampV hamp
  set Γ : ℝ := 3 * γ ^ (-(1 / 128) : ℝ) with hΓdef
  have hΓ : (3 : ℝ) ^ (s * ((mV i : ℝ) - k)) ≤ Γ := by
    have hn : mV i - k ≤ Nstar * h := by
      have h1 : ((j : ℤ) + 1) * h ≤ Nstar * h :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (Int.natCast_nonneg _)
      have := (hmV i).2
      omega
    have h' := fo_three_rpow_le hγ hγ1 hκ1.le hh hs.le (by omega) hsN hn
    refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left ?_ hs.le)) h'
    push_cast
    linarith only
  have H := Hc L' (xV i) (mV i) (hx i) (hmV i).1 (η i) (hη i) ν hν (hsymm i) σ hσ hsmall ς
    (hς.trans (min_le_right _ _)) hchain k hLk hk Γ hΓ r hr θ g v hv hampV hamp
  have hθ : 0 ≤ θ := by
    obtain ⟨-, -, ha, -⟩ := hampV
    exact le_trans (add_nonneg (mul_nonneg (inv_nonneg.2 hσ.le) (normalizedL2On_nonneg _ _))
      (mul_nonneg (Real.rpow_nonneg zero_le_three _) (foForcing_nonneg hσ.le ..))) ha
  set G : ℝ := γ ^ (-(1 / 128) : ℝ) with hG
  have hGς : 0 ≤ G * ς := mul_nonneg (Real.rpow_nonneg hγ.le _) hς0
  have hCc' : Cc ≤ C := (le_mul_of_one_le_right hCc.le
    (by linarith only [hj2r])).trans hCcC
  have hCθ : Cc * θ ≤ C * θ := mul_le_mul_of_nonneg_right hCc' hθ
  have h3 : Cc * θ * (1 + Γ * ς) ≤ C * θ * (1 + G * ς) := by
    have h1 : 1 + Γ * ς ≤ 3 * (1 + G * ς) := by
      rw [hΓdef, mul_assoc]
      linarith only
    have h2 : Cc * 3 ≤ C :=
      (mul_le_mul_of_nonneg_left (by linarith only [hj2r]) hCc.le).trans hCcC
    refine (mul_le_mul_of_nonneg_left h1 (mul_nonneg hCc.le hθ)).trans ?_
    refine le_of_eq_of_le (b := (Cc * 3) * θ * (1 + G * ς)) (by ring) ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hθ)
      (by linarith only [hGς])
  have hX : Cc * θ * (1 + ((mV i : ℝ) - L') + Γ * ς) ≤ C * θ * h * (1 + G * ς) := by
    have hn : (mV i : ℝ) - L' ≤ (j + 1) * h := by
      have : mV i - L' ≤ (j + 1) * h := by
        have := (hmV i).2
        omega
      exact_mod_cast this
    have h1 : 1 + ((mV i : ℝ) - L') + Γ * ς ≤ (j + 5) * (h * (1 + G * ς)) := by
      have h2 := le_mul_of_one_le_left hGς hh1r
      have h4 : 0 ≤ ((j : ℝ) + 2) * (h * (G * ς)) :=
        mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) hGς)
      rw [hΓdef, mul_assoc]
      linarith only [hn, h2, h4, hh1r]
    refine (mul_le_mul_of_nonneg_left h1 (mul_nonneg hCc.le hθ)).trans ?_
    refine le_of_eq_of_le (b := (Cc * (j + 5)) * θ * h * (1 + G * ς)) (by ring) ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCcC hθ) (Nat.cast_nonneg _)) (by linarith only [hGς])
  obtain ⟨H1, H2, H3⟩ := H
  refine ⟨H1.trans (ENNReal.ofReal_le_ofReal hCθ), H2.trans h3, fun y l hU hvU ↦ ?_⟩
  have H4 := H3 y l hU hvU
  exact ⟨H4.1.trans hX, fun hU' ↦ (H4.2 hU').trans (ENNReal.ofReal_le_ofReal hX)⟩

end AnomalousScaling.FirstOrder
