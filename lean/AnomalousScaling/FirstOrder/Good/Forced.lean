module

public import AnomalousScaling.FirstOrder.Defs.Lattice
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import AnomalousScaling.Frozen.Defs.affineSlope
public import AnomalousScaling.TwoLevel.ChainA.Boxes
public import Algsuperdiff.Section4.Support.Dirichlet
import AnomalousScaling.FirstOrder.Good.Chain
import AnomalousScaling.FirstOrder.Good.Cubes
import AnomalousScaling.FirstOrder.Good.Mean
import AnomalousScaling.FirstOrder.PropAB.Whole
import AnomalousScaling.Prelim.Compare.FaceGeometry

/-!
# Consequences of the good event: the forced solutions

AZ Lemma `l.fo.good`(c) (`sections/13-first-order.tex:203-208`, proof `13:221-225`) for one field
on one domain `V`: if the errors of the lattice cubes are at most `1` and their sums along chains
at most `S ≤ ε̄`, a solution in `H¹₀(V)` of a problem whose forcing has amplitude `θ` at the shell
`k` is bounded in terms of `θ`, `S`, a bound `Γ` of `3^{s(m_V-k)}` and `m_V - L'`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg)
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

/-- The amplitude bounds `𝖿(U;g)` for a cube of scale at most `k + 7`, `s ≤ 1/8`. -/
private theorem foGood_forcing_le {σ s θ : ℝ} (hσ : 0 < σ) (hs8 : s ≤ 1 / 8)
    {x : Vec d} {t k : ℤ} {g : Vec d → Vec d} (h : HasFoAmplitude σ s θ x t k g)
    (htk : t ≤ k + 7) : 0 ≤ θ ∧ foForcing σ s x t g ≤ 3 * θ := by
  obtain ⟨-, -, ha, -⟩ := h
  have h0 : 0 ≤ σ⁻¹ * normalizedL2On (cube x t) (fun y ↦ vecNorm (g y)) :=
    mul_nonneg (inv_nonneg.2 hσ.le) (normalizedL2On_nonneg _ _)
  have hf : 0 ≤ foForcing σ s x t g := foForcing_nonneg hσ.le ..
  have hθ : 0 ≤ θ := (add_nonneg h0 (mul_nonneg (Real.rpow_nonneg zero_le_three _) hf)).trans ha
  have h' := (le_add_of_nonneg_left h0).trans ha
  rw [Real.rpow_neg zero_le_three, inv_mul_le_iff₀ (Real.rpow_pos_of_pos three_pos _)] at h'
  refine ⟨hθ, h'.trans (mul_le_mul_of_nonneg_right ?_ hθ)⟩
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_).trans_eq (Real.rpow_one 3)
  have h7 : max ((t : ℝ) - k) 0 ≤ 7 := by
    refine max_le ?_ (by norm_num)
    have : (t : ℝ) ≤ k + 7 := by exact_mod_cast htk
    linarith only [this]
  have := mul_le_mul hs8 h7 (le_max_right _ _) (by norm_num : (0 : ℝ) ≤ 1 / 8)
  linarith only [this]

/-- **`l.fo.good`(c)** (`13:203-208`) for one field. -/
theorem foGood_forced (d : ℕ) [NeZero d] (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hs8 : s ≤ 1 / 8) :
    ∃ C εbar : ℝ, 0 < C ∧ 0 < εbar ∧ εbar ≤ 1 ∧ ∀ (L' : ℤ) (xV : Vec d) (mV : ℤ),
      (∃ w : Fin d → ℤ, xV = latticePt (L' - 2) w) → L' ≤ mV → ∀ η : CoeffField d,
      IsUniformlyElliptic (cube xV mV) η →
      ∀ ν : ℝ, 0 < ν → (∀ᵐ y ∂volume.restrict (cube xV mV), symmPart (η y) = ν • (1 : Mat d)) →
      ∀ σ : ℝ, 0 < σ →
      (∀ y l, IsFoLatticeCube L' xV mV y l → foError (s / 8) σ y l η ≤ 1) →
      ∀ S : ℝ, S ≤ εbar → (∀ (y : Vec d) (T : Finset ℤ),
        (∀ t ∈ T, IsFoLatticeCube L' xV mV y t) → ∑ t ∈ T, foError (s / 8) σ y t η ≤ S) →
      ∀ k : ℤ, L' < k → k ≤ mV → ∀ Γ : ℝ, (3 : ℝ) ^ (s * ((mV : ℝ) - k)) ≤ Γ →
      ∀ r : ℕ, r = 2 ∨ r = 3 → ∀ (θ : ℝ) (g : Vec d → Vec d) (v : H10Function (cube xV mV)),
      IsDivFormWeakSolutionOn η (cube xV mV) v.toH1Function g →
      HasFoAmplitude σ s θ xV mV k g →
      (∀ y l, IsFoInner r L' xV mV y l → HasFoAmplitude σ s θ y l k g) →
        ENNReal.ofReal (foEnergy σ ν (cube xV mV) v.toH1Function.grad) +
              foBbar s xV mV k v.toH1Function.toFun ≤ ENNReal.ofReal (C * θ) ∧
          (3 : ℝ) ^ (-mV) * normalizedL2On (cube xV mV) v.toH1Function.toFun ≤
            C * θ * (1 + Γ * S) ∧
          ∀ (y : Vec d) (l : ℤ), IsFoInner r L' xV mV y l →
            ∀ hv : MemLp v.toH1Function.toFun 2 (volume.restrict (cube y l)),
              let N := cubeOscillation (cube y l) l v.toH1Function.toFun +
                vecNorm (affineSlope (cube y l) (AnomalousScaling.TwoLevel.isBox_cube y l).affineDomain
                  (hv.toLp v.toH1Function.toFun)) +
                foEnergy σ ν (cube y l) v.toH1Function.grad
              N ≤ C * θ * (1 + ((mV : ℝ) - L') + Γ * S) ∧
                (IsFoInner (r - 1) L' xV mV y l →
                  ENNReal.ofReal N + foB s xV mV k y l v.toH1Function.toFun ≤
                    ENNReal.ofReal (C * θ * (1 + ((mV : ℝ) - L') + Γ * S))) := by
  have hs4 : s ≤ 1 / 4 := by linarith only [hs8]
  have hs2 : s ≤ 1 / 2 := by linarith only [hs8]
  have hs8' : 0 < s / 8 := by linarith only [hs]
  obtain ⟨Co, hCo, Ho⟩ := foGood_osc_solution d hs hs4
  obtain ⟨Cb, hCb, Hb⟩ := foGood_bbar d hs hs4
  obtain ⟨Cm, hCm, Hm⟩ := foGood_forcing_mean d hs hs2
  obtain ⟨Cp, εbar, hCp, hε, hε1, Hp⟩ := foGood_chain d hd hs hs8
  obtain ⟨Cw, hCw, Hw⟩ := fo_propagation_whole d hs hs4
  set K : ℝ := (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * (5 : ℕ)) with hK
  set Ke : ℝ := (3 : ℝ) ^ ((d : ℝ) / 2 * (3 : ℕ)) with hKe
  have hK0 : 0 < K := Real.rpow_pos_of_pos three_pos _
  have hKe0 : 0 < Ke := Real.rpow_pos_of_pos three_pos _
  set Kt : ℝ := (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * (2 : ℕ)) with hKt
  have hKt0 : 0 < Kt := Real.rpow_pos_of_pos three_pos _
  -- `A₁` bounds the chain part, `A₂` the energies of the inner cubes
  set A₁ : ℝ := Cp * (Kt * Cw + 1) with hA₁
  set A₂ : ℝ := A₁ + Ke * Cw with hA₂
  have hA₁0 : 0 < A₁ := by positivity
  have hA₂0 : 0 < A₂ := by positivity
  set C₁ : ℝ := Cw + Cb * (Cw + Cm) with hC₁
  set C₂ : ℝ := A₁ + A₂ with hC₂
  set C₃ : ℝ := K * (Co * (A₂ + Cw + 3)) with hC₃
  have hC₁0 : 0 < C₁ := by positivity
  have hC₂0 : 0 < C₂ := by positivity
  have hC₃0 : 0 < C₃ := by positivity
  refine ⟨C₁ + C₂ + C₃, εbar, by positivity, hε, hε1, ?_⟩
  intro L' xV mV hxV hLm η hη ν hν hsymm σ hσ hsmall S hS hchain k hLk hk Γ hΓ r hr θ g v hv
    hampV hamp
  have hVlat : IsFoLatticeCube L' xV mV xV mV := ⟨hLm, le_rfl, hxV, Set.Subset.rfl⟩
  have hVS : foError (s / 8) σ xV mV η ≤ S := by
    have h := hchain xV {mV} fun t ht ↦ by rwa [Finset.mem_singleton.1 ht]
    rwa [Finset.sum_singleton] at h
  have hS0 : 0 ≤ S := (foError_nonneg hs8' ..).trans hVS
  have hΓ0 : 0 ≤ Γ := (Real.rpow_nonneg zero_le_three _).trans hΓ
  have hgL : MemVectorL2 (cube xV mV) g := hampV.1
  have hgfin : fracSeminorm s (cube xV mV) g ≠ ∞ := hampV.2.1
  have hθ : 0 ≤ θ := by
    obtain ⟨-, -, ha, -⟩ := hampV
    exact le_trans (add_nonneg (mul_nonneg (inv_nonneg.2 hσ.le) (normalizedL2On_nonneg _ _))
      (mul_nonneg (Real.rpow_nonneg zero_le_three _) (foForcing_nonneg hσ.le ..))) ha
  have hcell : ∀ z ∈ cellIndex d k mV, foError (s / 8) σ (xV + latticePt k z) k η ≤ 1 :=
    fun z hz ↦ hsmall _ _ (foGood_lattice_cellIndex hVlat hLk.le hk hz)
  obtain ⟨hE, hL2⟩ := Hw xV mV k hk η hη ν hν hsymm σ hσ g θ hampV v hv hcell
  set w := v.toH1Function with hwdef
  set eV := foEnergy σ ν (cube xV mV) w.grad with heV
  have heV0 : 0 ≤ eV := foEnergy_nonneg ..
  have hL2' : (3 : ℝ) ^ (-mV) * normalizedL2On (cube xV mV) w.toFun ≤ Cw * θ * (1 + Γ * S) :=
    hL2.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul hΓ hVS (foError_nonneg hs8' ..) hΓ0)) (mul_nonneg hCw.le hθ))
  have hn : (0 : ℝ) ≤ (mV : ℝ) - L' := sub_nonneg.2 (by exact_mod_cast hLm)
  have hΓS : 0 ≤ Γ * S := mul_nonneg hΓ0 hS0
  set X : ℝ := θ * (1 + ((mV : ℝ) - L') + Γ * S) with hX
  have hX0 : 0 ≤ X := mul_nonneg hθ (by linarith only [hn, hΓS])
  have hθX : θ ≤ X := le_mul_of_one_le_right hθ (by linarith only [hn, hΓS])
  have hMV : cubeOscillation (cube xV mV) mV w.toFun ≤ Cw * X := by
    have : IsFiniteMeasure (volume.restrict (cube xV mV)) :=
      isFiniteMeasure_restrict.2 (compare_cube_domain xV mV).2.2.1
    have h : cubeOscillation (cube xV mV) mV w.toFun ≤
        (3 : ℝ) ^ (-mV) * normalizedL2On (cube xV mV) w.toFun := by
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (zpow_nonneg zero_le_three _)
      refine mul_le_mul_of_nonneg_left (foVariance_le ?_ w.memL2)
        (inv_nonneg.2 ENNReal.toReal_nonneg)
      rw [(compare_cube_domain xV mV).2.2.2]
      positivity
    refine (h.trans hL2').trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hθ) hCw.le
    linarith only [hn]
  -- the inner cubes
  have hr4 : r ≤ 4 := by omega
  have hinner : ∀ (y : Vec d) (l : ℤ), IsFoInner r L' xV mV y l →
      ∀ hvU : MemLp w.toFun 2 (volume.restrict (cube y l)),
      cubeOscillation (cube y l) l w.toFun +
          vecNorm (affineSlope (cube y l) (AnomalousScaling.TwoLevel.isBox_cube y l).affineDomain
            (hvU.toLp w.toFun)) ≤ A₁ * X ∧ foEnergy σ ν (cube y l) w.grad ≤ A₂ * X := by
    intro y l hU hvU
    have hUV := hU.1.2.2.2
    have htop : cube y (mV - 2) ⊆ cube xV mV := (hU.concentric hr4 hU.2.1 le_rfl).1.2.2.2
    have h := Hp L' xV mV η hη ν hν hsymm σ hσ hsmall S hS hchain r hr4 y l hU k hLk.le hk w g θ
      hv (fun t ht ↦ hamp y t (hU.concentric hr4 (Finset.mem_Icc.1 ht).1
        (Finset.mem_Icc.1 ht).2)) hvU
    dsimp only at h
    have hMtop : cubeOscillation (cube y (mV - 2)) (mV - 2) w.toFun ≤ Kt * (Cw * X) :=
      (foGood_oscillation_le htop (by omega) w.memL2).trans (mul_le_mul_of_nonneg_left hMV hKt0.le)
    have hW : (3 : ℝ) ^ (s * max (((mV - 2 : ℤ) : ℝ) - k) 0) ≤ Γ := by
      refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left (max_le ?_ ?_) hs.le)) hΓ
      · push_cast
        linarith only
      · exact sub_nonneg.2 (by exact_mod_cast hk)
    have hR : Cp * (cubeOscillation (cube y (mV - 2)) (mV - 2) w.toFun +
        θ * (1 + ((mV : ℝ) - L') + (3 : ℝ) ^ (s * max (((mV - 2 : ℤ) : ℝ) - k) 0) * S)) ≤
        A₁ * X := by
      have h2 : θ * (1 + ((mV : ℝ) - L') +
          (3 : ℝ) ^ (s * max (((mV - 2 : ℤ) : ℝ) - k) 0) * S) ≤ X :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right hW hS0)) hθ
      refine (mul_le_mul_of_nonneg_left (add_le_add hMtop h2) hCp.le).trans_eq ?_
      rw [hA₁]
      ring
    refine ⟨h.1.trans hR, ?_⟩
    rcases le_or_gt l (mV - 4) with hl | hl
    · refine ((h.2 hl).trans hR).trans (mul_le_mul_of_nonneg_right ?_ hX0)
      exact le_add_of_nonneg_right (mul_nonneg hKe0.le hCw.le)
    · refine ((foGood_energy_le σ ν hUV (by omega) w.grad_memVectorL2).trans
        (mul_le_mul_of_nonneg_left (hE.trans (mul_le_mul_of_nonneg_left hθX hCw.le))
          hKe0.le)).trans ?_
      rw [hA₂, add_mul, mul_assoc Ke]
      exact le_add_of_nonneg_left (mul_nonneg hA₁0.le hX0)
  have hCθ : ∀ a : ℝ, a ≤ C₁ + C₂ + C₃ → a * θ ≤ (C₁ + C₂ + C₃) * θ := fun a ha ↦
    mul_le_mul_of_nonneg_right ha hθ
  have hCwC₁ : Cw ≤ C₁ := le_add_of_nonneg_right (by positivity)
  have hle₁ : C₁ ≤ C₁ + C₂ + C₃ := by linarith only [hC₂0, hC₃0]
  refine ⟨?_, ?_, fun y l hU hvU ↦ ?_⟩
  · -- `𝖾(V;v) + B̄_v`
    have hL : L' < foPlus mV k := lt_min (by omega) (by omega)
    have hB := Hb xV mV k hk η hη ν hν hsymm σ hσ g hgL hgfin w hv (fun z hz ↦
      hsmall _ _ (foGood_lattice_foCentres hxV hL (min_le_right _ _) hz)) (Cm * θ)
      (mul_nonneg hCm.le hθ) (Hm σ θ hσ xV mV k hk g hampV)
    have hB' : foBbar s xV mV k w.toFun ≤ ENNReal.ofReal (Cb * ((Cw + Cm) * θ)) := by
      refine hB.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hCb.le))
      rw [add_mul]
      exact add_le_add hE le_rfl
    refine (add_le_add (ENNReal.ofReal_le_ofReal hE) hB').trans ?_
    rw [← ENNReal.ofReal_add (mul_nonneg hCw.le hθ)
      (mul_nonneg hCb.le (mul_nonneg (add_nonneg hCw.le hCm.le) hθ))]
    refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le (b := C₁ * θ) ?_ (hCθ _ hle₁))
    rw [hC₁]
    ring
  · exact hL2'.trans (mul_le_mul_of_nonneg_right (hCθ _ (hCwC₁.trans hle₁))
      (by linarith only [hΓS]))
  intro N
  rw [mul_assoc (C₁ + C₂ + C₃)]
  have hN : N ≤ C₂ * X := by
    obtain ⟨h1, h2⟩ := hinner y l hU hvU
    exact (add_le_add h1 h2).trans_eq (add_mul _ _ _).symm
  have hN0 : 0 ≤ N := add_nonneg (add_nonneg (mul_nonneg (zpow_nonneg zero_le_three _)
    (normalizedL2On_nonneg _ _)) (vecNorm_nonneg _)) (foEnergy_nonneg ..)
  refine ⟨hN.trans (mul_le_mul_of_nonneg_right (by linarith only [hC₁0, hC₃0]) hX0),
    fun hU' ↦ ?_⟩
  -- `B_v(U)`
  have hosc : ∀ (c : Vec d) (n : ℤ), IsFoLatticeCube L' xV mV c n →
      foOsc s c n w.toFun ≤
        ENNReal.ofReal (Co * (foEnergy σ ν (cube c n) w.grad + foForcing σ s c n g)) :=
    fun c n hc ↦ Ho xV mV η hη ν hν hsymm σ hσ g hgL hgfin w hv c n hc.2.2.2 (hsmall _ _ hc)
  have hr1 : r - 1 + 1 = r := by omega
  set b : ℝ := Co * (A₂ + Cw + 3) * X with hb
  have hsup := foGood_sup_le (r := r - 1) (by omega) hxV hU' hLk
    (X := fun c n ↦ foOsc s c n w.toFun) (A := ENNReal.ofReal K) (b := ENNReal.ofReal b)
    (fun c n c' n' hsub hsub' hn' ↦ foGood_osc_le hs.le hsub hn'
      (w.memL2.mono_measure (Measure.restrict_mono hsub' le_rfl)))
    (fun c n hc hnk ↦ by
      rw [hr1] at hc
      refine (hosc c n hc.1).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hb, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hCo.le
      have h1 := (hinner c n hc (w.memL2.mono_measure
        (Measure.restrict_mono hc.1.2.2.2 le_rfl))).2
      have h2 := (foGood_forcing_le hσ hs8 (hamp c n hc) (by omega)).2
      have h3 := mul_nonneg hCw.le hX0
      linarith only [h1, h2, h3, hθX])
    (fun hbig ↦ by
      refine (hosc xV mV hVlat).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hb, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hCo.le
      have h1 := hE.trans (mul_le_mul_of_nonneg_left hθX hCw.le)
      have h2 := (foGood_forcing_le hσ hs8 hampV hbig).2
      have h3 := mul_nonneg hA₂0.le hX0
      linarith only [h1, h2, h3, hθX])
  rw [← ENNReal.ofReal_mul hK0.le] at hsup
  have hb0 : 0 ≤ K * b := by
    rw [hb]
    positivity
  refine (add_le_add (ENNReal.ofReal_le_ofReal hN) hsup).trans ?_
  rw [← ENNReal.ofReal_add (mul_nonneg hC₂0.le hX0) hb0]
  refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le (b := (C₂ + C₃) * X) ?_
    (mul_le_mul_of_nonneg_right (by linarith only [hC₁0]) hX0))
  rw [hb, hC₃]
  ring

end AnomalousScaling.FirstOrder
