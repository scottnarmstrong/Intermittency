module

public import SpontaneousStochasticity.Perturb.LocalDepthApply
public import SpontaneousStochasticity.Perturb.SmoothData
public import SpontaneousStochasticity.Perturb.LoadProduct
import SpontaneousStochasticity.Perturb.SmoothLoad
import SpontaneousStochasticity.Perturb.GridTranslated
import SpontaneousStochasticity.Perturb.GridOscillation
import SpontaneousStochasticity.Perturb.SmallCubeArithmetic
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction

/-! # The perturbed estimate on one cube of the grid -/

public section

namespace SpontaneousStochasticity.Perturb

open Homogenization MeasureTheory Set Pairing CutoffRegularity Holdercut
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section5.Support (matFieldDiv)
open SpontaneousStochasticity.Classical
open scoped ENNReal NNReal Matrix.Norms.Elementwise

variable {d : ℕ} {gamma cstar : ℝ} {μ : ProbabilityMeasure (ShellSequence d)}

theorem perturb_oscillation_congr {U : Set (Vec d)} {u v : Vec d → ℝ}
    (h : u =ᵐ[volume.restrict U] v) :
    normalizedCubeOscillation U u = normalizedCubeOscillation U v := by
  have he : volumeAverage U u = volumeAverage U v := by
    unfold volumeAverage
    rw [integral_congr_ae h]
  unfold normalizedCubeOscillation normalizedL2On
  rw [he]
  congr 1
  unfold volumeAverage
  congr 1
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

/-- At fixed local depth and reference conductivities, combine the local
Hölder test with the recentered load and the oscillation comparison. -/
theorem perturb_small_cube_pair_bound [NeZero d] (hμ : ShellLaw d gamma cstar μ) (hγ : 0 < gamma)
    (hγcap : gamma ≤ 1 / 4) (ω : OmegaReg d gamma) (nu : {r : ℝ // 0 < r})
    (m : ℤ) (k : ℕ) (z y : Vec d) {ρ β Creg : ℝ} (hρ : 0 < ρ) (hρcap : ρ ≤ 7 / 8)
    (hβ : β ∈ Icc (0 : ℝ) (1 / 4)) (hC : 0 ≤ Creg)
    (Y M : ℕ) (hM : β * (M : ℝ) ≤ 1 / 4) (sign : Bool) :
    let j := m - (k : ℤ)
    let α := 1 - β
    let U := openCube z ((3 : ℝ) ^ (m + 2))
    let W := openCube z (ρ * (3 : ℝ) ^ (m + 2))
    let Q := openCube y ((3 : ℝ) ^ j)
    let V := openCube y ((3 : ℝ) ^ (j - 1))
    let sM := (effectiveDiffusivity μ hμ m nu : ℝ)
    let sJ := (effectiveDiffusivity μ hμ j nu : ℝ)
    let a : CoeffField d := fun x => (nu : ℝ) • (1 : Mat d) +
      (if sign then (1 : ℝ) else -1) • Blocks.retainedShellSum m ∅ ∅ ω.1 x
    Q ⊆ W →
    localCutoffDepth hμ nu α Creg j m y ω.1 ≤ ((Y + M * k : ℕ) : ℕ∞) →
    sM / sJ ≤ (5 / 3 : ℝ) * (3 : ℝ) ^ (gamma * (k : ℝ)) →
    ∀ {h : CoeffField d} {g : Vec d → Vec d} {u : H1Function U},
    ContDiffOn ℝ 1 h (closure U) →
    (∃ J : ℝ≥0, LipschitzOnWith J (fderivWithin ℝ h (closure U)) (closure U)) →
    (∀ x ∈ closure U, matTranspose (h x) = -h x) →
    ContinuousOn g (closure U) →
    pairingHolderSeminormOn U α (HilbertVec.ofVec ∘ g) < ∞ →
    IsDivFormWeakSolutionOn (fun x => a x + h x) U u g →
    ∀ {v : Vec d → ℝ}, ContinuousOn v U → v =ᵐ[volume.restrict U] u.toFun →
    pairingHolderSeminormOn W α v < ∞ →
    let Z := (3 : ℝ) ^ (β * (Y : ℝ))
    let H := perturbSize m z sM h
    let L := (3 : ℝ) ^ (-m) * normalizedCubeOscillation U v
    let G := sM⁻¹ * (3 : ℝ) ^ (α * (m : ℝ)) *
      (pairingHolderSeminormOn U α (HilbertVec.ofVec ∘ g)).toReal
    let Ψ := (3 : ℝ) ^ (-β * (m : ℝ)) * (pairingHolderSeminormOn W α v).toReal
    ∀ x ∈ V, ∀ t ∈ V,
      (3 : ℝ) ^ (-β * (m : ℝ)) * |v x - v t| ≤
        Creg * max ((3 : ℝ) ^ (d : ℝ)) ((d : ℝ) ^ (4 : ℕ) * (5 / 3)) * Z *
          ((3 : ℝ) ^ ((5 / 4 + (d : ℝ) / 2) * (k : ℝ)) * L + G +
            (3 : ℝ) ^ (-(k : ℝ) / 2) * H * Ψ) * euclideanDist x t ^ α := by
  intro j α U W Q V sM sJ a hQW hN hratio h g u hh hLip hskew hgc hg hu v hvc hva hvH Z H L G Ψ
  have hα : α ∈ Icc (1 / 2 : ℝ) 1 :=
    ⟨by dsimp [α]; linarith only [hβ.2], sub_le_self _ hβ.1⟩
  have hαpos : 0 < α := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hα.1
  have hsM : 0 < sM := (effectiveDiffusivity μ hμ m nu).2
  have hsJ : 0 < sJ := (effectiveDiffusivity μ hμ j nu).2
  have hU : IsOpen U := by
    change IsOpen (openCube z ((3 : ℝ) ^ (m + 2)))
    rw [openCube_eq_supBall _ (by positivity)]
    exact Metric.isOpen_ball
  have hQ : IsOpen Q := by
    change IsOpen (openCube y ((3 : ℝ) ^ j))
    rw [openCube_eq_supBall _ (by positivity)]
    exact Metric.isOpen_ball
  have hQc : IsCompact (closure Q) := localDepth_isCompact_closure j y
  have hWU : closure W ⊆ U :=
    perturb_cube_closure_subset z (by positivity) (mul_lt_of_lt_one_left (by positivity)
      (hρcap.trans_lt (by norm_num)))
  have hQU : Q ⊆ U := hQW.trans (subset_closure.trans hWU)
  have hQcl : closure Q ⊆ U := (closure_mono hQW).trans hWU
  have hVQ : V ⊆ Q := perturb_cube_mono y (zpow_le_zpow_right₀ (by norm_num) (by omega))
  let : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hQc.isBounded.subset subset_closure |>.measure_lt_top⟩
  let w := u.restrict hQ hQU
  have hwval : w.toFun = u.toFun := rfl
  have hvQ : v =ᵐ[volume.restrict Q] w.toFun := by
    rw [hwval]
    exact ae_restrict_of_ae_restrict_of_subset hQU hva
  have hvQ₂ : MemLp v 2 (volume.restrict Q) := MemLp.ae_eq hvQ.symm w.memL2
  have hA : ∀ i j, MemLpOn Q ∞ (fun x => a x i j) := by
    intro i l
    let c : ℝ := if sign then 1 else -1
    have hc₀ : Continuous (fun x => c • Blocks.retainedShellSum m ∅ ∅ ω.1 x) := by
      change Continuous (c • (fun x => Blocks.retainedShellSum m ∅ ∅ ω.1 x))
      exact (Blocks.retainedShellSum m ∅ ∅ ω.1).continuous.const_smul c
    have hc : Continuous a := continuous_const.add hc₀
    exact perturb_memLp_top_of_continuousOn_closure hQ.measurableSet hQc
      ((continuous_apply l).comp ((continuous_apply i).comp hc)).continuousOn
  have hgQ : MemVectorL2 Q g := by
    apply MemLp.of_eval
    intro i
    exact (perturb_memLp_top_of_continuousOn_closure hQ.measurableSet hQc
      ((continuousOn_pi.mp hgc i).mono (hQcl.trans subset_closure))).mono_exponent le_top
  let g' (x : Vec d) := g x + (v x - volumeAverage Q v) • matFieldDiv h x
  have hweak : IsDivFormWeakSolutionOn a Q w g' :=
    perturb_recenter_smooth_load hU hQ hQc hQcl hh (fun x hx => hskew x (subset_closure hx))
      hA hgQ (isDivFormWeakSolutionOn_restrict hQ hQU hu) hvQ (volumeAverage Q v)
  have ⟨hD, hJ⟩ := perturb_smooth_derivatives hLip
  let P := (pairingHolderSeminormOn W α v).toReal
  let S := (pairingHolderSeminormOn U α (HilbertVec.ofVec ∘ g)).toReal
  have hP : 0 ≤ P := ENNReal.toReal_nonneg
  have hS : 0 ≤ S := ENNReal.toReal_nonneg
  have hH : 0 ≤ H := perturb_size_nonneg hsM.le hLip
  have hload :=
    perturb_load_product (show j ≤ m by dsimp [j]; omega) z y hsM hα hQU hh hD hJ
      (hvQ₂.integrable one_le_two) hP hS
      (fun x hx t ht => by simpa only [Real.norm_eq_abs] using
        perturb_pair_norm_le hvH (hQW hx) (hQW ht))
      (fun x hx t ht => perturb_pair_norm_le hg (hQU hx) (hQU ht))
  have hg' : holdercutDataSeminorm Q g' < ∞ := hload.trans_lt ENNReal.ofReal_lt_top
  have hraw := ENNReal.toReal_mono ENNReal.ofReal_ne_top hload
  rw [ENNReal.toReal_ofReal (by positivity)] at hraw
  have hj : (j : ℝ) = (m : ℝ) - (k : ℝ) := by
    dsimp [j]
    push_cast
    rfl
  have hscaled_load :
      sJ⁻¹ * (3 : ℝ) ^ (3 * (j : ℝ) / 2) * (holdercutDataSeminorm Q g').toReal ≤
        ((d : ℝ) ^ (4 : ℕ) * (5 / 3)) * (3 : ℝ) ^ (gamma * (k : ℝ)) * (3 : ℝ) ^ (j : ℝ) *
          (3 : ℝ) ^ (-α * (k : ℝ)) * (G + H * Ψ) := by
    have hm : (3 : ℝ) ^ (-m) = (3 : ℝ) ^ (-(m : ℝ)) := by
      rw [← Real.rpow_intCast, Int.cast_neg]
    refine (mul_le_mul_of_nonneg_left hraw (by positivity)).trans ?_
    have he := perturb_load_rescale (m : ℝ) (k : ℝ) β sM sJ ((d : ℝ) ^ (4 : ℕ)) S H P hsM
    dsimp only at he
    change sJ⁻¹ * (3 : ℝ) ^ (3 * (j : ℝ) / 2) *
      ((d : ℝ) ^ (4 : ℕ) * (3 : ℝ) ^ ((α - 1 / 2) * (j : ℝ)) *
        (S + sM * (3 : ℝ) ^ (-m) * H * P)) ≤ _
    rw [hm, hj, he]
    change (d : ℝ) ^ (4 : ℕ) * (sM / sJ) * (3 : ℝ) ^ ((m : ℝ) - (k : ℝ)) *
      (3 : ℝ) ^ (-α * (k : ℝ)) * (G + H * Ψ) ≤ _
    rw [mul_assoc ((d : ℝ) ^ (4 : ℕ)) (5 / 3)]
    gcongr
  have hosc := perturb_cube_oscillation_restrict (a := j) (b := m + 2) hQU u.memL2
  rw [perturb_oscillation_congr hva.symm] at hosc
  have hoscale : normalizedCubeOscillation Q w.toFun ≤
      (3 : ℝ) ^ ((d : ℝ) / 2 * ((k : ℝ) + 2)) * ((3 : ℝ) ^ (m : ℝ) * L) := by
    rw [hwval]
    have he : ((m + 2 : ℤ) : ℝ) - (j : ℝ) = (k : ℝ) + 2 := by rw [hj]; push_cast; ring
    rw [he] at hosc
    have hL : (3 : ℝ) ^ (m : ℝ) * L = normalizedCubeOscillation U v := by
      dsimp only [L]
      rw [Real.rpow_intCast, zpow_neg, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    rw [hL]
    exact hosc
  intro x hx t ht
  have hpair := perturb_local_depth_holder hμ hγ ω nu ⟨hαpos, hα.2⟩ hC j m y (Y + M * k)
    hN sign hg' hweak (hvc.mono (hVQ.trans hQU)) (ae_restrict_of_ae_restrict_of_subset hVQ hvQ)
    x hx t ht
  have hNcast : ((Y + M * k : ℕ) : ℝ) = (Y : ℝ) + (M : ℝ) * (k : ℝ) := by push_cast; rfl
  rw [hNcast, show 1 - α = β by dsimp [α]; ring] at hpair
  unfold holdercutEstimateDatum at hpair
  exact perturb_small_cube_arithmetic (m := (m : ℝ)) (k := (k : ℝ)) (β := β)
    (D := (d : ℝ) ^ (4 : ℕ) * (5 / 3)) (L := L) (G := G) (H := H) (Ψ := Ψ)
    (Oq := normalizedCubeOscillation Q w.toFun)
    (Fq := sJ⁻¹ * (3 : ℝ) ^ (3 * (j : ℝ) / 2) * (holdercutDataSeminorm Q g').toReal)
    (Nat.cast_nonneg _) hβ.1 hM hγcap hC (by positivity)
    (mul_nonneg (by positivity) (normalizedL2On_nonneg _ _))
    (by dsimp [G]; positivity) hH (by dsimp [Ψ]; positivity)
    (Real.rpow_nonneg (euclideanDist_nonneg _ _) _)
    hoscale (by rw [← hj]; exact hscaled_load) (by rw [← hj]; exact hpair)

end SpontaneousStochasticity.Perturb
