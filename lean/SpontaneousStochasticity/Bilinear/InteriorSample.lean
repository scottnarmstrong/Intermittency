module

public import SpontaneousStochasticity.Bilinear.InteriorRegularity
public import SpontaneousStochasticity.Bilinear.InteriorLoad
public import SpontaneousStochasticity.Bilinear.ScaledSample
public import SpontaneousStochasticity.ABKHomogenization.UpperShellSize
import SpontaneousStochasticity.ABKHomogenization.Homogenization
import SpontaneousStochasticity.Bilinear.CutoffDatum
import SpontaneousStochasticity.Bilinear.InteriorScales
import SpontaneousStochasticity.Bilinear.RecenteredNorm
import SpontaneousStochasticity.Perturb.SmoothLoad
import SpontaneousStochasticity.Perturb.HolderCalculus
import SpontaneousStochasticity.Resolvent.Killed.Stream
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.PenalizedBoundaryComparison
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Normalizations of the signed killed solutions on an interior cell -/

public section

namespace SpontaneousStochasticity.Bilinear

open ABKHomogenization Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section5.Support DivergenceFormProcess.Form
open CutoffRegularity Homogenization Holdercut MeasureTheory Pairing Perturb Resolvent Set
open scoped ENNReal Matrix.Norms.Elementwise

private theorem cube_sub_same_center {d : ℕ} (z : Vec d) {m n : ℤ} (hmn : m ≤ n) :
    openCube z ((3 : ℝ) ^ m) ⊆ openCube z ((3 : ℝ) ^ n) := by
  rw [Classical.openCube_eq_supBall _ (by positivity), Classical.openCube_eq_supBall _ (by positivity)]
  exact Metric.ball_subset_ball
    (div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hmn) (by norm_num))

/-- Obtain the two signed cell pairs with the centered cutoff loads,
continuous representatives, and the normalization bound of
sections/06-rate.tex:392 on their common regularity event. -/
theorem bilinear_interior_sample (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar Creg : ℝ) (hcs : 0 < cstar)
    (hreg : Interfaces.Common.isCutoffPairingRegularityConstant d cstar Creg) :
    ∃ (kC : ℕ) (C1 gamma0 : ℝ), 0 < gamma0 ∧ ∃ hcap : gamma0 ≤ 1 / 32,
      ∀ (γ : ℝ) (hγ : 0 < γ) (hsmall : γ ≤ gamma0) (M : ℕ) (lam : Ioi (0 : ℝ)),
        ∃ C : ℝ, 0 < C ∧
          ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
            (ν : Ioi (0 : ℝ)) (n : ℤ) (z : Vec d),
            let β := Creg * Real.sqrt γ
            let R := (3 : ℝ) ^ M
            let Q := openCube (0 : Vec d) R
            let W := openCube z ((3 : ℝ) ^ (n + 2))
            let U := openCube z ((3 : ℝ) ^ (n + 1))
            let σ := (effectiveDiffusivity P hP n ν : ℝ)
            let X := literalCutoffDepth hP ν C1 (1 - β) kC (n + 2) z
            let hg := And.intro hγ (hsmall.trans hcap)
            n + 2 ≤ (M : ℤ) → W ⊆ Q →
            Measurable X ∧
            (∀ l : ℕ, P.toMeasure {j | l ≤ X j} ≤
              ENNReal.ofReal (Creg * Real.exp (-Creg * ((l : ℝ) - Creg)))) ∧
            ∀ᵐ j ∂P.toMeasure, ∃ hj : j ∈ OmegaReg d γ,
              let κ := Cutoff.cutoff n (Gauge.cutoffSampleOfOmegaReg hγ ⟨j, hj⟩)
              let H := (upperShellSize ⟨j, hj⟩ n z).toReal
              ∀ (adjoint : Bool) (f : ScalarL2 Q), MemLp f ∞ (volume.restrict Q) →
                let j' := if adjoint then ShellField.negateSequence j else j
                let u := killedResolventOnSamples hg j' 0 R ν.property lam.property.le f
                ∃ (v : H1Function U) (F : Vec d → Vec d),
                  (ZeroTraceSobolev.gradient u : Vec d → HilbertVec d) =ᵐ[volume.restrict U]
                    HilbertVec.ofVec ∘ v.grad ∧
                  ContinuousOn v.toFun (closure U) ∧ ContinuousOn F (closure U) ∧
                  IsDivFormWeakSolutionOn (fun x => (ν : ℝ) • (1 : Mat d) +
                    (if adjoint then (-1 : ℝ) else 1) • κ x) U v F ∧
                  holderPairNorm n β σ U v.toFun F ≤ ENNReal.ofReal
                    (C * (1 + H / σ) * (3 : ℝ) ^ (β * (X j : ℝ)) * ((3 : ℝ) ^ n)⁻¹ *
                      lpNorm f ∞ (volume.restrict Q)) := by
  have hCreg : 1 ≤ Creg := by obtain ⟨_, _, _, _, _, hCreg, _⟩ := hreg; exact hCreg
  have hCreg' : 0 < Creg := zero_lt_one.trans_le hCreg
  obtain ⟨kC, C1, gR, hgR, gRcap, hβcap, htests⟩ := bilinear_parent_regularity d cstar Creg hreg
  obtain ⟨gD, hgD, _, hD⟩ := effectiveDiffusivity_scaling_and_size d cstar hcs
  obtain ⟨C₀, hC₀, hload⟩ := bilinear_scaled_sample_load d hd
  let g0 := min gR gD
  refine ⟨kC, C1, g0, lt_min hgR hgD, (min_le_left _ _).trans gRcap, ?_⟩
  intro γ hγ hsmall M lam
  have hsmallR := hsmall.trans (min_le_left gR gD)
  have hsmallD := hsmall.trans (min_le_right gR gD)
  have hγcap : γ ≤ 1 / 32 := hsmallR.trans gRcap
  have hγlt : γ < 1 := hγcap.trans_lt (by norm_num)
  let β := Creg * Real.sqrt γ
  let α := 1 - β
  have hβ : 0 < β := mul_pos hCreg' (Real.sqrt_pos.2 hγ)
  have hβ₁ : β ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsmallR) hCreg'.le).trans hβcap
  have hα : 0 < α := by dsimp only [α]; linarith only [hβ₁]
  have hγα : γ ≤ α := by dsimp only [α]; linarith only [hβ₁, hγcap]
  let R := (3 : ℝ) ^ M
  let A := 1 / 2 * Real.sqrt (cstar / γ)
  have hA : 0 < A := by dsimp only [A]; positivity
  have hR : 0 < R := pow_pos (by norm_num) _
  let G₁ := C₀ * (3 : ℝ) ^ ((M : ℝ) / 2)
  let G₂ := C₀ * R / (β * (3 : ℝ) ^ (α * (M : ℝ)))
  let B₁ := (lam : ℝ)⁻¹ + A⁻¹ * (3 : ℝ) ^ ((3 / 2 - γ) * (M : ℝ)) * G₁
  let B₂ := A⁻¹ * (3 : ℝ) ^ ((α - γ) * (M : ℝ)) * G₂ * R
  let K := (d : ℝ) ^ 2 + 3 * (d : ℝ) ^ 6
  let C := Creg * B₁ * (1 + K) + B₂
  have hlam : 0 < (lam : ℝ) := lam.property
  have hG₁ : 0 ≤ G₁ := by dsimp only [G₁]; positivity
  have hG₂ : 0 ≤ G₂ := by dsimp only [G₂]; positivity
  have hB₁ : 0 < B₁ := by dsimp only [B₁]; positivity
  have hB₂ : 0 ≤ B₂ := by dsimp only [B₂]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hC : 0 < C := add_pos_of_pos_of_nonneg (by positivity) hB₂
  refine ⟨C, hC, ?_⟩
  intro P hP ν n z β' R' Q W U σ X hg hn hWsub
  obtain ⟨hXm, hXt, hae⟩ := htests hP hsmallR n z ν
  refine ⟨hXm, hXt, ?_⟩
  filter_upwards [hae] with j hj
  obtain ⟨hj, hparent⟩ := hj
  refine ⟨hj, ?_⟩
  intro κ H adjoint f hf j' u
  let jreg : OmegaReg d γ := ⟨j, hj⟩
  let b := if adjoint then killedNegateSample jreg else jreg
  obtain ⟨u₀, g, hu₀, hum, hsup, _, hweak, hgc, hGhalf, hGalpha, hhalf, halpha⟩ :=
    hload hg b M ν lam β hβ (hβ₁.trans_lt (by norm_num)) f hf
  let F₀ := lpNorm f ∞ (volume.restrict Q)
  have hF₀ : 0 ≤ F₀ := lpNorm_nonneg
  have hsub : U ⊆ W := cube_sub_same_center z (by omega)
  have hUsub := hsub.trans hWsub
  have hU : IsOpen U := by
    change IsOpen (openCube z ((3 : ℝ) ^ (n + 1)))
    rw [Classical.openCube_eq_supBall _ (by positivity)]
    exact Metric.isOpen_ball
  have hW : IsOpen W := by
    change IsOpen (openCube z ((3 : ℝ) ^ (n + 2)))
    rw [Classical.openCube_eq_supBall _ (by positivity)]
    exact Metric.isOpen_ball
  let t : ℝ := if adjoint then -1 else 1
  let h : CoeffField d := fun x => t • upperShellField jreg n z x
  let a := (3 : ℝ) ^ n
  have ha : 0 < a := zpow_pos (by norm_num) _
  have hfull : IsDivFormWeakSolutionOn (fun x => (ν : ℝ) • (1 : Mat d) +
      t • anchoredStream hg jreg x) Q u₀.toH1Function g := by
    cases adjoint
    · simpa only [b, t, Bool.false_eq_true, ite_false, one_smul] using hweak
    · simpa only [b, t, ite_true, neg_one_smul, killed_anchoredStream_negate] using hweak
  let w := u₀.toH1Function.restrict hW hWsub
  let σW := (effectiveDiffusivity P hP (n + 2) ν : ℝ)
  obtain ⟨hgW, hdatum⟩ := bilinear_restricted_holder_datum (n + 2) z
    (effectiveDiffusivity P hP (n + 2) ν).property (mul_nonneg (inv_nonneg.mpr hlam.le) hF₀)
    hum hsup hGhalf hhalf hWsub
  obtain ⟨v, hvg, hva, hvc, hPnorm⟩ := hparent adjoint g w hgW
    (isDivFormWeakSolutionOn_restrict hW hWsub hfull)
  let P₀ := pairingHolderSeminormOn U α v.toFun
  let G₀ := pairingHolderSeminormOn U α (HilbertVec.ofVec ∘ g)
  let T := (3 : ℝ) ^ (β * (X j : ℝ))
  have hT : 1 ≤ T := Real.one_le_rpow (by norm_num) (mul_nonneg hβ.le (Nat.cast_nonneg _))
  have hP₀ : P₀ < ∞ := by
    by_contra! h
    have he := top_unique h
    change ENNReal.ofReal ((3 : ℝ) ^ (-β * (n : ℝ))) * P₀ ≤ _ at hPnorm
    rw [he, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))] at hPnorm
    exact ENNReal.ofReal_ne_top (top_unique hPnorm)
  have hGle : G₀ ≤ pairingHolderSeminormOn (closure Q) α (HilbertVec.ofVec ∘ g) :=
    perturb_holder_mono (hUsub.trans subset_closure)
  have hG₀ := hGle.trans_lt hGalpha
  have hGa : G₀.toReal ≤ G₂ * F₀ := (ENNReal.toReal_mono hGalpha.ne hGle).trans halpha
  have hlo (l : ℤ) := (hD γ hγ hsmallD P hP l ν).2.2.2.1
  have hdatum' : holdercutEstimateDatum (n + 2) z σW w.toFun g ≤ B₁ * F₀ := by
    have hh := bilinear_diffusivity_weight_le hA hn (show γ ≤ (3 / 2 : ℝ) by linarith only [hγcap])
      (hlo (n + 2))
    rw [show (3 : ℝ) * (↑(n + 2) : ℝ) / 2 = 3 / 2 * (↑(n + 2) : ℝ) by ring] at hdatum
    have ht := mul_le_mul_of_nonneg_right hh (mul_nonneg hG₁ hF₀)
    refine hdatum.trans ((add_le_add le_rfl ht).trans_eq ?_)
    change (lam : ℝ)⁻¹ * F₀ + (A⁻¹ * (3 : ℝ) ^ ((3 / 2 - γ) * (M : ℝ))) * (G₁ * F₀) =
      B₁ * F₀
    dsimp only [B₁]
    ring
  have hPw : ENNReal.ofReal ((3 : ℝ) ^ (-β * (n : ℝ))) * P₀ ≤
      ENNReal.ofReal (Creg * T * a⁻¹ * (B₁ * F₀)) :=
    hPnorm.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hdatum' (by positivity)))
  let ℓ (x : Vec d) := g x + (v.toFun x - volumeAverage U v.toFun) • matFieldDiv h x
  have hcg : ContinuousOn g (closure U) := hgc.mono (closure_mono hUsub)
  have hℓ : ContinuousOn ℓ (closure U) := by
    have hh : ContDiff ℝ 1 h := ((upperShellField_contDiff hγlt jreg n z).of_le (by norm_num)).const_smul t
    have hc : Continuous (matFieldDiv h) :=
      continuous_pi fun i => continuous_matFieldDiv_apply (fun p q => contDiff_pi.mp (contDiff_pi.mp hh p) q) i
    exact hcg.add ((hvc.sub continuousOn_const).smul hc.continuousOn)
  have hUdom := killed_openCube_domain z ((3 : ℝ) ^ (n + 1))
  let : IsFiniteMeasure (volume.restrict U) := hUdom.isFiniteMeasure_restrict_volume
  have hmem : MemVectorL2 U g := by
    exact (perturb_memLp_top_of_continuousOn_closure hU.measurableSet
      hUdom.isBoundedDomain.isBounded.isCompact_closure hcg).mono_exponent le_top
  have hloc := bilinear_interior_load hg jreg n z ν adjoint u₀.toH1Function g hUsub
    v.toFun hva hmem hfull
  have hcut : IsDivFormWeakSolutionOn (fun x => (ν : ℝ) • (1 : Mat d) + t • κ x) U v ℓ := by
    intro φ
    rw [hvg]
    exact hloc φ
  have hclass : u = ZeroTraceSobolev.ofH10Function u₀ := by
    have hneg : ShellField.negateSequence j ∈ OmegaReg d γ := (killedNegateSample jreg).property
    rw [hu₀]
    cases adjoint <;>
      simp [u, j', b, killedResolventOnSamples, hj, hneg, killedNegateSample, jreg, R']
  refine ⟨v, ℓ, ?_, hvc, hℓ, hcut, ?_⟩
  · rw [hclass, ZeroTraceSobolev.gradient_ofH10Function, hvg]
    exact u₀.toH1Function.coeFn_gradToHilbertVectorL2.filter_mono
      (ae_mono (Measure.restrict_mono hUsub le_rfl))
  · refine (bilinear_recentered_pair_norm hγlt jreg n z hβ.le (hβ₁.trans_lt (by norm_num))
      (effectiveDiffusivity P hP n ν).property adjoint v.toFun g
      (show Integrable v.toFun (volume.restrict U) from v.memL2.integrable one_le_two) hP₀ hG₀).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hPr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hPw
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at hPr
    have hH : 0 ≤ H / σ :=
      div_nonneg ENNReal.toReal_nonneg (effectiveDiffusivity P hP n ν).property.le
    have hp := mul_le_mul_of_nonneg_right hPr (show 0 ≤ 1 + K * (H / σ) by positivity)
    have hK' : 1 + K * (H / σ) ≤ (1 + K) * (1 + H / σ) := by
      nlinarith only [hK, hH]
    have hP' := hp.trans (mul_le_mul_of_nonneg_left hK' (by positivity))
    have hs := bilinear_diffusivity_weight_le hA (show n ≤ (M : ℤ) by omega) hγα (hlo n)
    have hG' := mul_le_mul hs hGa ENNReal.toReal_nonneg (by positivity)
    have hRa : 1 ≤ R * a⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div₀ ha]
      dsimp only [a, R]
      rw [← zpow_natCast]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hRest : 1 ≤ R * a⁻¹ * T * (1 + H / σ) := by
      have h := hRa.trans (le_mul_of_one_le_right (zero_le_one.trans hRa) hT)
      exact h.trans (le_mul_of_one_le_right (zero_le_one.trans h) (le_add_of_nonneg_right hH))
    have hG'' : _ ≤ B₂ * a⁻¹ * T * (1 + H / σ) * F₀ := hG'.trans
      ((le_mul_of_one_le_right
        (show 0 ≤ (A⁻¹ * (3 : ℝ) ^ ((α - γ) * (M : ℝ))) * (G₂ * F₀) by positivity) hRest).trans_eq
        (by dsimp only [B₂]; ring))
    have hfinal := add_le_add hP' hG''
    rw [show 1 + K * H / σ = 1 + K * (H / σ) by ring]
    refine hfinal.trans_eq ?_
    change Creg * T * a⁻¹ * (B₁ * F₀) * ((1 + K) * (1 + H / σ)) +
      B₂ * a⁻¹ * T * (1 + H / σ) * F₀ = C * (1 + H / σ) * T * a⁻¹ * F₀
    dsimp only [C]
    ring

end SpontaneousStochasticity.Bilinear
