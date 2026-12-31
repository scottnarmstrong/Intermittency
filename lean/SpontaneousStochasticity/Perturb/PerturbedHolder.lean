module

public import SpontaneousStochasticity.Perturb.Depth
public import SpontaneousStochasticity.Interfaces.Common
public import SpontaneousStochasticity.Perturb.Size
public import SpontaneousStochasticity.Pairing.Basic
public import SpontaneousStochasticity.Blocks.RetainedSums
public import SpontaneousStochasticity.Classical.CampanatoAverages
import SpontaneousStochasticity.Perturb.PerturbedStep
import SpontaneousStochasticity.Perturb.DepthTail
import SpontaneousStochasticity.Perturb.HolderCalculus
import SpontaneousStochasticity.Perturb.SmoothData
import SpontaneousStochasticity.Perturb.Radius
import SpontaneousStochasticity.Perturb.SchauderSeed
import SpontaneousStochasticity.Perturb.GridTranslated
import SpontaneousStochasticity.Provider.OmegaRegProperties
import SpontaneousStochasticity.Shell.Actions
import SpontaneousStochasticity.Blocks.FieldSymmetry

/-! # The Hölder estimate under a smooth skew perturbation -/

public section

namespace SpontaneousStochasticity.Perturb

open Homogenization MeasureTheory Set Filter Pairing
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open SpontaneousStochasticity.Classical
open scoped ENNReal NNReal Matrix.Norms.Elementwise

private theorem perturb_inner_window (d : ℕ) (z : Vec d) (m : ℤ) :
    openCube z ((1 / 3) * (3 : ℝ) ^ (m + 2)) = openCube z ((3 : ℝ) ^ (m + 1)) := by
  have he : (3 : ℝ) ^ (m + 2) = (3 : ℝ) ^ (m + 1) * 3 := by
    rw [show m + 2 = m + 1 + 1 by omega, zpow_add_one₀ (by norm_num)]
  rw [he, show (1 / 3 : ℝ) * ((3 : ℝ) ^ (m + 1) * 3) = (3 : ℝ) ^ (m + 1) by ring]

/-- The Hölder estimate at every fixed translated center, conditional on
e.fixed.cutoff.scalar.comparison, copied from
SpontaneousStochasticity.Composite.cutoff_effectiveDiffusivity_comparison.
The common event is chosen before either sign, the perturbation, or the
weak solution. -/
theorem perturbed_holder_cond
    (hcomparison :
      ∀ (d : ℕ) (cstar : ℝ), 0 < cstar →
        ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
          ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
            ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
              (m : ℤ) (ν : {v : ℝ // 0 < v}) (l : ℕ),
              (3 / 5 : ℝ) * (effectiveDiffusivity P hP m ν : ℝ) ≤
                (effectiveDiffusivity P hP (m + (l : ℤ)) ν : ℝ) ∧
              (effectiveDiffusivity P hP (m + (l : ℤ)) ν : ℝ) ≤
                (5 / 3 : ℝ) * (3 : ℝ) ^ (γ * (l : ℝ)) * (effectiveDiffusivity P hP m ν : ℝ)) :
    ∀ (d : ℕ) [NeZero d] (cstar : ℝ), 0 < cstar →
      ∀ Creg : ℝ, Interfaces.Common.isCutoffPairingRegularityConstant d cstar Creg →
      ∃ γ₀ C : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
        Creg * Real.sqrt γ₀ ≤ 1 / 4 ∧ 0 < C ∧
        ∀ (gamma : ℝ), 0 < gamma → gamma ≤ γ₀ →
          ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
            (m : ℤ) (nu : {v : ℝ // 0 < v}) (z : Vec d),
            let s := (effectiveDiffusivity P hP m nu : ℝ)
            let β := Creg * Real.sqrt gamma
            let U := openCube z ((3 : ℝ) ^ (m + 2))
            let V := openCube z ((3 : ℝ) ^ (m + 1))
            ∀ᵐ ω ∂P.toMeasure,
              let Y := perturbDepth hP nu Creg m (ShellField.translateSequence z ω)
              ω ∈ OmegaReg d gamma ∧ Y < ⊤ ∧
              ∀ (sign : Bool) (h : CoeffField d) (g : Vec d → Vec d) (u : H1Function U),
                let Dh := fderivWithin ℝ h (closure U)
                ContDiffOn ℝ 1 h (closure U) →
                (∃ J : ℝ≥0, LipschitzOnWith J Dh (closure U)) →
                (∀ x ∈ closure U, matTranspose (h x) = -h x) →
                ContinuousOn g (closure U) →
                pairingHolderSeminormOn (closure U) (1 - β) (HilbertVec.ofVec ∘ g) < ∞ →
                IsDivFormWeakSolutionOn
                  (fun x => nu.1 • (1 : Mat d) + (if sign then (1 : ℝ) else -1) •
                    Blocks.retainedShellSum m ∅ ∅ ω x + h x) U u g →
                let Z := (3 : ℝ) ^ (β * (Y.toNat : ℝ))
                let H := perturbSize m z s h
                let osc := normalizedCubeOscillation U u.toFun
                let G := pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ g)
                ∃ v : Vec d → ℝ, v =ᵐ[volume.restrict V] u.toFun ∧
                  ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ))) *
                    pairingHolderSeminormOn V (1 - β) v ≤
                  ENNReal.ofReal (C * (1 + Z * H) ^ C * Z) *
                    (ENNReal.ofReal ((3 : ℝ) ^ (-m) * osc) +
                     ENNReal.ofReal (s⁻¹ * (3 : ℝ) ^ ((1 - β) * (m : ℝ))) * G) := by
  intro d inst cstar hcstar Creg hreg
  have hCr : 1 ≤ Creg := by
    obtain ⟨_, _, _, _, _, hCr, _⟩ := hreg
    exact hCr
  obtain ⟨gD, _, hgD, hgDcap, _, hβD, hDcap, hdepth⟩ :=
    perturb_depth_tail d cstar Creg hreg
  obtain ⟨gC, hgC, _, hcompare⟩ := hcomparison d cstar hcstar
  let g₀ := min gD gC
  have hCreg := zero_lt_one.trans_le hCr
  have hcap : Creg * Real.sqrt g₀ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_left _ _)) hCreg.le).trans hβD
  have hrate : 0 < 5 / 4 + (d : ℝ) / 2 := by positivity
  obtain ⟨C, hC, habsorb⟩ := perturb_radius_absorption hrate (perturbStepConstant_pos d hCreg.le)
  refine ⟨g₀, C, lt_min hgD hgC, (min_le_left _ _).trans hgDcap, hcap, hC, ?_⟩
  intro gamma hγ hgDis P hP m nu z s β U V
  have hd : 2 ≤ d := by
    obtain ⟨hp, _, _, _, _, _⟩ := hP
    exact hp.dimension
  have hβcap : β ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hgDis) hCreg.le).trans hcap
  have hM : β * (perturbDepthSlope d Creg : ℝ) ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hgDis.trans (min_le_left _ _))) hCreg.le)
      (Nat.cast_nonneg _)).trans hDcap
  have hγcap : gamma ≤ 1 / 4 :=
    (hgDis.trans ((min_le_left _ _).trans hgDcap)).trans (by norm_num)
  have hβpos : 0 < β := mul_pos hCreg (Real.sqrt_pos.mpr hγ)
  have hα : 1 - β ∈ Ico (1 / 2 : ℝ) 1 :=
    ⟨by linarith only [hβcap], sub_lt_self _ hβpos⟩
  obtain ⟨_, _, _, hE⟩ := hdepth hP (hgDis.trans (min_le_left _ _)) m nu
  have hEshift := (Shell.measurePreserving_translate hP z).quasiMeasurePreserving.ae hE
  have hInv := (Provider.omegaReg_properties P hP).2.2.2.1
  filter_upwards [hEshift] with ω hω
  obtain ⟨hω, hY, _⟩ := hω
  have hωreg := (hInv z ω).mp hω
  intro Y
  refine ⟨hωreg, hY, ?_⟩
  intro sign h g u Dh hh hLip hskew hgc hg hu Z H O G
  let ω₀ : OmegaReg d gamma := ⟨ω, hωreg⟩
  let b (x : Vec d) := (if sign then (1 : ℝ) else -1) • Blocks.retainedShellSum m ∅ ∅ ω x + h x
  have hk : Continuous (fun x => (if sign then (1 : ℝ) else -1) •
      Blocks.retainedShellSum m ∅ ∅ ω x) := by
    change Continuous ((if sign then (1 : ℝ) else -1) • (fun x => Blocks.retainedShellSum m ∅ ∅ ω x))
    exact (Blocks.retainedShellSum m ∅ ∅ ω).continuous.const_smul _
  have hbc : ContinuousOn b U := hk.continuousOn.add (hh.continuousOn.mono subset_closure)
  have hbs (x : Vec d) (hx : x ∈ U) : matTranspose (b x) = -b x := by
    change Matrix.transpose ((if sign then (1 : ℝ) else -1) • Blocks.retainedShellSum m ∅ ∅ ω x + h x) = _
    have hhT : Matrix.transpose (h x) = -h x := hskew x (subset_closure hx)
    rw [Matrix.transpose_add, Matrix.transpose_smul, Blocks.retainedShellSum_skew, hhT]
    dsimp only [b]
    rw [smul_neg, neg_add]
  have hν : 0 < (nu : ℝ) := nu.2
  have hs : 0 < s := (effectiveDiffusivity P hP m nu).2
  have hu' : IsDivFormWeakSolutionOn (fun x => (nu : ℝ) • (1 : Mat d) + b x) U u g := by
    simpa only [b, ← add_assoc] using hu
  obtain ⟨v, hvc, hva, hfin⟩ := perturb_schauder_seed hd hα hν z
    (show (0 : ℝ) < 3 ^ (m + 2) by positivity) hbc hbs hgc hu'
  let W (ρ : ℝ) := openCube z (ρ * (3 : ℝ) ^ (m + 2))
  let Ψ (ρ : ℝ) := (3 : ℝ) ^ (-β * (m : ℝ)) * (pairingHolderSeminormOn (W ρ) (1 - β) v).toReal
  let L := (3 : ℝ) ^ (-m) * normalizedCubeOscillation U v
  let Γ := s⁻¹ * (3 : ℝ) ^ ((1 - β) * (m : ℝ)) * G.toReal
  have hGfin : G < ∞ := (perturb_holder_mono subset_closure).trans_lt hg
  have hfin' (ρ : ℝ) (hρ : ρ ≤ 7 / 8) : pairingHolderSeminormOn (W ρ) (1 - β) v < ∞ :=
    (perturb_holder_mono (perturb_cube_mono z (mul_le_mul_of_nonneg_right hρ (by positivity)))).trans_lt hfin
  have hmon : MonotoneOn Ψ (Icc (1 / 3) (7 / 8)) := by
    intro ρ _ ρ' hρ' hle
    have hh : W ρ ⊆ W ρ' := perturb_cube_mono z (mul_le_mul_of_nonneg_right hle (by positivity))
    exact mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono (hfin' ρ' hρ'.2).ne (perturb_holder_mono hh)) (by positivity)
  have hL : 0 ≤ L := mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)
  have hΓ : 0 ≤ Γ := by dsimp [Γ]; positivity
  have hH : 0 ≤ H := perturb_size_nonneg hs.le hLip
  have hstep (ρ ρ' : ℝ) (hρ : 1 / 3 ≤ ρ) (_ : ρ < ρ') (hρ'cap : ρ' ≤ 7 / 8)
      (k : ℕ) (_ : 2 ≤ k) (hgap : (3 : ℝ) ^ (-(k : ℤ)) ≤ ρ' - ρ) :
      Ψ ρ ≤ perturbStepConstant d Creg * Z *
          (3 : ℝ) ^ ((5 / 4 + (d : ℝ) / 2) * (k : ℝ)) * (L + Γ) +
        perturbStepConstant d Creg * Z * (3 : ℝ) ^ (-(k : ℝ) / 2) * H * Ψ ρ' := by
    let j := m - (k : ℤ)
    have hcomp := (hcompare gamma hγ (hgDis.trans (min_le_right _ _)) P hP j nu k).2
    have hj : j + (k : ℤ) = m := sub_add_cancel _ _
    rw [hj] at hcomp
    have hJ : 0 < (effectiveDiffusivity P hP j nu : ℝ) := (effectiveDiffusivity P hP j nu).2
    exact perturb_holder_step hP hγ hγcap ω₀ nu m k z hρ hρ'cap hgap hCreg.le sign
      hβcap hM hY ((div_le_iff₀ hJ).mpr hcomp) hh hLip hskew hgc hGfin hu hvc hva (hfin' ρ' hρ'cap)
  have hbound := (habsorb (show 0 ≤ Z by dsimp [Z]; positivity) hH (add_nonneg hL hΓ) Ψ hmon hstep).2
  have he : W (1 / 3) = V := perturb_inner_window d z m
  have hVU : V ⊆ U := by
    rw [← he]
    exact perturb_cube_mono z (show (1 / 3 : ℝ) * (3 : ℝ) ^ (m + 2) ≤ (3 : ℝ) ^ (m + 2) from
      mul_le_of_le_one_left (by positivity) (by norm_num))
  refine ⟨v, ae_restrict_of_ae_restrict_of_subset hVU hva, ?_⟩
  have hfinV : pairingHolderSeminormOn V (1 - β) v < ∞ := by
    rw [← he]
    exact hfin' (1 / 3) (by norm_num)
  change (3 : ℝ) ^ (-β * (m : ℝ)) * (pairingHolderSeminormOn (W (1 / 3)) (1 - β) v).toReal ≤
    C * (1 + Z * H) ^ C * Z * (L + Γ) at hbound
  rw [he] at hbound
  have hcast := ENNReal.ofReal_le_ofReal hbound
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hfinV.ne,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add hL hΓ] at hcast
  have hΓ' : ENNReal.ofReal Γ = ENNReal.ofReal (s⁻¹ * (3 : ℝ) ^ ((1 - β) * (m : ℝ))) * G := by
    dsimp only [Γ]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hGfin.ne]
  rw [hΓ'] at hcast
  have hO : normalizedCubeOscillation U v = O := perturb_oscillation_congr hva
  simpa only [L, hO] using hcast

end SpontaneousStochasticity.Perturb
