module

public import SpontaneousStochasticity.Interfaces.Fixed
import SpontaneousStochasticity.Fixed.Membership
import SpontaneousStochasticity.Fixed.CutoffEllipticity
import SpontaneousStochasticity.Fixed.DepthProperties
import SpontaneousStochasticity.Fixed.DepthInterface
import SpontaneousStochasticity.Fixed.DepthCharacterization
import SpontaneousStochasticity.Fixed.FieldAdmission
import SpontaneousStochasticity.Fixed.FieldStationary
import SpontaneousStochasticity.Fixed.IntegratedEnergy
import SpontaneousStochasticity.Fixed.PairEnergy
import SpontaneousStochasticity.Fixed.EnergyMoments
import SpontaneousStochasticity.Fixed.CorrectorDecay
import SpontaneousStochasticity.Grad.MeanDefect

/-! # Homogenization of the cutoff and block fields -/

public section

namespace SpontaneousStochasticity.Fixed

open Homogenization MeasureTheory Grad Interfaces.Fixed
open scoped ENNReal

private theorem fixed_cutoff_ellipticity_mono {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} {hP : ShellLaw d γ cstar P}
    {ν : {v : ℝ // 0 < v}} {r : ℤ} {C C' : ℝ} (h : C ≤ C')
    (hZ : fixedCutoffEllipticityAt hP ν r C) : fixedCutoffEllipticityAt hP ν r C' :=
  fun adjoint => ⟨(hZ adjoint).1, (hZ adjoint).2.trans h⟩

private theorem fixed_cutoff_corrector_mono {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}
    {ν : {v : ℝ // 0 < v}} {κ : ShellSequence d → Vec d → Mat d} {r : ℤ} {α p C C' : ℝ}
    (h : C ≤ C') (hB : fixedCutoffCorrectorDecayAt (P := P) ν κ r α p C) :
    fixedCutoffCorrectorDecayAt (P := P) ν κ r α p C' := by
  intro e he n hn F hF φ w hw
  exact (hB e he n hn F hF φ w hw).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right h (by positivity)))

private theorem fixed_depth_tail_ennreal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℕ∞} {c D : ℝ}
    (h : ∀ k : ℕ, μ.real {ω | (k : ℕ∞) < X ω} ≤
      D * Real.exp (-c * (3 : ℝ) ^ (c * (k : ℝ)))) :
    ∀ k : ℕ, μ {ω | (k : ℕ∞) < X ω} ≤ ENNReal.ofReal
      (D * Real.exp (-c * (3 : ℝ) ^ (c * (k : ℝ)))) := by
  intro k
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  exact ENNReal.ofReal_le_ofReal (h k)

/-- All five clauses of the fixed-cutoff proposition at one choice of
class, threshold, tail, and moment constants. The depth is shared between
the two orientations in the pathwise energy estimate. -/
theorem fixedCutoffStmt_holds : fixedCutoffStmt := by
  classical
  intro d _ cstar hcstar
  obtain ⟨A, hA, Hfield⟩ := exists_fixed_field_admission d cstar hcstar
  obtain ⟨c, α, B, Cq, nδ, hdef, Hdepth⟩ := exists_fixed_defect_and_depth_parameters d A hA
  have hparams := hdef
  obtain ⟨hc, hα, hB, hCq, Hdef⟩ := hparams
  obtain ⟨γ₁, hg₁, hg₁', Hfield⟩ := Hfield c hc.1
  obtain ⟨γ₂, CZ, hg₂, _, hCZ, Hell⟩ := fixedCutoffEllipticityStmt_holds d cstar hcstar
  let γ₀ := min γ₁ γ₂
  obtain ⟨δE, CE, hδE, hCE, Hbase⟩ := exists_fixed_base_energy_at d hα.1
  obtain ⟨δO, hδO, Hosc⟩ := exists_fixed_corrector_moments_at d hα.1
  let δ := min δE δO
  have hδ : 0 < δ := lt_min hδE hδO
  obtain ⟨D, hD, Hdepth⟩ := Hdepth δ hδ
  let C := max (max CE D) CZ
  have hCE' : CE ≤ C := (le_max_left CE D).trans (le_max_left _ _)
  have hD' : D ≤ C := (le_max_right CE D).trans (le_max_left _ _)
  have hCZ' : CZ ≤ C := le_max_right _ _
  choose! ME hME Henergy using fun p hp =>
    fixed_stationary_energy_moments_of_depth d hc.1 hD.le CE hCE p hp
  have h2p {p : ℝ} (hp : 1 ≤ p) : 1 ≤ 2 * p := by linarith only [hp]
  choose! MO hMO Hcorrector using fun p hp =>
    Hosc hc.1 hD.le p hp (Cq p) (Cq (2 * p)) (hCq p hp).le (hCq (2 * p) (h2p hp)).le
  let Cp (p : ℝ) := max (ME p) (MO p)
  refine ⟨A, c, α, B, δ, γ₀, c, C, Cq, Cp, nδ, hA, hdef, hδ, lt_min hg₁ hg₂,
    (min_le_left _ _).trans hg₁', hc.1, hCZ.trans_le hCZ', fun p hp =>
      (hME p hp).trans_le (le_max_left _ _), ?_⟩
  intro γ hγ hsmall P hP ν m r κ G hf
  obtain ⟨hclass, href⟩ := Hfield γ hγ (hsmall.trans (min_le_left _ _)) P hP ν m r κ G hf
  let df := Hdef γ cstar P hP κ ν r
  refine ⟨⟨hclass, ?_⟩, fixed_cutoff_ellipticity_mono hCZ'
    (Hell γ hγ (hsmall.trans (min_le_right _ _)) P hP ν r), ?_⟩
  · intro hκ e he a s F hF
    have hs : 0 < shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ) :=
      (shell_effectiveConductivity_limit hP hκ ν.1 ν.2).1
    have hdecay := (df.1 1 le_rfl).1 hclass hκ hs
    have hlim := fixed_mean_defect_vanish
      (shell_meanDefect_nonnegative_antitone hP hκ ν.1 ν.2).1 r hB.le hα.1
      (fun n hn => (hdecay n hn 0).1)
    obtain ⟨F₀, _, _, _, huniq, _, hFm, _⟩ := fixed_field_stationary_pair hP ν hf hκ e
    exact ⟨(huniq F hF).symm ▸ hFm, fixed_unit_stationary_flux_energy hP ν hκ e he F hF hlim⟩
  intro hκ hs s
  let a := Defect.finiteRangeCoeffFamily hκ ν
  let X₀ (z : Vec d) (ω : ShellSequence d) := fixedCutoffDepth r α δ
    (fun j => Interfaces.Defect.fixedCutoffDefect a s j z ω)
  have hX₀ z ω : isFixedCutoffDepth a s r α δ z ω (X₀ z ω) :=
    (fixed_isCutoffDepth_iff a s r α δ z ω _).mpr rfl
  have hd := Hdepth hP ν hκ hs hclass X₀ hX₀
  refine ⟨?_, ?_, ?_⟩
  · intro X hX
    obtain ⟨hm, ht, ht', htail⟩ := Hdepth hP ν hκ hs hclass X hX
    refine ⟨hm, ht, ht', fun z k => (htail z k).trans ?_⟩
    exact mul_le_mul_of_nonneg_right hD' (Real.exp_nonneg _)
  · intro e z he a₀ F Ft hF hFt
    constructor
    · intro X hX
      have htail := fixed_depth_tail_ennreal ((Hdepth hP ν hκ hs hclass X hX).2.2.2 z)
      have hfin := ae_fixed_depth_finite P.toMeasure (X z) hc.1 htail
      have hbase := Hbase hP hκ ν s e z F Ft he hF hFt δ (min_le_left _ _) X hX hfin
      filter_upwards [hbase] with ω hw
      exact ⟨hw.1, hw.2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCE' (by positivity)) s.2.le)⟩
    · intro n hn p hp
      have htail := fixed_depth_tail_ennreal (hd.2.2.2 0)
      have hfin := ae_fixed_depth_finite P.toMeasure (X₀ 0) hc.1 htail
      have hbase := Hbase hP hκ ν s e 0 F Ft he hF hFt δ (min_le_left _ _) X₀ hX₀ hfin
      let f (ω : ShellSequence d) := ‖HilbertVec.ofVec e + F ω‖ ^ 2 + ‖HilbertVec.ofVec e + Ft ω‖ ^ 2
      have h := Henergy p hp hP (f := f) (fixed_pair_energy_integrable e F Ft)
        (fun _ => by dsimp [f]; positivity) r ν.2 s.2 (effectiveDiffusivity P hP m ν).2
        (href hκ).2 (X₀ 0) (hd.1 0) htail (hbase.mono fun _ hw => hw.2) z n hn
      exact h.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  · intro p hp
    have htail := fixed_depth_tail_ennreal (hd.2.2.2 0)
    have h := Hcorrector p hp hP hκ ν s δ (min_le_right _ _) htail
      (fun n hn => ((df.1 p hp).1 hclass hκ hs n hn 0).2.2)
      (fun n hn => ((df.1 (2 * p) (h2p hp)).1 hclass hκ hs n hn 0).2.2)
    exact fixed_cutoff_corrector_mono (le_max_right _ _) h

/-- The corrector moment clause with the parameters of the full
fixed-cutoff proposition. -/
theorem fcCorrectorDecayStmt_holds : fcCorrectorDecayStmt := by
  intro d _ cstar hcstar
  obtain ⟨A, c, α, B, δ, γ₀, c', C, Cq, Cp, nδ, hA, hdef, hδ, hγ₀, hγ₀', hc', hC,
    hCp, H⟩ := fixedCutoffStmt_holds d cstar hcstar
  refine ⟨A, c, α, B, γ₀, Cq, nδ, hA, hdef, hγ₀, hγ₀', fun p hp => ⟨Cp p, hCp p hp, ?_⟩⟩
  intro γ hγ hsmall P hP ν m r κ G hf
  obtain ⟨hm, _, hrest⟩ := H γ hγ hsmall P hP ν m r κ G hf
  obtain ⟨hκ, ⟨hs, _, _⟩, _⟩ := hm.1
  exact (hrest hκ hs).2.2 p hp

/-- The finite-range defect proposition applies to every cutoff or block
field at its own cutoff scale, and pure cutoffs have the sixteenth
ellipticity moment one scale above their cutoff. -/
theorem exists_fixed_cutoff_defect_and_ellipticity (d : ℕ) [NeZero d]
    (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ (A c α CFC C γ₀ : ℝ) (Cq : ℝ → ℝ) (nδ : ℝ → ℤ),
      1 ≤ A ∧ Interfaces.Defect.fcDefectAt d A 4 c α CFC Cq nδ ∧
      0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
          (ν : {v : ℝ // 0 < v}) (m r : ℤ)
          (κ : ShellSequence d → Vec d → Mat d) G, isFixedCutoffField γ m r κ G →
          Defect.IsFixedCutoffClass P κ ν r A 4 c ∧ fixedCutoffEllipticityAt hP ν r C := by
  obtain ⟨A, c, α, B, δ, γ₀, c', C, Cq, Cp, nδ, hA, hdef, hδ, hγ₀, hγ₀', hc', hC,
    hCp, H⟩ := fixedCutoffStmt_holds d cstar hcstar
  refine ⟨A, c, α, B, C, γ₀, Cq, nδ, hA, hdef, hC, hγ₀, hγ₀', ?_⟩
  intro γ hγ hsmall P hP ν m r κ G hf
  obtain ⟨hm, he, _⟩ := H γ hγ hsmall P hP ν m r κ G hf
  exact ⟨hm.1, he⟩

end SpontaneousStochasticity.Fixed
