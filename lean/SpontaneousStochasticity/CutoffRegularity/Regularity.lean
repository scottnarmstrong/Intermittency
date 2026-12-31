module

public import SpontaneousStochasticity.CutoffRegularity.EnergyTransfer
public import SpontaneousStochasticity.CutoffRegularity.SignedGrid
import SpontaneousStochasticity.CutoffRegularity.SignedEnergy
import SpontaneousStochasticity.CutoffRegularity.DepthProperties
import SpontaneousStochasticity.CutoffRegularity.Parameters
import SpontaneousStochasticity.Holdercut.Stream

/-! # Regularity at every cutoff

Propositions 2.2 and 3.6 at the explicit common depth. The events of the finite cutoffs are
intersected before any data are chosen. The cutoff at infinity and all Sobolev traces are handled on
that event by Appendix B.
-/

public section

namespace SpontaneousStochasticity.CutoffRegularity

open Homogenization MeasureTheory Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.Regularity
open SpontaneousStochasticity.Classical SpontaneousStochasticity.Holdercut
open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato
open scoped ENNReal

/-- Propositions 3.6 and 2.2, with the explicit literal depth. The higher
estimate is stated by exhibiting the Hölder continuous representative on
the selected region. The same constant and depth also bound the energy
on every allowed clipped cube. -/
theorem cutoff_regularity (d : ℕ) [NeZero d] (cstar : ℝ) (hcs : 0 < cstar) :
    ∃ (kC : ℕ) (C1 Creg gamma0 : ℝ), 11 ≤ kC ∧ 2 ≤ C1 ∧ 1 ≤ Creg ∧
      0 < gamma0 ∧ ∃ hgamma0 : gamma0 ≤ 1 / 32, Creg * Real.sqrt gamma0 ≤ 1 / 4 ∧
      ∀ {gamma : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
        (hP : ShellLaw d gamma cstar P) (hgamma : gamma ≤ gamma0)
        (m : ℤ) (y : Vec d) (nu : {v : ℝ // 0 < v}) (alpha : ℝ),
        0 < alpha → alpha ≤ 1 - Creg * Real.sqrt gamma →
          let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 :=
            ⟨(CoarseObservables.cutoffABKModel P hP nu).shellPrefix.gamma_pos,
              hgamma.trans hgamma0⟩
          let X := literalCutoffDepth hP nu C1 alpha kC m
          let E := literalCutoffDepthEvent hP nu C1 alpha m y
          let Q := openCube y (3 ^ m)
          let Q' := openCube y (3 ^ (m - 1))
          let s := (effectiveDiffusivity P hP m nu : ℝ)
          MeasurableSet E ∧ P.toMeasure E = 1 ∧ Measurable (X y) ∧
            (∀ v j, X (y + v) j = X y (ShellField.translateSequence v j)) ∧
            (∀ N : ℕ, P.toMeasure {j | N ≤ X y j} ≤
              ENNReal.ofReal (Creg * Real.exp
                (-((1 - alpha) ^ 2 * ((N : ℝ) - Creg)) / (Creg * gamma)))) ∧
            ∀ᵐ j ∂P.toMeasure, j ∈ E ∧ ∃ hj : j ∈ OmegaReg d gamma,
              ∀ sign : Bool, ∀ L : Option ℤ, (∀ l ∈ L, m ≤ l) →
                let b := fun (l : ℤ) x => (if sign then (1 : ℝ) else -1) •
                  Cutoff.cutoff l (Gauge.cutoffSampleOfOmegaReg hg.1 ⟨j, hj⟩) x
                let bInf := fun x => (if sign then (1 : ℝ) else -1) • anchoredStream hg ⟨j, hj⟩ x
                ∀ (g : Vec d → Vec d), holdercutDataSeminorm Q g < ∞ →
                  ∀ u : H1Function Q,
                    IsDivFormWeakSolutionOn (fun x => (nu : ℝ) • (1 : Mat d) + (L.elim bInf b) x)
                      Q u g →
                    ∀ V : Set (Vec d), (V = Q' ∨ (V = closure Q ∧
                      ∃ w : H10Function Q, u = w.toH1Function)) →
                      (∃ v : Vec d → ℝ, v =ᵐ[volume.restrict (V ∩ Q)] u.toFun ∧
                        ContinuousOn v V ∧
                        (V = closure Q → ∀ x ∈ closure Q \ Q, v x = 0) ∧
                        ∀ x ∈ V, ∀ z ∈ V,
                          (3 : ℝ) ^ (alpha * (m : ℝ)) * |v x - v z| ≤
                            Creg * (3 : ℝ) ^ ((1 - alpha) * (X y j : ℝ) / 2) *
                              holdercutEstimateDatum m y s u.toFun g * euclideanDist x z ^ alpha) ∧
                      ∀ x ∈ V ∩ Q, ∀ n : ℤ, n ≤ m - (X y j : ℤ) →
                        let f := fun w => Real.sqrt (vecNormSq (u.grad w))
                        Real.sqrt nu * normalizedL2On (truncatedOpenCube y x (3 ^ m) (3 ^ n)) f ≤
                          Creg * (3 : ℝ) ^ ((1 - alpha) * ((m : ℝ) - n)) *
                            (Real.sqrt nu * normalizedL2On Q f +
                              (Real.sqrt s)⁻¹ * (3 : ℝ) ^ ((m : ℝ) / 2) *
                                (holdercutDataSeminorm Q g).toReal) := by
  obtain ⟨F, K, kFloor, hF, hK, _, hgrid⟩ := literalCutoff_grid d
  obtain ⟨k0, kC, Cex, Cm, δ0, hkFloor, hk0, hkdef, _, hCm, hδ0, _, _⟩ :=
    cutoff_stepOne_numerical d kFloor
  have hk0kC : k0 ≤ kC := by rw [hkdef]; exact le_max_left _ _
  have hkC := hk0.trans hk0kC
  obtain ⟨C1, CE, gE, _, hC1, hCE, hgE, henergy⟩ :=
    literalCutoff_finite_energy d cstar hcs (max F δ0⁻¹)
  have hC1F : F ≤ C1 := (le_max_left _ _).trans hC1
  have hC1two : 2 ≤ C1 := hF.trans hC1F
  obtain ⟨Ctail, hCtail, hdepth⟩ := literalCutoffDepth_properties d cstar hcs kC hkC C1 hC1two
  obtain ⟨CH, _, hholder⟩ := holdercut_stream d
  let Ca := cutoffStepOneAlphaCoeff Cm * C1 / cstar
  let Creg := max (max 1 Ca) (max Ctail (max CE (CH * K)))
  have hCreg : 1 ≤ Creg := (le_max_left _ _).trans (le_max_left _ _)
  have hCa : Ca ≤ Creg := (le_max_right _ _).trans (le_max_left _ _)
  have hCrpos : 0 < Creg := zero_lt_one.trans_le hCreg
  obtain ⟨gA, hgA, _, _⟩ := cutoff_stepOne_admitted hCm hcs hC1two hδ0
    ((le_max_right _ _).trans hC1) hCreg hCa
  obtain ⟨gD, hgD, hgD32, hcap, hdepth⟩ :=
    hdepth Creg ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨gG, hgG, hgrid⟩ := hgrid C1 hC1F cstar Creg hcs hCrpos
  let gamma0 := min gD (min gA (min gE gG))
  have hg0D : gamma0 ≤ gD := min_le_left _ _
  have hg0E : gamma0 ≤ gE := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hg0G : gamma0 ≤ gG := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨kC, C1, Creg, gamma0, hkC, hC1two, hCreg, lt_min hgD (lt_min hgA (lt_min hgE hgG)),
    hg0D.trans hgD32, (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg0D) hCrpos.le).trans hcap, ?_⟩
  intro gamma P hP hγ m y nu alpha hα hα1 hg X E Q Q' s
  obtain ⟨hEm, hE, hX, hcov, htail⟩ := hdepth hP (hγ.trans hg0D) nu alpha hα hα1 m y
  refine ⟨hEm, hE, hX, hcov, htail, ?_⟩
  have hGrid := hgrid hP (hγ.trans hg0G) nu alpha hα hα1 kC (hkFloor.trans hk0kC) m y hE
  have hEnergy := henergy hP (hγ.trans hg0E) nu alpha hα
    (by simpa only [one_mul] using alphaRange_of_mono_const hCreg hα1) kC hkC m y hE
  have hfull : ∀ᵐ j ∂P.toMeasure, j ∈ E := (mem_ae_iff_prob_eq_one hEm).2 hE
  filter_upwards [hfull, hGrid, hEnergy] with j hjE hG hEn
  obtain ⟨hj, hG⟩ := hG
  obtain ⟨_, hEn⟩ := hEn
  refine ⟨hjE, hj, ?_⟩
  intro sign L hL b bInf g hgh u hu V hV
  have hs : 0 < s := (effectiveDiffusivity P hP m nu).2
  have halpha : alpha < 1 := by
    have := mul_pos hCrpos (Real.sqrt_pos.mpr hg.1)
    linarith only [this, hα1]
  have hHK : CH * K ≤ Creg := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hEC : CE ≤ Creg := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  constructor
  · obtain ⟨v, hval, hcont, hz, hH⟩ :=
      hholder m y nu s alpha nu.2 hs ⟨hα, halpha⟩ (X y j) K hK
        hg ⟨j, hj⟩ (if sign then (1 : ℝ) else -1) (hG sign) L hL g hgh u hu V hV
    refine ⟨v, hval, hcont, hz, fun x hx z hz' => (hH x hx z hz').trans ?_⟩
    have hdatum : 0 ≤ holdercutEstimateDatum m y s u.toFun g := by
      unfold holdercutEstimateDatum
      exact add_nonneg (normalizedL2On_nonneg _ _) (mul_nonneg
        (mul_nonneg (inv_nonneg.mpr hs.le) (Real.rpow_nonneg (by norm_num) _)) ENNReal.toReal_nonneg)
    gcongr
    exact Real.rpow_nonneg (euclideanDist_nonneg _ _) _
  · intro x hx n hn f
    have hx' : x ∈ Q' ∨ ∃ w : H10Function Q, u = w.toH1Function := by
      rcases hV with hv | ⟨_, hw⟩
      · exact Or.inl (hv ▸ hx.1)
      · exact Or.inr hw
    have he := cutoff_energy_transfer hg ⟨j, hj⟩ m y nu s alpha CE nu.2 (X y j)
      (if sign then (1 : ℝ) else -1) g hgh (fun l hl => hEn sign l hl g hgh) L hL u hu x hx.2 hx' n hn
    refine he.trans ?_
    have hdata : 0 ≤ Real.sqrt nu * normalizedL2On Q f +
        (Real.sqrt s)⁻¹ * (3 : ℝ) ^ ((m : ℝ) / 2) * (holdercutDataSeminorm Q g).toReal :=
      add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg _ _))
        (mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
          (Real.rpow_nonneg (by norm_num) _)) ENNReal.toReal_nonneg)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hEC (Real.rpow_nonneg (by norm_num) _)) hdata

end SpontaneousStochasticity.CutoffRegularity
