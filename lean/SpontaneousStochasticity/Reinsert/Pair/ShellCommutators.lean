module

public import SpontaneousStochasticity.Reinsert.Close.FirstOscillation
public import SpontaneousStochasticity.Reinsert.Pair.CommutatorMoment
import SpontaneousStochasticity.Reinsert.Pair.OscillationRestriction
import SpontaneousStochasticity.Reinsert.Close.SignedShellMoments
import SpontaneousStochasticity.Reinsert.Close.JointFields
import SpontaneousStochasticity.Reinsert.Close.FirstCutoffFluxMoment
import SpontaneousStochasticity.Reinsert.Close.RegularFirstLoads
import SpontaneousStochasticity.Reinsert.Close.ShellDivergence
import SpontaneousStochasticity.Energy.KernelSupport
import SpontaneousStochasticity.Cellprob.RegularLaw
import SpontaneousStochasticity.Dirmean.LocalPairing
import SpontaneousStochasticity.Resolvent.Killed.Variational

/-! # The two normalized shell commutators in the even forcing -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces Interfaces.Blocksetup Grad
open Blocks Radial Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open scoped ENNReal Matrix.Norms.Elementwise

private theorem reinsertion_even_local_oscillation {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (T : Ω → ShellSequence d) (m : ℤ) (e : Vec d) (F : Option Bool → ShellGradientL2 P)
    (t : ℝ) (ht : ‖t‖ = 1) (Co x : ℝ) (hCo : 0 ≤ Co) :
    let U₃ := openCube (0 : Vec d) ((3 : ℝ) ^ (m + 3))
    let U₂ := openCube (0 : Vec d) ((3 : ℝ) ^ (m + 2))
    let Q := openCube (0 : Vec d) ((3 : ℝ) ^ m)
    ∀ (u : Option Bool → Ω → H1Function U₃),
    (∀ᵐ ω ∂μ, ∀ s, Energy.isBlockPotentialOn e (F s) (T ω) (u s ω)) →
    (∀ s : Bool,
      let δ ω := u (some s) ω - u none ω
      let O ω := (3 : ℝ) ^ (-m) * Classical.normalizedCubeOscillation U₂ (δ ω).toFun
      MemLp O 10 μ ∧ eLpNorm O 10 μ ≤ ENNReal.ofReal (Co * Real.sqrt x)) →
    let G (s : Bool) (ω : Ω) y := (shellRealization (F (some s)) (T ω) y).toVec -
      (shellRealization (F none) (T ω) y).toVec
    let g (ω : Ω) y := (1 / 2 : ℝ) • (G false ω y + t • G true ω y)
    let D := Real.sqrt ((9 : ℝ) ^ d)
    ∃ (q : Ω → H1Function Q) (M : Ω → ℝ),
      (∀ᵐ ω ∂μ, (q ω).grad =ᵐ[volume.restrict Q] g ω) ∧
      (∀ᵐ ω ∂μ, (3 : ℝ) ^ (-m) * Classical.normalizedCubeOscillation Q (q ω).toFun ≤ M ω) ∧
      MemLp M 6 μ ∧ eLpNorm M 6 μ ≤ ENNReal.ofReal (D * (Co + Co) * Real.sqrt x) := by
  intro U₃ U Q u hu hO G g D
  have hQ := Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ m)
  have hU := Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ (m + 2))
  have hQU : Q ⊆ U := Dirmean.dirichlet_openCube_mono 0 (by omega)
  let : IsFiniteMeasure (volumeMeasureOn U) := hU.isFiniteMeasure_restrict_volume
  let δ (s : Bool) (ω : Ω) := u (some s) ω - u none ω
  let O (s : Bool) (ω : Ω) :=
    (3 : ℝ) ^ (-m) * Classical.normalizedCubeOscillation U (δ s ω).toFun
  let M := D • (O false + O true)
  let p (ω : Ω) :=
    (1 / 2 : ℝ) • (((δ false ω).restrict hU.isOpen
      (Dirmean.dirichlet_openCube_mono 0 (by omega))) + t •
      ((δ true ω).restrict hU.isOpen (Dirmean.dirichlet_openCube_mono 0 (by omega))))
  let q (ω : Ω) := (p ω).restrict hQ.isOpen hQU
  have hM : MemLp M 6 μ :=
    (((hO false).1.mono_exponent (by norm_num)).add ((hO true).1.mono_exponent (by norm_num))).const_smul _
  have hm (s : Bool) : eLpNorm (O s) 6 μ ≤ ENNReal.ofReal (Co * Real.sqrt x) :=
    (eLpNorm_le_eLpNorm_of_exponent_le (p := 6) (q := 10) (by norm_num)).trans (hO s).2
  have hMn : eLpNorm M 6 μ ≤ ENNReal.ofReal (D * (Co + Co) * Real.sqrt x) := by
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (Real.sqrt_nonneg _)]
    refine (mul_le_mul_right ((eLpNorm_add_le (by norm_num)).trans (add_le_add (hm false) (hm true))) _).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    congr 1
    ring
  have hOpoint (ω : Ω) : (3 : ℝ) ^ (-m) *
      Classical.normalizedCubeOscillation Q (q ω).toFun ≤ M ω := by
    have H₁ := reinsertion_oscillation_on_mollifier_cube m (p ω).toFun (p ω).memL2
    have H₂ := reinsertion_half_oscillation_le
      ((δ false ω).restrict hU.isOpen (Dirmean.dirichlet_openCube_mono 0 (by omega)))
      ((δ true ω).restrict hU.isOpen (Dirmean.dirichlet_openCube_mono 0 (by omega))) t ht
    calc
      _ ≤ (3 : ℝ) ^ (-m) * (D * Classical.normalizedCubeOscillation U (p ω).toFun) :=
        mul_le_mul_of_nonneg_left H₁ (by positivity)
      _ ≤ _ := by
        change _ ≤ D * (O false ω + O true ω)
        simp only [O, ← mul_add, mul_left_comm ((3 : ℝ) ^ (-m))]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H₂ (by positivity))
          (Real.sqrt_nonneg _)
  have hgrad : ∀ᵐ ω ∂μ, (q ω).grad =ᵐ[volume.restrict Q] g ω := by
    filter_upwards [hu] with ω hw
    have hp (s : Bool) : (δ s ω).grad =ᵐ[volumeMeasureOn (openCube (0 : Vec d) ((3 : ℝ) ^ (m + 3)))]
        G s ω :=
      reinsertion_local_correction_gradient e (F (some s)) (F none) (T ω)
        (u (some s) ω) (u none ω) (hw (some s)) (hw none)
    have hsub : Q ⊆ openCube (0 : Vec d) ((3 : ℝ) ^ (m + 3)) :=
      Dirmean.dirichlet_openCube_mono 0 (by omega)
    change ((1 / 2 : ℝ) • (((δ false ω).restrict hU.isOpen
      (Dirmean.dirichlet_openCube_mono 0 (by omega))) + t •
      ((δ true ω).restrict hU.isOpen (Dirmean.dirichlet_openCube_mono 0 (by omega))))).grad
      =ᵐ[volume.restrict Q] g ω
    rw [H1Function.smul_grad, H1Function.add_grad, H1Function.smul_grad]
    change (1 / 2 : ℝ) • ((δ false ω).grad + t • (δ true ω).grad)
      =ᵐ[volume.restrict Q] g ω
    exact (((hp false).add ((hp true).fun_comp (t • ·))).fun_comp ((1 / 2 : ℝ) • ·)).filter_mono
      (ae_mono (Measure.restrict_mono_set volume hsub))
  exact ⟨q, M, hgrad, Filter.Eventually.of_forall hOpoint, hM, hMn⟩

private theorem reinsertion_even_commutator_law {d : ℕ} (ζ : Vec d → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ)
    (hζs : tsupport ζ ⊆ {x | euclideanNorm x < (1 / 2 : ℝ)}) (C : ℝ)
    (HR : ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
      (m : ℤ) (σ : ℝ), 0 < σ →
      let Q := openCube (0 : Vec d) ((3 : ℝ) ^ m)
      ∀ (u : Ω → H1Function Q) (g : Ω → Vec d → Vec d) (H : Ω → CoeffField d),
        Measurable (Function.uncurry g) → Measurable (Function.uncurry H) →
        (∀ ω, ContDiff ℝ 2 (H ω)) →
        (∀ᵐ ω ∂μ, (u ω).grad =ᵐ[volume.restrict Q] g ω) →
        ∀ O : Ω → ℝ, (∀ᵐ ω ∂μ, (3 : ℝ) ^ (-m) *
          Classical.normalizedCubeOscillation Q (u ω).toFun ≤ O ω) →
        let J := fun ω => forcingHolderGauge m σ Q (H ω)
        MemLp O 6 μ → MemLp J 12 μ →
        let R := fun ω => σ⁻¹ • ∫ y in Q, radialMollifier ζ m (-y) •
          HilbertVec.ofVec (matVecMul (H ω y - H ω 0) (g ω y))
        MemLp R 4 μ ∧ eLpNorm R 4 μ ≤
          ENNReal.ofReal C * eLpNorm J 12 μ * eLpNorm O 6 μ)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {P : ProbabilityMeasure (ShellSequence d)}
    (T : Ω → ShellSequence d) (hT : MeasurePreserving T μ P.toMeasure)
    (m : ℤ) (σ : ℝ) (hσ : 0 < σ) :
    let Q := openCube (0 : Vec d) ((3 : ℝ) ^ m)
    ∀ (q : Ω → H1Function Q) (g : ShellSequence d → Vec d → Vec d) (H : ShellSequence d → CoeffField d),
      Measurable (Function.uncurry g) → Measurable (Function.uncurry H) →
      (∀ ω, ContDiff ℝ 2 (H ω)) →
      (∀ᵐ ω ∂μ, (q ω).grad =ᵐ[volume.restrict Q] g (T ω)) →
      ∀ M : Ω → ℝ, (∀ᵐ ω ∂μ, (3 : ℝ) ^ (-m) *
        Classical.normalizedCubeOscillation Q (q ω).toFun ≤ M ω) →
      MemLp M 6 μ →
      let J (ω : Ω) := forcingHolderGauge m σ Q (H (T ω))
      MemLp J 12 μ →
      let R (ω : ShellSequence d) := σ⁻¹ • ∫ y in Q, radialMollifier ζ m (-y) •
        HilbertVec.ofVec (matVecMul (H ω y - H ω 0) (g ω y))
      MemLp R 4 P.toMeasure ∧
        eLpNorm R 4 P.toMeasure ≤ ENNReal.ofReal C * eLpNorm J 12 μ * eLpNorm M 6 μ := by
  intro Q q g H hgm hHm hHc hgrad M hOpoint hM J hJ R
  obtain ⟨hRp, hRn⟩ := HR m σ hσ q (g ∘ T) (H ∘ T)
    (hgm.comp ((hT.measurable.comp measurable_fst).prodMk measurable_snd))
    (hHm.comp ((hT.measurable.comp measurable_fst).prodMk measurable_snd))
    (fun ω => hHc (T ω)) hgrad M hOpoint hM hJ
  have hRm : Measurable R := by
    have hA : Measurable (Function.uncurry (fun ω y => H ω y - H ω 0)) :=
      hHm.sub ((hHm.comp (measurable_id.prodMk measurable_const)).comp measurable_fst)
    have ⟨hρ, _, _⟩ := Energy.block_mollifier_origin_support m hζ hζc hζs
    exact (reinsertion_flux_integral_measurable Q hA hgm hρ.continuous.measurable).const_smul σ⁻¹
  change MemLp (R ∘ T) 4 μ at hRp
  change eLpNorm (R ∘ T) 4 μ ≤ _ at hRn
  have hRe := eLpNorm_comp_measurePreserving (p := 4) hRm.aestronglyMeasurable hT
  rw [← hRe]
  exact ⟨memLp_iff.mpr (hRe.symm.trans_lt hRp.eLpNorm_lt_top), hRn⟩

/-- Both normalized commutators in sections/05-contraction.tex:346
have fourth moments of size γh₀. The lower band pairs with the odd
correction and the upper band with the even correction. -/
theorem exists_reinsertion_even_shell_commutators (d : ℕ) (cstar : ℝ)
    (hd : 2 ≤ d) (hcstar : 0 < cstar) (ζ : Vec d → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ) (hζn : ∀ x, 0 ≤ ζ x)
    (hζr : ∀ {a b}, euclideanNorm a = euclideanNorm b → ζ a = ζ b)
    (hζs : tsupport ζ ⊆ {x | euclideanNorm x < (1 / 2 : ℝ)}) (hζmass : ∫ x, ζ x = 1) :
    letI : NeZero d := ⟨by omega⟩
    ∀ Creg : ℝ, Common.isCutoffPairingRegularityConstant d cstar Creg →
    ∀ K1 cH : ℝ, Common.isOmissionBlockEnergyConstants d cstar cH K1 →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (_hg : 0 < γ), γ ≤ γ₀ → IsContractionRegime γ Creg →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P),
    ∀ (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h₀ : ℤ),
      Energy.IsActiveEnergyBlock γ cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h₀ →
    let h := blockWidth c1 γ
    let σ := (effectiveDiffusivity P hP m ν : ℝ)
    ∀ (e : Vec d), ‖HilbertVec.ofVec e‖ = 1 →
    ∀ F : Option Bool → ShellGradientL2 P,
      (∀ s, IsShellStationaryGradient P
        (fun ω => ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ s ω 0) e (F s)) →
    ∀ lower : Bool,
    let t := if lower then -(1 : ℝ) else 1
    let H : ShellSequence d → CoeffField d := if lower then
      fun ω => finiteShellIncrement ω m (m + h₀) else
      fun ω => finiteShellIncrement ω (m + h₀) (m + h)
    let w (s : Bool) ω y := shellRealization (F (some s)) ω y - shellRealization (F none) ω y
    let Q := openCube (0 : Vec d) ((3 : ℝ) ^ m)
    let R ω := σ⁻¹ • ∫ y in Q, radialMollifier ζ m (-y) •
      matToHilbertOperator d (H ω y - H ω 0) ((1 / 2 : ℝ) • (w false ω y + t • w true ω y))
    MemLp R 4 P.toMeasure ∧ eLpNorm R 4 P.toMeasure ≤ ENNReal.ofReal (C * (γ * (h₀ : ℝ))) := by
  let : NeZero d := ⟨by omega⟩
  intro Creg hreg K1 cH henergy
  obtain ⟨Co, g₁, hCo, hg₁, h32, HO⟩ := exists_reinsertion_first_oscillations
    d cstar hd hcstar ζ hζ hζc hζn hζr hζs hζmass Creg hreg K1 cH henergy
  obtain ⟨g₂, hg₂, _, _, _, HS⟩ :=
    reinsertion_signed_shell_moments d cstar hd hcstar Creg hreg K1 cH henergy
  obtain ⟨Cs, hCs, HS⟩ := HS 12 (by norm_num)
  obtain ⟨Cr, hCr, HR⟩ := exists_reinsertion_even_commutator_moment ζ hζ hζc hζs
  let D := Real.sqrt ((9 : ℝ) ^ d)
  let C := 1 + Cr * Cs * (D * (Co + Co))
  refine ⟨C, min g₁ g₂, by dsimp only [C, D]; positivity, lt_min hg₁ hg₂, (min_le_left _ _).trans h32, ?_⟩
  intro γ hg hγ hr P hP ν m c1 h₀ hb h σ e he F hF lower t H w Q R
  let μ : Measure (OmegaReg d γ) := Measure.comap Subtype.val P.toMeasure
  let : IsProbabilityMeasure μ := Cellprob.cellprob_isProbabilityMeasure_regular P hP
  let T : OmegaReg d γ → ShellSequence d := Subtype.val
  have hT : MeasurePreserving T μ P.toMeasure := reinsertion_regular_orientation_preserving P hP false
  let x := γ * (h₀ : ℝ)
  have ht : ‖t‖ = 1 := by cases lower <;> simp [t]
  have hx : 0 ≤ x := mul_nonneg hg.le
    (by exact_mod_cast (show 0 ≤ h₀ by have := hb.2.2.2.2.1; omega))
  obtain ⟨u, hu, hO⟩ := HO γ hg (hγ.trans (min_le_left _ _)) hr P hP ν m c1 h₀ hb e 0 he F hF false
  obtain ⟨q, M, hgrad, hOpoint, hM, hMn⟩ :=
    reinsertion_even_local_oscillation T m e F t ht Co x hCo.le u hu hO
  let G (s : Bool) (ω : ShellSequence d) y := (shellRealization (F (some s)) ω y).toVec -
    (shellRealization (F none) ω y).toVec
  let g (ω : ShellSequence d) y := (1 / 2 : ℝ) • (G false ω y + t • G true ω y)
  have hgS (s : Bool) : Measurable (Function.uncurry (G s)) :=
    reinsertion_correction_gradient_joint (F (some s)) (F none)
  have hgm : Measurable (Function.uncurry g) :=
    ((hgS false).add ((hgS true).const_smul t)).const_smul (1 / 2 : ℝ)
  have hHm : Measurable (Function.uncurry H) := by
    cases lower
    · exact reinsertion_finite_field_joint _ _
    · exact reinsertion_finite_field_joint _ _
  have hHc (ω : ShellSequence d) : ContDiff ℝ 2 (H ω) := by
    cases lower
    · exact reinsertion_finite_band_contDiff _ _ _
    · exact reinsertion_finite_band_contDiff _ _ _
  obtain ⟨hKL, hBL, _⟩ := HS γ c1 (hγ.trans (min_le_right _ _)) hr P hP ν m h₀ hb 0 m false le_rfl (by omega)
  let J (ω : OmegaReg d γ) := forcingHolderGauge m σ Q (H (T ω))
  have hdecay : (3 : ℝ) ^ (-h₀) ≤ 1 := by
    rw [← zpow_zero (3 : ℝ)]
    exact zpow_le_zpow_right₀ (by norm_num) (by have := hb.2.2.2.2.1; omega)
  have hJ : MemLp J 12 μ ∧ eLpNorm J 12 μ ≤ ENNReal.ofReal (Cs * Real.sqrt γ) := by
    rw [ENNReal.ofReal_ofNat] at hKL hBL
    cases lower
    · exact ⟨hBL.1, hBL.2.trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) hdecay))⟩
    · exact hKL
  have hσ := (effectiveDiffusivity P hP m ν).2
  obtain ⟨hRp, hRn⟩ := reinsertion_even_commutator_law ζ hζ hζc hζs Cr HR
    T hT m σ hσ q g H hgm hHm hHc hgrad M hOpoint hM hJ.1
  let R' (ω : ShellSequence d) := σ⁻¹ • ∫ y in Q, radialMollifier ζ m (-y) •
    HilbertVec.ofVec (matVecMul (H ω y - H ω 0) (g ω y))
  have hR'e : R' = R := rfl
  rw [← hR'e]
  refine ⟨hRp, hRn.trans ?_⟩
  have hs : Real.sqrt γ ≤ Real.sqrt x :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_right hg.le (by exact_mod_cast hb.2.2.2.2.1))
  have hJ' := hJ.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hs hCs.le))
  refine (mul_le_mul' (mul_le_mul_right hJ' _) hMn).trans ?_
  rw [← ENNReal.ofReal_mul hCr, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have heq : Cr * (Cs * Real.sqrt x) * (D * (Co + Co) * Real.sqrt x) =
      Cr * Cs * (D * (Co + Co)) * x := by
    rw [show Cr * (Cs * Real.sqrt x) * (D * (Co + Co) * Real.sqrt x) =
      Cr * Cs * (D * (Co + Co)) * (Real.sqrt x) ^ 2 by ring, Real.sq_sqrt hx]
  rw [heq]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hx

end SpontaneousStochasticity.Reinsert
