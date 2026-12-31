module

public import SpontaneousStochasticity.Reinsert.Close.FirstHolderCover
public import SpontaneousStochasticity.Reinsert.RegularDefect
import SpontaneousStochasticity.Reinsert.Close.MixedPotential
import SpontaneousStochasticity.Reinsert.Close.LoadObservables
import SpontaneousStochasticity.Reinsert.Close.ShellDivergence
import SpontaneousStochasticity.Reinsert.Close.SignedShellMoments
import SpontaneousStochasticity.Reinsert.Close.RegularFirstLoads
import SpontaneousStochasticity.Reinsert.Close.FirstReadoutMoments
import SpontaneousStochasticity.Reinsert.EvenLoad
import SpontaneousStochasticity.Cellprob.RegularLaw
import SpontaneousStochasticity.Resolvent.Killed.Variational
import Algsuperdiff.Section3.Cutoff.Finite

/-! # The order-24/5 even load and its order-four weighted moment -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization Homogenization.Book.Ch02 Homogenization.Book.Ch03.ABK26 MeasureTheory
open Interfaces Interfaces.Blocksetup Grad Gauge CoarseObservables Algsuperdiff.Section3.Cutoff
open scoped ENNReal Matrix.Norms.Elementwise

private theorem reinsertion_load_sum_measurable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (m j : ℤ) (z : Vec d) (σ β : ℝ) :
    let U := openCube z ((3 : ℝ) ^ j)
    ∀ (k b : Ω → CoeffField d) (u v : Ω → H1Function U),
    (Measurable (Function.uncurry (fun ω => blockColumnDivergence (k ω)))) →
    (Measurable (Function.uncurry (fun ω => blockColumnDivergence (b ω)))) →
    (∀ ω, Continuous (blockColumnDivergence (k ω))) →
    (∀ ω, Continuous (blockColumnDivergence (b ω))) →
    (@AEMeasurable _ _ (borel _) _ (fun ω => (u ω).toScalarL2) μ) →
    (@AEMeasurable _ _ (borel _) _ (fun ω => (v ω).toScalarL2) μ) →
    (∀ᵐ ω ∂μ, ContinuousOn (u ω).toFun U) → (∀ᵐ ω ∂μ, ContinuousOn (v ω).toFun U) →
    let F (ω : Ω) := reinsertionCenteredLoad U (k ω) (u ω).toFun
    let G (ω : Ω) := reinsertionCenteredLoad U (b ω) (v ω).toFun
    let N := reinsertionScaledLoadSeminorm m j z σ β
    AEMeasurable (N ∘ F) μ ∧ AEMeasurable (N ∘ G) μ ∧ AEMeasurable (N ∘ (F + G)) μ ∧
    ∃ G' : Ω → Vec d → Vec d, Measurable (Function.uncurry G') ∧
      ∀ᵐ ω ∂μ, Set.EqOn (G' ω) ((F + G) ω) U := by
  intro U k b u v hk hb hkc hbc hu hv huc hvc F G N
  have hU := Resolvent.killed_openCube_domain z ((3 : ℝ) ^ j)
  let : IsFiniteMeasure (volumeMeasureOn U) := hU.isFiniteMeasure_restrict_volume
  obtain ⟨f, hf, hF⟩ := exists_reinsertion_centered_load_version hU.isOpen k u hu huc hk
    (fun ω => (hkc ω).continuousOn)
  obtain ⟨g, hg, hG⟩ := exists_reinsertion_centered_load_version hU.isOpen b v hv hvc hb
    (fun ω => (hbc ω).continuousOn)
  have hFG : ∀ᵐ ω ∂μ, Set.EqOn ((f + g) ω) ((F + G) ω) U ∧ ContinuousOn ((F + G) ω) U := by
    filter_upwards [hF, hG] with ω ⟨hfω, hfC⟩ ⟨hgω, hgC⟩
    exact ⟨fun x hx => congrArg₂ (· + ·) (hfω hx) (hgω hx), hfC.add hgC⟩
  exact ⟨reinsertion_load_seminorm_aemeasurable m j z σ β F f hf hF,
    reinsertion_load_seminorm_aemeasurable m j z σ β G g hg hG,
    reinsertion_load_seminorm_aemeasurable m j z σ β (F + G) (f + g) (hf.add hg) hFG,
    f + g, hf.add hg, hFG.mono fun _ h => h.1⟩

private theorem reinsertion_holder_finite_from_moment {d : ℕ} {U : Set (Vec d)}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (c : ℝ≥0∞) (hc : c ≠ 0) (α : ℝ) (u : Ω → H1Function U)
    (hu : MemLp (fun ω => c * Pairing.pairingHolderSeminormOn U α (u ω).toFun) 6 μ) :
    ∀ᵐ ω ∂μ, Pairing.pairingHolderSeminormOn U α (u ω).toFun < ∞ := by
  filter_upwards [reinsertion_readout_ae_finite (by norm_num) (by norm_num) hu] with ω hh
  by_contra! htop
  rw [top_unique htop, ENNReal.mul_top hc] at hh
  exact (lt_irrefl ∞) hh

private theorem reinsertion_even_load_collect_constants
    {Ca Cs Ch Ce x : ℝ} (hCa : 0 ≤ Ca) (hCs : 0 ≤ Cs) (hCh : 0 ≤ Ch)
    (hCe : 0 ≤ Ce) (hx : 0 ≤ x)
    {k b v w E L W : ℝ≥0∞}
    (hk : k ≤ ENNReal.ofReal (Cs * Real.sqrt x))
    (hb : b ≤ ENNReal.ofReal (Cs * Real.sqrt x))
    (hv : v ≤ ENNReal.ofReal ((2 * Ch) * Real.sqrt x))
    (hw : w ≤ ENNReal.ofReal ((2 * Ch) * Real.sqrt x))
    (hE : E ≤ ENNReal.ofReal Ce)
    (hL : L ≤ ENNReal.ofReal Ca * (k * v + b * w))
    (hW : W ≤ (1 + E ^ 2) * (ENNReal.ofReal Ca * (k * v + b * w))) :
    let C₀ := Ca * (4 * Cs * Ch)
    let C := (1 + Ce ^ 2) * C₀
    L ≤ ENNReal.ofReal (C * x) ∧ W ≤ ENNReal.ofReal (C * x) := by
  intro C₀ C
  have ha := Real.sqrt_nonneg x
  have eqprod : ENNReal.ofReal (Cs * Real.sqrt x) * ENNReal.ofReal ((2 * Ch) * Real.sqrt x) =
      ENNReal.ofReal (Cs * (2 * Ch) * x) := by
    rw [← ENNReal.ofReal_mul (mul_nonneg hCs ha)]
    congr 1
    rw [show (Cs * Real.sqrt x) * ((2 * Ch) * Real.sqrt x) =
      Cs * (2 * Ch) * (Real.sqrt x) ^ 2 by ring, Real.sq_sqrt hx]
  have hprod : ENNReal.ofReal Ca * (k * v + b * w) ≤ ENNReal.ofReal (C₀ * x) := by
    refine (mul_le_mul_right (add_le_add (mul_le_mul' hk hv) (mul_le_mul' hb hw)) _).trans_eq ?_
    have hp : 0 ≤ Cs * (2 * Ch) * x := by positivity
    rw [eqprod, ← ENNReal.ofReal_add hp hp, ← ENNReal.ofReal_mul hCa]
    congr 1
    dsimp only [C₀]
    ring
  have hD : 1 + E ^ 2 ≤ ENNReal.ofReal (1 + Ce ^ 2) := by
    rw [ENNReal.ofReal_add zero_le_one (sq_nonneg _), ENNReal.ofReal_one, ENNReal.ofReal_pow hCe]
    exact add_le_add_right (pow_le_pow_left' hE 2) 1
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hC : ENNReal.ofReal (C₀ * x) ≤ ENNReal.ofReal (C * x) := by
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hC₀ (le_add_of_nonneg_right (sq_nonneg _))) hx
  refine ⟨hL.trans (hprod.trans hC), hW.trans ((mul_le_mul' hD hprod).trans_eq ?_)⟩
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  dsimp only [C]
  ring

private theorem exists_reinsertion_even_load_on_cube (d : ℕ) :
    ∃ Ca : ℝ, 0 < Ca ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      (m j : ℤ), m ≤ j → j ≤ m + 3 →
    ∀ (z : Vec d) (σ β : ℝ), 0 < σ → 0 ≤ β → β ≤ 1 / 4 →
    let U := openCube z ((3 : ℝ) ^ j)
    ∀ (k b : Ω → CoeffField d) (δ : Bool → Ω → H1Function U) (E : Ω → ℝ≥0∞),
    (∀ K : Ω → CoeffField d, K = k ∨ K = b →
      Measurable (Function.uncurry (fun ω => blockColumnDivergence (K ω))) ∧
      (∀ ω, Continuous (blockColumnDivergence (K ω))) ∧
      (∀ ω, ContDiffOn ℝ 2 (K ω) U ∧ ∀ y ∈ U, (K ω y).transpose = -K ω y)) →
    (∀ s : Bool, @AEMeasurable _ _ (borel _) _ (fun ω => (δ s ω).toScalarL2) μ) →
    (∀ s : Bool, ∀ᵐ ω ∂μ, ContinuousOn (δ s ω).toFun U) →
    let N (u : Ω → H1Function U) (ω : Ω) :=
      ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ))) * Pairing.pairingHolderSeminormOn U (1 - β) (u ω).toFun
    let H (K : Ω → CoeffField d) (ω : Ω) := forcingHolderGauge m σ U (K ω)
    (∀ s : Bool, MemLp (N (δ s)) 6 μ) → MemLp (H k) 24 μ → MemLp (H b) 24 μ → MemLp E 48 μ →
    ∀ (Cs Ch Ce x : ℝ), 0 ≤ Cs → 0 ≤ Ch → 0 ≤ Ce → 0 ≤ x →
    (∀ s : Bool, eLpNorm (N (δ s)) 6 μ ≤ ENNReal.ofReal (Ch * Real.sqrt x)) →
    eLpNorm (H k) 24 μ ≤ ENNReal.ofReal (Cs * Real.sqrt x) →
    eLpNorm (H b) 24 μ ≤ ENNReal.ofReal (Cs * Real.sqrt x) →
    eLpNorm E 48 μ ≤ ENNReal.ofReal Ce →
    let w (ω : Ω) := (1 / 2 : ℝ) • (δ false ω + δ true ω)
    let v (ω : Ω) := (1 / 2 : ℝ) • (δ false ω + (-1 : ℝ) • δ true ω)
    let G (ω : Ω) := reinsertionCenteredLoad U (k ω) (v ω).toFun +
      reinsertionCenteredLoad U (b ω) (w ω).toFun
    let Load := reinsertionScaledLoadSeminorm m j z σ β ∘ G
    let W (ω : Ω) := (1 + E ω ^ 2) * Load ω
    let C := (1 + Ce ^ 2) * (Ca * (4 * Cs * Ch))
    (MemLp Load (ENNReal.ofReal (24 / 5)) μ ∧ eLpNorm Load (ENNReal.ofReal (24 / 5)) μ ≤ ENNReal.ofReal (C * x)) ∧
    (MemLp W 4 μ ∧ eLpNorm W 4 μ ≤ ENNReal.ofReal (C * x)) ∧
    ∃ G' : Ω → Vec d → Vec d, Measurable (Function.uncurry G') ∧
      ∀ᵐ ω ∂μ, Set.EqOn (G' ω) (G ω) U := by
  obtain ⟨Ca, hCa, HA⟩ := exists_reinsertion_centered_even_load_bound d
  refine ⟨Ca, hCa, ?_⟩
  intro Ω _ μ _ m j hmj hjm z σ β hσ hβ hβ' U k b δ E hkbd hδm hδC N H hδp hK hB hE
    Cs Ch Ce x hCs hCh hCe hx hδn hKn hBn hEn w v G Load W C
  have hU := Resolvent.killed_openCube_domain z ((3 : ℝ) ^ j)
  let : IsFiniteMeasure (volumeMeasureOn U) := hU.isFiniteMeasure_restrict_volume
  have hα : 0 ≤ 1 - β := by linarith
  have Hₘ := reinsertion_half_potential_moment hU.isOpen
    (1 - β) hα (ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ)))) (δ false) (δ true)
    (hδm false) (hδm true) (hδC false) (hδC true) (hδp false) (hδp true)
  obtain ⟨hwm, hwC, hwp, hwn⟩ := Hₘ false
  obtain ⟨hvm, hvC, hvp, hvn⟩ := Hₘ true
  simp only [Bool.false_eq_true, ite_false, one_smul] at hwm hwC hwp hwn
  simp only [ite_true] at hvm hvC hvp hvn
  obtain ⟨hkm, hkc, hkD⟩ := hkbd k (Or.inl rfl)
  obtain ⟨hbm, hbc, hbD⟩ := hkbd b (Or.inr rfl)
  obtain ⟨hG₁, hG₂, hG₃, G', hGm, hGe⟩ :=
    reinsertion_load_sum_measurable m j z σ β k b v w hkm hbm hkc hbc hvm hwm hvC hwC
  have hc : ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ))) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hfinite (u : Ω → H1Function U) (K : Ω → CoeffField d)
      (hu : MemLp (N u) 6 μ)
      (hK : ∀ ω, ContDiffOn ℝ 2 (K ω) U ∧ ∀ y ∈ U, (K ω y).transpose = -K ω y) :
      ∀ᵐ ω ∂μ, ContDiffOn ℝ 2 (K ω) U ∧ (∀ y ∈ U, (K ω y).transpose = -K ω y) ∧
        Pairing.pairingHolderSeminormOn U (1 - β) (u ω).toFun < ∞ :=
    (reinsertion_holder_finite_from_moment _ hc (1 - β) u hu).mono fun ω hω => ⟨(hK ω).1, (hK ω).2, hω⟩
  have hvF := hfinite v k hvp hkD
  have hwF := hfinite w b hwp hbD
  obtain ⟨⟨hLoad, hLoadn⟩, _, hW, hWn⟩ :=
    HA m j hmj hjm z σ β hσ hβ hβ' k b (fun ω => (v ω).toFun) (fun ω => (w ω).toFun) E
      hvF hwF hK hB hvp hwp hE hG₁ hG₂ hG₃
  have hhs : eLpNorm (N (δ false)) 6 μ + eLpNorm (N (δ true)) 6 μ ≤
      ENNReal.ofReal ((2 * Ch) * Real.sqrt x) := by
    refine (add_le_add (hδn false) (hδn true)).trans_eq ?_
    have hf : 0 ≤ Ch * Real.sqrt x := by positivity
    rw [← ENNReal.ofReal_add hf hf]
    congr 1
    ring
  obtain ⟨hLb, hWb⟩ := reinsertion_even_load_collect_constants hCa.le hCs hCh hCe hx
    hKn hBn (hvn.trans hhs) (hwn.trans hhs) hEn hLoadn hWn
  exact ⟨⟨hLoad, hLb⟩, ⟨hW, hWb⟩, G', hGm, hGe⟩

private theorem reinsertion_even_band_conditions {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (T : Ω → ShellSequence d) (hT : Measurable T) (a b : ℤ) (U : Set (Vec d)) :
    let k : Ω → CoeffField d := fun ω => finiteShellIncrement (T ω) a b
    Measurable (Function.uncurry (fun ω => blockColumnDivergence (k ω))) ∧
      (∀ ω, Continuous (blockColumnDivergence (k ω))) ∧
      (∀ ω, ContDiffOn ℝ 2 (k ω) U ∧ ∀ y ∈ U, (k ω y).transpose = -k ω y) := by
  intro k
  let t (p : Ω × Vec d) := (T p.1, p.2)
  have ht : Measurable t := (hT.comp measurable_fst).prodMk measurable_snd
  have H := (reinsertion_finite_band_divergence_measurable (d := d) a b).comp ht
  have he : Function.uncurry (fun ω => blockColumnDivergence (k ω)) =
      (Function.uncurry (fun ω : ShellSequence d =>
        blockColumnDivergence (finiteShellIncrement ω a b : CoeffField d))) ∘ t := rfl
  rw [← he] at H
  exact ⟨H, fun ω => reinsertion_finite_band_divergence_continuous (T ω) a b,
    fun ω => ⟨(reinsertion_finite_band_contDiff (T ω) a b).contDiffOn,
      fun y _ => finiteShellIncrement_skew (T ω) a b y⟩⟩

/-- On either radial comparison cube the centered even load has the
order-24/5 bound. Multiplication by the order-24 defect factor retains
order four. -/
theorem exists_reinsertion_even_load_slack (d : ℕ) (cstar : ℝ)
    (hd : 2 ≤ d) (hcstar : 0 < cstar) :
    letI : NeZero d := ⟨by omega⟩
    ∀ Creg : ℝ, Common.isCutoffPairingRegularityConstant d cstar Creg →
    ∀ K1 cH : ℝ, Common.isOmissionBlockEnergyConstants d cstar cH K1 →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hg : 0 < γ), γ ≤ γ₀ → IsContractionRegime γ Creg →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P),
    ∀ (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h₀ : ℤ),
      Energy.IsActiveEnergyBlock γ cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h₀ →
    let h := Blocks.blockWidth c1 γ
    let σ := (effectiveDiffusivity P hP m ν : ℝ)
    let β := Creg * Real.sqrt γ
    ∀ (e z : Vec d), ‖HilbertVec.ofVec e‖ = 1 →
    ∀ (j : ℤ), j = m + 1 ∨ j = m + 3 →
    ∀ F : Option Bool → ShellGradientL2 P,
      (∀ s, IsShellStationaryGradient P
        (fun ω => ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ s ω 0) e (F s)) →
    ∀ adjoint : Bool,
    let μ : Measure (OmegaReg d γ) := Measure.comap Subtype.val P.toMeasure
    let T : OmegaReg d γ → OmegaReg d γ := if adjoint then negateOmegaReg else id
    let U := openCube z ((3 : ℝ) ^ j)
    let Q := originCube d j
    let k : OmegaReg d γ → CoeffField d := fun ω => finiteShellIncrement (T ω).1 m (m + h₀)
    let b : OmegaReg d γ → CoeffField d := fun ω => finiteShellIncrement (T ω).1 (m + h₀) (m + h)
    let E (ω : OmegaReg d γ) := ENNReal.ofReal (Book.Ch02.HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2)
      (rootPointwiseCoeffFamily Q (coefficientCutoffCoeffOn (cutoffABKModel P hP ν) m
        (cutoffSampleOfOmegaReg hg (translateOmegaReg z (if adjoint then negateOmegaReg ω else ω))) Q)) (scalarMatrix σ))
    ∃ δ : Bool → OmegaReg d γ → H1Function U,
      let w (ω : OmegaReg d γ) := (1 / 2 : ℝ) • (δ false ω + δ true ω)
      let v (ω : OmegaReg d γ) := (1 / 2 : ℝ) • (δ false ω + (-1 : ℝ) • δ true ω)
      let G (ω : OmegaReg d γ) := reinsertionCenteredLoad U (k ω) (v ω).toFun +
        reinsertionCenteredLoad U (b ω) (w ω).toFun
      let Load := reinsertionScaledLoadSeminorm m j z σ β ∘ G
      let W (ω : OmegaReg d γ) := (1 + E ω ^ 2) * Load ω
      (∀ᵐ ω ∂μ, ∀ s : Bool, (δ s ω).grad =ᵐ[volumeMeasureOn U] fun x =>
        (shellRealization (F (some s)) (T ω).1 x).toVec -
        (shellRealization (F none) (T ω).1 x).toVec) ∧
      (MemLp Load (ENNReal.ofReal (24 / 5)) μ ∧
        eLpNorm Load (ENNReal.ofReal (24 / 5)) μ ≤ ENNReal.ofReal (C * (γ * (h₀ : ℝ)))) ∧
      (MemLp W 4 μ ∧ eLpNorm W 4 μ ≤ ENNReal.ofReal (C * (γ * (h₀ : ℝ)))) ∧
      ∃ G' : OmegaReg d γ → Vec d → Vec d, Measurable (Function.uncurry G') ∧
        ∀ᵐ ω ∂μ, Set.EqOn (G' ω) (G ω) U := by
  let : NeZero d := ⟨by omega⟩
  intro Creg hreg K1 cH henergy
  obtain ⟨Ch, g₁, hCh, hg₁, h32, HH⟩ :=
    exists_reinsertion_first_holder_cover d cstar hd hcstar Creg hreg K1 cH henergy
  obtain ⟨g₂, hg₂, _, _, _, HS⟩ :=
    reinsertion_signed_shell_moments d cstar hd hcstar Creg hreg K1 cH henergy
  obtain ⟨Cs, hCs, HS⟩ := HS 24 (by norm_num)
  obtain ⟨g₃, hg₃, _, HD⟩ := reinsertion_regular_cutoff_defect_moments d cstar hcstar
  obtain ⟨Ce, hCe, HD⟩ := HD 48 (by norm_num)
  obtain ⟨Ca, hCa, HA⟩ := exists_reinsertion_even_load_on_cube d
  let C := (1 + Ce ^ 2) * (Ca * (4 * Cs * Ch))
  let γ₀ := min g₁ (min g₂ g₃)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, γ₀, hC, lt_min hg₁ (lt_min hg₂ hg₃), (min_le_left _ _).trans h32, ?_⟩
  intro γ hg hγ hr P hP ν m c1 h₀ hb h σ β e z he j hj F hF adjoint μ T U Q k b E
  let : IsProbabilityMeasure μ := Cellprob.cellprob_isProbabilityMeasure_regular P hP
  have hg₁' : γ ≤ g₁ := hγ.trans (min_le_left _ _)
  have hg₂' : γ ≤ g₂ := (hγ.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hg₃' : γ ≤ g₃ := (hγ.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hd₀ := hb.2.2.2.2.1
  have hσ : 0 < σ := (effectiveDiffusivity P hP m ν).2
  have hmj : m + 1 ≤ j := by omega
  have hjm : j ≤ m + 3 := by omega
  have hβ : 0 ≤ β := mul_nonneg (zero_le_one.trans hr.2.1) (Real.sqrt_nonneg _)
  have hβ' : β ≤ 1 / 4 := le_trans (le_add_of_nonneg_right hg.le) hr.2.2.1
  have H (s : Bool) := HH γ hg hg₁' hr P hP ν m c1 h₀ hb e z he j hmj hjm F hF adjoint s
  choose δ hδm hδG hδp hδn using H
  refine ⟨δ, ae_all_iff.2 (fun s => (hδG s).mono fun _ hw => hw.2), ?_⟩
  obtain ⟨⟨hK, hKn⟩, ⟨hB, hBn⟩, _⟩ :=
    HS γ c1 hg₂' hr P hP ν m h₀ hb z j adjoint (by omega) hjm
  rw [ENNReal.ofReal_ofNat] at hK hKn hB hBn
  have hB' : eLpNorm (fun ω => forcingHolderGauge m σ U (b ω)) 24 μ ≤ ENNReal.ofReal (Cs * Real.sqrt γ) := by
    refine hBn.trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) ?_))
    rw [← zpow_zero (3 : ℝ)]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  obtain ⟨hE, hEn⟩ := HD γ hg hg₃' P hP m ν z j adjoint hj
  rw [ENNReal.ofReal_ofNat] at hE hEn
  have hT : Measurable (fun ω : OmegaReg d γ => (T ω).1) :=
    (reinsertion_regular_orientation_preserving P hP adjoint).measurable
  let x := γ * (h₀ : ℝ)
  have hx : 0 ≤ x := mul_nonneg hg.le (by exact_mod_cast (show 0 ≤ h₀ by omega))
  have ha : Real.sqrt γ ≤ Real.sqrt x :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_right hg.le (by exact_mod_cast hd₀))
  have hs : Real.sqrt γ ≤ 1 := Real.sqrt_le_one.mpr (hg₁'.trans (h32.trans (by norm_num)))
  have hEn' : eLpNorm E 48 μ ≤ ENNReal.ofReal Ce :=
    hEn.trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hCe.le hs))
  have hfields (K : OmegaReg d γ → CoeffField d) (hK : K = k ∨ K = b) :
      Measurable (Function.uncurry (fun ω => blockColumnDivergence (K ω))) ∧
      (∀ ω, Continuous (blockColumnDivergence (K ω))) ∧
      (∀ ω, ContDiffOn ℝ 2 (K ω) U ∧ ∀ y ∈ U, (K ω y).transpose = -K ω y) := by
    rcases hK with hK | hK
    · rw [hK]
      exact reinsertion_even_band_conditions (fun ω : OmegaReg d γ => (T ω).1) hT m (m + h₀) U
    · rw [hK]
      exact reinsertion_even_band_conditions (fun ω : OmegaReg d γ => (T ω).1) hT (m + h₀) (m + h) U
  have hresult := HA (μ := μ) m j (by omega) hjm z σ β hσ hβ hβ' k b δ E hfields
    hδm (fun s => (hδG s).mono fun _ hw => hw.1) hδp hK hB hE
    Cs Ch Ce x hCs.le hCh.le hCe.le hx hδn
    (hKn.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ha hCs.le)))
    (hB'.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ha hCs.le))) hEn'
  exact hresult

end SpontaneousStochasticity.Reinsert
