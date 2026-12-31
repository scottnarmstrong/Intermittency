module

public import SpontaneousStochasticity.Reinsert.Close.CenteredLoadVersion
public import SpontaneousStochasticity.Gauge.Cutoff
import SpontaneousStochasticity.Reinsert.Close.FirstLoadEstimate
import SpontaneousStochasticity.Reinsert.Close.SignedShellMoments
import SpontaneousStochasticity.Cellprob.RegularLaw
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli

/-! # The two signed first-order loads on the regular sample law -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces.Blocksetup Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Provider.Corrector Gauge
open scoped ENNReal

/-- Inclusion of the regular samples, with the optional sign reversal,
preserves the original shell law. -/
theorem reinsertion_regular_orientation_preserving {d : ℕ} {γ cstar : ℝ}
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P) (adjoint : Bool) :
    let μ : Measure (OmegaReg d γ) := Measure.comap Subtype.val P.toMeasure
    let T : OmegaReg d γ → OmegaReg d γ := if adjoint then negateOmegaReg else id
    MeasurePreserving (Subtype.val ∘ T) μ P.toMeasure := by
  intro μ T
  have hval : MeasurePreserving (Subtype.val : OmegaReg d γ → ShellSequence d) μ P.toMeasure := by
    refine ⟨measurable_subtype_coe, ?_⟩
    have hm := Model.omegaReg_measurableSet (d := d) γ
    rw [show μ = Measure.comap Subtype.val P.toMeasure from rfl, map_comap_subtype_coe hm]
    exact Measure.restrict_eq_self_of_ae_mem
      ((mem_ae_iff_prob_eq_one hm).2 (Model.omegaReg_measure_eq_one P hP))
  have hT : MeasurePreserving T μ μ := by
    cases adjoint
    · exact MeasurePreserving.id _
    · exact Cellprob.cellprob_measurePreserving_negateOmegaReg P hP
  exact hval.comp hT

private theorem reinsertion_load_reverse_band {d : ℕ} {γ : ℝ} (ω : OmegaReg d γ) (a b : ℤ) :
    (finiteShellIncrement (negateOmegaReg ω).1 a b : CoeffField d) =
      -(finiteShellIncrement ω.1 a b : CoeffField d) := by
  funext x
  simp only [finiteShellIncrement_apply, shellReg, ShellField.forgetShell_apply, negateOmegaReg,
    ShellField.negateSequence_apply, ShellField.negate_apply, Finset.sum_neg_distrib, Pi.neg_apply]

private theorem reinsertion_load_negate_field {d : ℕ} (U : Set (Vec d))
    (H : CoeffField d) (w : Vec d → ℝ) :
    reinsertionCenteredLoad U (-H) w = -reinsertionCenteredLoad U H w := by
  have hD (x : Vec d) : blockColumnDivergence (-H) x = -blockColumnDivergence H x := by
    funext j
    simp only [streamDivergence_apply, Pi.neg_apply, Matrix.neg_apply]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change coordDeriv (-(fun y => H y i j)) i x = _
    exact congrFun (coordDeriv_neg (fun y => H y i j) i) x
  funext x
  simp only [reinsertionCenteredLoad, hD, smul_neg, Pi.neg_apply]

/-- At every exponent below 24, the actual signed first-order load has
the moment in sections/05-contraction.tex:321. The input potential and
correction have their order-24 Hölder bounds on the same regular law. -/
theorem exists_reinsertion_regular_first_load_bound (d : ℕ) (cstar : ℝ)
    (hd : 2 ≤ d) (hcstar : 0 < cstar) :
    letI : NeZero d := ⟨by omega⟩
    ∀ Creg : ℝ, Interfaces.Common.isCutoffPairingRegularityConstant d cstar Creg →
    ∀ K1 cH : ℝ, Interfaces.Common.isOmissionBlockEnergyConstants d cstar cH K1 →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
      Creg * Real.sqrt γ₀ + γ₀ ≤ 1 / 4 ∧ 8 * γ₀ ≤ 1 / 128 ∧
      ∀ p : ℝ, 1 ≤ p → p < 24 → ∃ C : ℝ, 0 < C ∧
      ∀ (γ c1 : ℝ), γ ≤ γ₀ → IsContractionRegime γ Creg →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (m h₀ : ℤ),
      Interfaces.Energy.IsActiveEnergyBlock γ cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h₀ →
      ∀ (z : Vec d) (j : ℤ), m + 1 ≤ j → j ≤ m + 3 →
      ∀ (adjoint reverse : Bool),
      let U := openCube z ((3 : ℝ) ^ j)
      let h := Blocks.blockWidth c1 γ
      let σ := (effectiveDiffusivity P hP m ν : ℝ)
      let β := Creg * Real.sqrt γ
      let μ : Measure (OmegaReg d γ) := Measure.comap Subtype.val P.toMeasure
      let T : OmegaReg d γ → OmegaReg d γ := if adjoint then negateOmegaReg else id
      let K : OmegaReg d γ → CoeffField d := fun ω => finiteShellIncrement (T ω).1 m (m + h₀)
      let B : OmegaReg d γ → CoeffField d := fun ω => finiteShellIncrement (T ω).1 (m + h₀) (m + h)
      ∀ (u v : OmegaReg d γ → H1Function U),
      (@AEMeasurable _ _ (borel _) _ (fun ω => (u ω).toScalarL2) μ) →
      (@AEMeasurable _ _ (borel _) _ (fun ω => (v ω).toScalarL2) μ) →
      (∀ᵐ ω ∂μ, ContinuousOn (u ω).toFun U) → (∀ᵐ ω ∂μ, ContinuousOn (v ω).toFun U) →
      let N := fun (w : OmegaReg d γ → H1Function U) ω =>
        ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ))) *
          Pairing.pairingHolderSeminormOn U (1 - β) (w ω).toFun
      ∀ Cpot : ℝ, 0 ≤ Cpot →
      MemLp (N u) 24 μ → eLpNorm (N u) 24 μ ≤ ENNReal.ofReal Cpot →
      MemLp (N v) 24 μ → eLpNorm (N v) 24 μ ≤ ENNReal.ofReal (2 * Cpot) →
      let F := fun ω =>
        (if reverse then -reinsertionCenteredLoad U (K ω) (u ω).toFun
          else reinsertionCenteredLoad U (K ω) (u ω).toFun) +
          reinsertionCenteredLoad U (B ω) (v ω).toFun
      let L := reinsertionScaledLoadSeminorm m j z σ β ∘ F
      MemLp L (ENNReal.ofReal p) μ ∧ eLpNorm L (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (C * Cpot * Real.sqrt γ) := by
  let : NeZero d := ⟨by omega⟩
  intro Creg hreg K1 cH henergy
  obtain ⟨γ₀, hg, hg32, hgReg, hg8, HS⟩ :=
    reinsertion_signed_shell_moments d cstar hd hcstar Creg hreg K1 cH henergy
  obtain ⟨C, hC, HC⟩ := exists_reinsertion_first_load_sum_bound d
  refine ⟨γ₀, hg, hg32, hgReg, hg8, fun p hp hp₂₄ => ?_⟩
  let q := 24 * p / (24 - p)
  have hq : 1 ≤ q := by
    apply (le_div_iff₀ (sub_pos.mpr hp₂₄)).mpr
    linarith only [hp]
  obtain ⟨Cs, hCs, Hs⟩ := HS q hq
  refine ⟨3 * (C * Cs), by positivity, ?_⟩
  intro γ c1 hγ hr P hP ν m h₀ hb z j hmj hj adjoint reverse U h σ β μ T K B
    u v hu hv huc hvc N Cpot hCpot huN huB hvN hvB F L
  let negative := if reverse then !adjoint else adjoint
  let S : OmegaReg d γ → OmegaReg d γ := if negative then negateOmegaReg else id
  let A : OmegaReg d γ → CoeffField d := fun ω => finiteShellIncrement (S ω).1 m (m + h₀)
  have hT := reinsertion_regular_orientation_preserving P hP adjoint
  have hS := reinsertion_regular_orientation_preserving P hP negative
  have hsign (ω : OmegaReg d γ) : A ω = if reverse then -K ω else K ω := by
    cases adjoint <;> cases reverse
    · rfl
    · exact reinsertion_load_reverse_band ω m (m + h₀)
    · rfl
    · have h := reinsertion_load_reverse_band ω m (m + h₀)
      change (finiteShellIncrement ω.1 m (m + h₀) : CoeffField d) =
        -(finiteShellIncrement (negateOmegaReg ω).1 m (m + h₀) : CoeffField d)
      rw [h, neg_neg]
  have hF : F = fun ω => reinsertionCenteredLoad U (A ω) (u ω).toFun +
      reinsertionCenteredLoad U (B ω) (v ω).toFun := by
    funext ω
    dsimp only [F]
    rw [hsign]
    cases reverse
    · rfl
    · exact congrArg (· + reinsertionCenteredLoad U (B ω) (v ω).toFun)
        (reinsertion_load_negate_field U (K ω) (u ω).toFun).symm
  have hmj' : m ≤ j := by omega
  obtain ⟨⟨hA, hAn⟩, _, _⟩ := Hs γ c1 hγ hr P hP ν m h₀ hb z j negative hmj' hj
  obtain ⟨_, ⟨hB, hBn⟩, _⟩ := Hs γ c1 hγ hr P hP ν m h₀ hb z j adjoint hmj' hj
  have hβ : 0 ≤ β := mul_nonneg (zero_le_one.trans hr.2.1) (Real.sqrt_nonneg _)
  have hβ' : β ≤ 1 / 4 := by dsimp only [β]; linarith only [hr.1, hr.2.2.1]
  obtain ⟨hLp, hLn⟩ := HC m j hmj' hj z σ β (effectiveDiffusivity P hP m ν).2 hβ hβ'
    (Subtype.val ∘ S) (Subtype.val ∘ T) hS.measurable hT.measurable m (m + h₀) (m + h₀) (m + h)
    u v hu hv huc hvc huN hvN p hp hp₂₄ hA hB
  have hL : L = reinsertionScaledLoadSeminorm m j z σ β ∘
      (fun ω => reinsertionCenteredLoad U (A ω) (u ω).toFun +
        reinsertionCenteredLoad U (B ω) (v ω).toFun) :=
    congrArg (fun f => reinsertionScaledLoadSeminorm m j z σ β ∘ f) hF
  rw [hL]
  refine ⟨hLp, hLn.trans ?_⟩
  have hpow : (3 : ℝ) ^ (-h₀) ≤ 1 := by
    rw [← zpow_zero (3 : ℝ)]
    exact zpow_le_zpow_right₀ (by norm_num) (by have := hb.2.2.2.2.1; omega)
  have hBn' := hBn.trans (ENNReal.ofReal_le_ofReal
    (mul_le_of_le_one_right (mul_nonneg hCs.le (Real.sqrt_nonneg _)) hpow))
  calc
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal (Cs * Real.sqrt γ) * ENNReal.ofReal Cpot +
        ENNReal.ofReal (Cs * Real.sqrt γ) * ENNReal.ofReal (2 * Cpot)) := by
      gcongr
      · exact hAn
      · exact hBn'
    _ = _ := by
      rw [← ENNReal.ofReal_mul (mul_nonneg hCs.le (Real.sqrt_nonneg _)),
        ← ENNReal.ofReal_mul (mul_nonneg hCs.le (Real.sqrt_nonneg _)),
        ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hC.le]
      congr 1
      ring

end SpontaneousStochasticity.Reinsert
