module

public import SpontaneousStochasticity.Reinsert.Close.BlockPotentials
public import SpontaneousStochasticity.Reinsert.Close.CenteredLoadVersion
import SpontaneousStochasticity.Reinsert.Close.RegularFirstLoads
import SpontaneousStochasticity.Reinsert.BlockLoadEquations
import SpontaneousStochasticity.Resolvent.Killed.Variational

/-! # The common local first-order inputs of reinsertion -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces Interfaces.Blocksetup Blocks Gauge Grad
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open scoped ENNReal

/-- The first-order load of sections/05-contraction.tex:309,
with the opposite sign on the lower increment for the reflected block. -/
@[expose] noncomputable def reinsertionFirstLoad {d : ℕ} (U : Set (Vec d))
    (reverse : Bool) (K B : CoeffField d) (u v : Vec d → ℝ) : Vec d → Vec d :=
  (if reverse then -reinsertionCenteredLoad U K u else reinsertionCenteredLoad U K u) +
    reinsertionCenteredLoad U B v

private theorem reinsertion_local_signed_equations {d : ℕ} {γ : ℝ} (hg : 0 < γ)
    (ν : ℝ) (m h h₀ j : ℤ) (h₀n : 0 ≤ h₀) (h₀h : h₀ ≤ h) (z : Vec d) (ω : OmegaReg d γ)
    (u : Option Bool → H1Function (openCube z ((3 : ℝ) ^ j)))
    (hu : ∀ sign, IsDivFormWeakSolutionOn
      (fun x => ν • (1 : Mat d) + reinsertionBlockSkew m h h₀ sign ω.1 x)
      (openCube z ((3 : ℝ) ^ j)) (u sign) 0) :
    let U := openCube z ((3 : ℝ) ^ j)
    let A : CoeffField d := coefficientCutoff ν m (cutoffSampleOfOmegaReg hg ω)
    let K : CoeffField d := finiteShellIncrement ω.1 m (m + h₀)
    let B : CoeffField d := finiteShellIncrement ω.1 (m + h₀) (m + h)
    ∀ reverse : Bool, IsDivFormWeakSolutionOn A U (u (some reverse) - u none)
      (reinsertionFirstLoad U reverse K B (u (some reverse)).toFun (u (some reverse) - u none).toFun) := by
  intro U A K B reverse
  have hp := hu (some false)
  have hn := hu (some true)
  have hneutral := hu none
  rw [← reinsertion_physical_block_coefficients hg ν m h h₀ h₀n h₀h ω (some false)] at hp
  rw [← reinsertion_physical_block_coefficients hg ν m h h₀ h₀n h₀h ω (some true)] at hn
  rw [← reinsertion_physical_block_coefficients hg ν m h h₀ h₀n h₀h ω none] at hneutral
  obtain ⟨hpos, hneg, _⟩ := reinsertion_shell_load_equations hg ω ν m h h₀ j z
    (u (some false)) (u (some true)) (u none) hp hn hneutral
  cases reverse
  · exact hpos
  · exact hneg

/-- The local potentials and the two centered loads of
sections/05-contraction.tex:303–321. For each cube and orientation,
the same realizations satisfy both correction equations and all the
subcritical load moments. -/
theorem exists_reinsertion_local_block_loads (d : ℕ) (cstar : ℝ)
    (hd : 2 ≤ d) (hcstar : 0 < cstar) :
    letI : NeZero d := ⟨by omega⟩
    ∀ Creg : ℝ, Common.isCutoffPairingRegularityConstant d cstar Creg →
    ∀ K1 cH : ℝ, Common.isOmissionBlockEnergyConstants d cstar cH K1 →
    ∃ Cpot γ₀ : ℝ, 0 < Cpot ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
      Creg * Real.sqrt γ₀ + γ₀ ≤ 1 / 4 ∧ 8 * γ₀ ≤ 1 / 128 ∧
    ∃ C : Set.Ico (1 : ℝ) 24 → ℝ, (∀ p, 0 < C p) ∧
    ∀ (γ : ℝ) (hg : 0 < γ), γ ≤ γ₀ → IsContractionRegime γ Creg →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P),
    ∀ (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h₀ : ℤ),
      Energy.IsActiveEnergyBlock γ cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h₀ →
    let h := blockWidth c1 γ
    let β := Creg * Real.sqrt γ
    let σ := (effectiveDiffusivity P hP m ν : ℝ)
    ∀ (e z : Vec d), ‖HilbertVec.ofVec e‖ = 1 →
    ∀ (j : ℤ), m + 1 ≤ j → j ≤ m + 3 →
    ∀ F : Option Bool → ShellGradientL2 P,
      (∀ sign, IsShellStationaryGradient P
        (fun ω => ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ sign ω 0) e (F sign)) →
    ∀ adjoint : Bool,
    let U := openCube z ((3 : ℝ) ^ j)
    let μ : Measure (OmegaReg d γ) := Measure.comap Subtype.val P.toMeasure
    let T : OmegaReg d γ → OmegaReg d γ := if adjoint then negateOmegaReg else id
    let A : OmegaReg d γ → CoeffField d :=
      fun ω => coefficientCutoff ν.1 m (cutoffSampleOfOmegaReg hg (T ω))
    let K : OmegaReg d γ → CoeffField d := fun ω => finiteShellIncrement (T ω).1 m (m + h₀)
    let B : OmegaReg d γ → CoeffField d := fun ω => finiteShellIncrement (T ω).1 (m + h₀) (m + h)
    ∃ u : Option Bool → OmegaReg d γ → H1Function U,
      let δ := fun (reverse : Bool) ω => u (some reverse) ω - u none ω
      let F₁ := fun (reverse : Bool) ω =>
        reinsertionFirstLoad U reverse (K ω) (B ω) (u (some reverse) ω).toFun (δ reverse ω).toFun
      (∀ᵐ ω ∂μ, (∀ sign, Energy.isBlockPotentialOn e (F sign) (T ω).1 (u sign ω) ∧
        ContinuousOn (u sign ω).toFun U) ∧
        ∀ reverse, IsDivFormWeakSolutionOn (A ω) U (δ reverse ω) (F₁ reverse ω)) ∧
      (∀ sign,
        (@AEMeasurable _ _ (borel _) _ (fun ω => (u sign ω).toScalarL2) μ) ∧
        let N := fun ω => ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ))) *
          Pairing.pairingHolderSeminormOn U (1 - β) (u sign ω).toFun
        MemLp N 24 μ ∧ eLpNorm N 24 μ ≤ ENNReal.ofReal Cpot) ∧
      ∀ (reverse : Bool) (p : Set.Ico (1 : ℝ) 24),
        let L := reinsertionScaledLoadSeminorm m j z σ β ∘ F₁ reverse
        MemLp L (ENNReal.ofReal p.1) μ ∧
          eLpNorm L (ENNReal.ofReal p.1) μ ≤ ENNReal.ofReal (C p * Real.sqrt γ) := by
  classical
  let : NeZero d := ⟨by omega⟩
  intro Creg hreg K1 cH henergy
  obtain ⟨Cpot, g₁, hCpot, hg₁, h32, hα, h8, HP⟩ :=
    exists_reinsertion_regular_block_potentials d cstar hd hcstar Creg hreg K1 cH henergy
  obtain ⟨g₂, hg₂, _, _, _, HL⟩ :=
    exists_reinsertion_regular_first_load_bound d cstar hd hcstar Creg hreg K1 cH henergy
  have hex (p : Set.Ico (1 : ℝ) 24) := HL p.1 p.2.1 p.2.2
  choose C hC HC using hex
  have hCreg := hreg.choose_spec.choose_spec.choose_spec.2.2.1
  let g := min g₁ g₂
  have hg1 : g ≤ g₁ := min_le_left _ _
  have hg2 : g ≤ g₂ := min_le_right _ _
  have hαg : Creg * Real.sqrt g + g ≤ 1 / 4 :=
    (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg1)
      (zero_le_one.trans hCreg)) hg1).trans hα
  refine ⟨Cpot, g, hCpot, lt_min hg₁ hg₂, hg1.trans h32, hαg,
    (mul_le_mul_of_nonneg_left hg1 (by norm_num)).trans h8, fun p => C p * Cpot,
    fun p => mul_pos (hC p) hCpot, ?_⟩
  intro γ hg hγ hr P hP ν m c1 h₀ hb h β σ e z he j hmj hj F hF adjoint U μ T A K B
  obtain ⟨u, hU, hV⟩ := HP γ (hγ.trans hg1) hr P hP ν m c1 h₀ hb e z he j hmj hj F hF adjoint
  refine ⟨u, ?_, hV, ?_⟩
  · filter_upwards [hU] with ω hw
    have hh₀ := hb.2.2.2.2.1
    have hh₀h := hb.2.2.2.2.2
    exact ⟨fun sign => ⟨(hw sign).1, (hw sign).2.1⟩,
      reinsertion_local_signed_equations hg ν.1 m h h₀ j (by omega)
        (by change 4 * h₀ ≤ h at hh₀h; omega) z (T ω) (fun sign => u sign ω)
        (fun sign => (hw sign).2.2)⟩
  · intro reverse p L
    let w := u (some reverse)
    let v := u none
    have hwc := hU.mono fun ω hw => (hw (some reverse)).2.1
    have hvc := hU.mono fun ω hw => (hw none).2.1
    have hdom := Resolvent.killed_openCube_domain z ((3 : ℝ) ^ j)
    let : IsFiniteMeasure (volumeMeasureOn U) := hdom.isFiniteMeasure_restrict_volume
    have hβ : 0 ≤ 1 - β := by
      dsimp only [β]
      linarith only [hr.1, hr.2.2.1]
    obtain ⟨hδ, hδc, hδN, hδbound⟩ := reinsertion_holder_difference_moment hdom.isOpen (1 - β) hβ
      (ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ)))) w v (hV (some reverse)).1 (hV none).1 hwc hvc
      (hV (some reverse)).2.1 (hV none).2.1
    have hδbound' := hδbound.trans (add_le_add (hV (some reverse)).2.2 (hV none).2.2)
    rw [← ENNReal.ofReal_add hCpot.le hCpot.le,
      show Cpot + Cpot = 2 * Cpot by ring] at hδbound'
    exact HC p γ c1 (hγ.trans hg2) hr P hP ν m h₀ hb z j hmj hj adjoint reverse
      w (fun ω => w ω - v ω) (hV (some reverse)).1 hδ hwc hδc Cpot hCpot.le
      (hV (some reverse)).2.1 (hV (some reverse)).2.2 hδN hδbound'

end SpontaneousStochasticity.Reinsert
