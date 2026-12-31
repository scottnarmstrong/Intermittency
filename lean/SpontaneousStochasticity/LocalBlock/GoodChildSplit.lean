module

public import SpontaneousStochasticity.LocalBlock.GoodBasisData
public import SpontaneousStochasticity.LocalBlock.DirichletSplit
import SpontaneousStochasticity.LocalBlock.GoodForcedCorrection
import SpontaneousStochasticity.LocalBlock.WindowLoad
import SpontaneousStochasticity.LocalBlock.WindowEquation
import SpontaneousStochasticity.LocalBlock.ChildLoad
import SpontaneousStochasticity.LocalBlock.RemainderValue
import SpontaneousStochasticity.LocalBlock.SignedViscous
import SpontaneousStochasticity.Perturb.SmoothLoad

/-! # The Dirichlet split of the top witness on a good child -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support Algsuperdiff.Section3.Cutoff
open Interfaces.Dirmean Interfaces.Blocksetup Pairing
open scoped ENNReal

/-- On the regular and good events, recenter the load on the child and
split each top witness using its affine approximation on that child.
The statement keeps the affine, forced and harmonic value errors on the
physical child window and applies to either orientation. -/
theorem localBlock_goodChildSplit (d : ℕ) (hd : 2 ≤ d) :
    letI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ, 0 < C ∧
    ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
      (hγ : 0 < γ) (ν : {v : ℝ // 0 < v}) (ω : OmegaReg d γ)
      (Creg δ : ℝ) (m h k r : ℤ) (hk : 2 ≤ k) (_hh : 4 * (k - 1) ≤ h)
      (y z : Vec d) (b : Bool),
      let q := m + k + 2
      let Q := openCube y ((3 : ℝ) ^ q)
      let V := openCube (0 : Vec d) ((3 : ℝ) ^ (m + h + 1))
      let s := (effectiveDiffusivity P hP m ν).1
      let st := (effectiveDiffusivity P hP (m + h) ν).1
      let β := Creg * Real.sqrt γ
      let K := pairingLocalCutoffField (m + h) 0 ω.1
      let Kb := if b then pairingAdjoint K else K
      let A : CoeffField d := fun x => ν.1 • (1 : Mat d) +
        (if b then -1 else (1 : ℝ)) • cutoff m (Gauge.cutoffSampleOfOmegaReg hγ ω) x
      0 < β → β + γ ≤ 1 / 4 → 0 ≤ δ →
      (3 : ℝ) ^ (β * (h : ℝ)) ≤ 2 →
      st ≤ 5 / 3 * (3 : ℝ) ^ (γ * (h : ℝ)) * s →
      q ≤ r → Q ⊆ openCube z ((3 : ℝ) ^ r) → Q ⊆ V →
      Blocks.blockDerivativeSize r z (Blocks.normalizedUpperBlock P hP ν m h 0 ω.1) ≤ δ →
      ω.1 ∈ localBlock_childGood hP ν Creg δ 40 m k hk y →
      ∀ (u : H1Function V) (F : Vec d → Vec d), IsLocalPairingSolution (m + h) β ν st Kb u F →
      ∀ (p : Vec d) (c E : ℝ),
        (3 : ℝ) ^ (-(m + k)) * normalizedL2On Q (fun x => u.toFun x - vecDot p x - c) ≤ E →
      ∀ (v : Fin d → H1Function Q), (∀ i, isDirichletCellPotential Q A (basisVec i) (v i)) →
      ∃ (η : H1Function Q) (w : H10Function Q) (g : Vec d → Vec d),
        IsDivFormWeakSolutionOn A Q η 0 ∧ IsDivFormWeakSolutionOn A Q w.toH1Function g ∧
        ContinuousOn g (closure Q) ∧
        (∀ x, u.grad x = (∑ i, p i • (v i).grad x) + η.grad x + w.grad x) ∧
        ENNReal.ofReal (s⁻¹ * (3 : ℝ) ^ ((1 - β) * (q : ℝ))) *
            pairingHolderSeminormOn Q (1 - β) (HilbertVec.ofVec ∘ g) ≤
          ENNReal.ofReal (C * (δ + (3 : ℝ) ^ (-(h : ℝ) / 2))) ∧
        (3 : ℝ) ^ (-(m + k)) * normalizedL2On Q η.toFun ≤
          E + C * ((∑ i, |p i|) * δ + (δ + (3 : ℝ) ^ (-(h : ℝ) / 2))) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨CL, hCL, HL⟩ := localBlock_windowLoad d
  obtain ⟨CB, hCB, HB⟩ := localBlock_goodBasisData d hd
  obtain ⟨CW, hCW, HW⟩ := localBlock_goodForcedCorrection d
  let C := CB + 54 * CL * (CW + 1)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro γ cstar P hP hγ ν ω Creg δ m h k r hk hh y z b q Q V s st β K Kb A
    hβ hβγ hδ hscale hst hqr hQr hQV hUpper hgood u F hu p c E hE v hv
  have hs : 0 < s := (effectiveDiffusivity P hP m ν).2
  have hβ₁ : β ≤ 1 / 4 := by linarith only [hγ, hβγ]
  let ℓ := k - 1
  let j := m + ℓ
  have hq : j + 3 = q := by dsimp only [q, j, ℓ]; omega
  have hDer := localBlock_childDerivativeSize_le hP ν m h r q hqr z y ω.1 δ hδ hQr hUpper
  let H : CoeffField d := fun x => (if b then -1 else (1 : ℝ)) • finiteShellIncrement ω.1 m (m + h) x
  let g (x : Vec d) := F x + (u.toFun x - volumeAverage Q u.toFun) • blockColumnDivergence H x
  have hder' : Blocks.blockDerivativeSize (j + 3) y
      (Blocks.normalizedUpperBlock P hP ν m h 0 ω.1) ≤ 2 * δ := by rwa [hq]
  have hsub : openCube y ((3 : ℝ) ^ (j + 3)) ⊆ V := by rwa [hq]
  obtain ⟨hg, hLg⟩ := HL hP ν β m h ℓ y V ω.1 b (2 * δ) (by dsimp only [ℓ]; omega) hh hβ.le
    hβ₁ hβγ (by positivity) hscale hst hder' hsub u.toFun F hu.1 hu.2.1 hu.2.2.1
  simp only [show m + ℓ + 3 = q from hq] at hg hLg
  let B := δ + (3 : ℝ) ^ (-(h : ℝ) / 2)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hg' : ContinuousOn g (closure Q) := hg
  have hG := (localBlock_rescaleHolderLoad_le q j (by omega) hβ.le (by linarith only [hβ₁]) hs
    g (le_rfl : Q ⊆ Q)).trans (mul_le_mul_right hLg 27)
  have hG' : ENNReal.ofReal (s⁻¹ * (3 : ℝ) ^ ((1 - β) * (q : ℝ))) *
      pairingHolderSeminormOn Q (1 - β) (HilbertVec.ofVec ∘ g) ≤ ENNReal.ofReal (54 * CL * B) := by
    refine hG.trans ?_
    have h27 (a : ℝ) : (27 : ℝ≥0∞) * ENNReal.ofReal a = ENNReal.ofReal (27 * a) := by
      conv_lhs => lhs; rw [← ENNReal.ofReal_ofNat]
      rw [← ENNReal.ofReal_mul (by norm_num)]
    rw [h27]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [B]
    nlinarith only [mul_nonneg hCL.le (show 0 ≤ (3 : ℝ) ^ (-(h : ℝ) / 2) by positivity)]
  let QD := Resolvent.killed_openCube_domain y ((3 : ℝ) ^ q)
  let u' := u.restrict QD.isOpen hQV
  have hu' : IsDivFormWeakSolutionOn A Q u' g :=
    localBlock_windowEquation hγ ω ν.1 m h (by omega) 0 y q b u F hu.2.1 hQV hu.2.2.2
  let : IsFiniteMeasure (volume.restrict Q) := QD.isFiniteMeasure_restrict_volume
  have hgL : MemVectorL2 Q g := by
    have hh := Perturb.perturb_memLp_top_of_continuousOn_closure QD.isOpen.measurableSet
      QD.isBoundedDomain.isBounded.isCompact_closure hg'
    exact hh.mono_exponent (by simp)
  obtain ⟨_, Λ, hA⟩ := localBlock_signedCutoff_elliptic hγ ν ω m q y b
  let c₀ := H1Function.ofContDiffOnIsOpenBoundedConvexDomain QD
    (contDiff_const : ContDiff ℝ 1 fun _ : Vec d => c)
  have hc₀ (x : Vec d) : c₀.toFun x = c := rfl
  have hcg (x : Vec d) : c₀.grad x = 0 := by
    funext i
    change (fderiv ℝ (fun _ : Vec d => c) x) (basisVec i) = 0
    rw [fderiv_fun_const]
    rfl
  obtain ⟨η, w, hη, hw, huSplit, _⟩ := localBlock_dirichletSplit QD ν.2 hA u' g hgL hu' p c v hv c₀ hc₀ hcg
  obtain ⟨_, hwV⟩ := HW hP hγ ν ω m k hk y b Creg δ β (54 * CL * B) hβ hβ₁
    (by positivity) hgood g w hw hg' hG'
  have hunit (i : Fin d) : ‖HilbertVec.ofVec (basisVec i)‖ = 1 := by
    have hsq : ‖HilbertVec.ofVec (basisVec i)‖ ^ 2 = 1 := by
      rw [HilbertVec.norm_sq_eq_vecDot]
      exact vecNormSq_basisVec i
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hsq.trans (one_pow _).symm)
  have hvVal (i : Fin d) :
      (3 : ℝ) ^ (-(m + k)) * normalizedL2On Q (fun x => (v i).toFun x - x i) ≤ CB * δ := by
    have hh := (HB hP hγ ν ω m k hk y b Creg δ hδ hgood (basisVec i) (v i) (hunit i) (hv i)).2
    simpa only [vecDot_basisVec_left] using hh
  have hvAff (i : Fin d) : ∃ l : H1Function Q, ∀ x, l.toFun x = x i := by
    obtain ⟨l, hl, _, _⟩ := (hv i).1
    exact ⟨l, fun x => (hl x).trans (vecDot_basisVec_left i x)⟩
  refine ⟨η, w, g, hη, hw, hg', ?_, hG'.trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
  · intro x
    have hh := congrArg (fun w : H1Function Q => w.grad x) huSplit
    simp only [H1Function.add_grad, H1Function.sum_grad, H1Function.smul_grad, hcg, add_zero] at hh
    exact hh
  · have hCC : 54 * CL ≤ C := by dsimp only [C]; nlinarith only [hCB, mul_pos hCL hCW]
    exact mul_le_mul_of_nonneg_right hCC hB
  · have hh := localBlock_remainderValue_le u' η w.toH1Function c₀ v p c hc₀ hvAff huSplit
      ((3 : ℝ) ^ (-(m + k))) E (CB * δ) (CW * (54 * CL * B)) (by positivity) hE hvVal hwV
    refine hh.trans ?_
    have hCB' : CB ≤ C := by dsimp only [C]; exact le_add_of_nonneg_right (by positivity)
    have hCW' : CW * (54 * CL) ≤ C := by
      dsimp only [C]
      nlinarith only [hCB, hCL]
    have hn : 0 ≤ (∑ i, |p i|) * δ := by positivity
    have hu := mul_le_mul_of_nonneg_right hCB' hn
    have hw := mul_le_mul_of_nonneg_right hCW' hB
    change _ ≤ E + C * ((∑ i, |p i|) * δ + B)
    linarith only [hu, hw]

end SpontaneousStochasticity.LocalBlock
