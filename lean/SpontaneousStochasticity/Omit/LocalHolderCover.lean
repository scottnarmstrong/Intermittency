module

public import SpontaneousStochasticity.Omit.LargePotential
public import SpontaneousStochasticity.Interfaces.Blocksetup
public import SpontaneousStochasticity.Diffstat.Gradients
import SpontaneousStochasticity.Omit.CoverMoments
import SpontaneousStochasticity.Omit.LocalRealization
import SpontaneousStochasticity.Blocksetup.BlockHolder
import SpontaneousStochasticity.Perturb.InterfaceProof
import SpontaneousStochasticity.Fixed.Membership
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # The random Hölder majorant for the expansion potential -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support Homogenization MeasureTheory Pairing
open Interfaces.Blocksetup Interfaces.Energy Grad Blocks Diffstat
open scoped ENNReal

private theorem omission_origin_openCubeSet {d : ℕ} (j : ℤ) :
    openCubeSet (originCube d j) = openCube (0 : Vec d) ((3 : ℝ) ^ j) := by
  ext x
  rw [mem_openCubeSet_originCube_iff]
  constructor
  · intro hx i _
    have hi := hx i
    simp only [Set.mem_Ioo, Pi.zero_apply, zero_sub, zero_add]
    exact ⟨by linarith only [hi.1], by linarith only [hi.2]⟩
  · intro hx i
    have hi := hx i (Set.mem_univ _)
    simp only [Set.mem_Ioo, Pi.zero_apply, zero_sub, zero_add] at hi
    exact ⟨by linarith only [hi.1], by linarith only [hi.2]⟩

/-- On one full-measure event, the neutral stationary potential in either
orientation admits the common Hölder version on the large box. The
measurable upper bound is the finite local maximum of order 24. -/
theorem exists_omission_neutral_holder_cover (d : ℕ) [NeZero d] (cstar : ℝ) (hd : 2 ≤ d) (hcstar : 0 < cstar)
    (Creg K1 cH : ℝ)
    (hCreg : Interfaces.Common.isCutoffPairingRegularityConstant d cstar Creg)
    (hconstants : Interfaces.Common.isOmissionBlockEnergyConstants d cstar cH K1) :
    ∃ C gamma0 : ℝ, 0 < C ∧ 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧
      ∀ gamma : ℝ, gamma ≤ gamma0 → IsContractionRegime gamma Creg →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
          (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h₀ : ℤ),
          IsActiveEnergyBlock gamma cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h₀ →
          ∀ (n : ℤ), m + 1 ≤ n → ∀ (e : Vec d), ‖HilbertVec.ofVec e‖ = 1 →
          ∀ (adjoint : Bool),
          let h := blockWidth c1 gamma
          let β := Creg * Real.sqrt gamma
          let κ := fun ω x => retainedShellSum (m + h) (Finset.Ioc m (m + h₀)) ∅ ω x
          let s : ℝ := if adjoint then -1 else 1
          ∀ {ρ : ℝ} (hκ : IsStationarySkewField P (fun ω x => s • κ ω x) ρ),
          let F := stationaryCorrection hP hκ ν e
          let Q := openCube (0 : Vec d) ((3 : ℝ) ^ (n + 2))
          let W := openCube (0 : Vec d) ((3 : ℝ) ^ (n + 4))
          ∃ M : ShellSequence d → ℝ≥0∞, AEMeasurable M P.toMeasure ∧
            (∫⁻ ω, (M ω) ^ (24 : ℕ) ∂P.toMeasure) ^ (1 / 24 : ℝ) ≤
              (↑(3 ^ (d * (n - m + 3).toNat) : ℕ) : ℝ≥0∞) ^ (1 / 24 : ℝ) * ENNReal.ofReal C ∧
            ∀ᵐ ω ∂P.toMeasure, M ω < ⊤ ∧ ∃ u : H1Function W,
              isBlockPotentialOn e F ω u ∧ ContinuousOn u.toFun (closure Q) ∧
              pairingHolderSeminormOn Q (1 - β) u.toFun ≤
                ENNReal.ofReal ((3 : ℝ) ^ (β * ((n + 2 : ℤ) : ℝ)) * (4 * (d : ℝ))) * M ω := by
  have H := Blocksetup.blockHolderStmt_cond Perturb.perturbedHolderStmt_holds
    Perturb.skewPerturbationDepthTailStmt_holds Fixed.fixedCutoffIStmt_holds
  obtain ⟨C, gamma0, hC, hγ₀, hg32, _, _, hHolder⟩ :=
    H d cstar hd hcstar Creg hCreg K1 cH hconstants
  refine ⟨C, gamma0, hC, hγ₀, hg32, ?_⟩
  intro gamma hgamma hreg P hP ν m c1 h₀ hblock n hmn e he adjoint h β κ s ρ hκ F Q W
  let k := (n - m - 1).toNat
  let V := Perturb.perturbGrid d (n + 1) k
  let z (i : V) := triadicLatticePoint m i.1
  let U (i : V) := openCube (z i) ((3 : ℝ) ^ (m + 1))
  let T (i : V) := openCube (z i) ((3 : ℝ) ^ (m + 2))
  have hs := stationaryCorrection_spec hP hκ ν e
  have hstat : IsShellStationaryGradient P
      (fun ω => Interfaces.Compare.comparisonOrient adjoint ((ν : ℝ) • (1 : Mat d) + κ ω 0)) e F := by
    have heq : (fun ω => Interfaces.Compare.comparisonOrient adjoint ((ν : ℝ) • (1 : Mat d) + κ ω 0)) =
        fun ω => (ν : ℝ) • (1 : Mat d) + s • κ ω 0 := by
      funext ω
      cases adjoint
      · simp [Interfaces.Compare.comparisonOrient, s]
      · simp only [Interfaces.Compare.comparisonOrient, ite_true, s, neg_one_smul,
          Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one]
        change _ + (retainedShellSum _ _ _ ω 0).transpose = _ + -retainedShellSum _ _ _ ω 0
        rw [retainedShellSum_skew]
    rw [heq]
    exact hs
  have hκmem : κ ∈ blockSkewChoices d m h h₀ := by simp [κ, Interfaces.Common.blockSkewChoices]
  have hlocal (i : V) := hHolder gamma hgamma hreg P hP ν m c1 h₀ hblock κ hκmem adjoint e (z i) he F hstat
  choose v hv using hlocal
  let N (i : V) (ω : ShellSequence d) :=
    ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ))) *
      pairingHolderSeminormOn (U i) (1 - β) (v i ω).toFun +
    ENNReal.ofReal ((3 : ℝ) ^ (-m) * normalizedL2On (T i)
      (fun x => (v i ω).toFun x - volumeAverage (T i) (v i ω).toFun))
  let f (ω : ShellSequence d) := Finset.univ.sup (fun i : V => N i ω)
  have hc := omission_cover_moment P.toMeasure Finset.univ N (ENNReal.ofReal C)
    (fun i _ => (hv i).2.1) (fun i _ => (hv i).2.2)
  have hk : (k : ℤ) = n - m - 1 := Int.toNat_of_nonneg (by omega)
  have hvCard : (Finset.univ : Finset V).card = 3 ^ (d * (n - m + 3).toNat) := by
    rw [Finset.card_univ, Fintype.card_coe, Perturb.perturbGrid_card]
    congr 2
    omega
  rw [hvCard] at hc
  refine ⟨f, hc.1, hc.2, ?_⟩
  have hb : (∫⁻ ω, (f ω) ^ (24 : ℕ) ∂P.toMeasure) ≠ ∞ := by
    intro ht
    have he := hc.2
    change (∫⁻ ω, f ω ^ (24 : ℕ) ∂P.toMeasure) ^ (1 / 24 : ℝ) ≤ _ at he
    rw [ht, ENNReal.top_rpow_of_pos (by norm_num)] at he
    exact (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by simp))
      ENNReal.ofReal_ne_top) (top_unique he)
  have hfin : ∀ᵐ ω ∂P.toMeasure, f ω < ⊤ := by
    filter_upwards [ae_lt_top' (hc.1.pow_const (24 : ℕ)) hb] with ω hw
    by_contra ht
    change (f ω) ^ (24 : ℕ) < ∞ at hw
    rw [top_unique (le_of_not_gt ht), ENNReal.top_pow (by norm_num)] at hw
    exact (lt_irrefl _) hw
  have hu := ae_omission_stationary_gradient_on_boxes hP hκ ν e
  filter_upwards [hfin, hu, ae_all_iff.2 fun i : V => (hv i).1] with ω hfinω huω hω
  obtain ⟨_, hglobal⟩ := huω
  have hbox : ∃ t : H1Function W, t.grad = fun x => e + (shellRealization F ω x).toVec := by
    change ∃ t : H1Function (openCube (0 : Vec d) ((3 : ℝ) ^ (n + 4))),
      t.grad = fun x => e + (shellRealization F ω x).toVec
    rw [← omission_origin_openCubeSet]
    obtain ⟨t, _, hg, _⟩ := hglobal (originCube d (n + 4))
    exact ⟨t, hg⟩
  obtain ⟨u, huGrad⟩ := hbox
  have huGrad' : isBlockPotentialOn e F ω u := ae_of_all _ (congrFun huGrad)
  have hUT (i : V) : U i ⊆ T i := by
    change openCube (z i) ((3 : ℝ) ^ (m + 1)) ⊆ openCube (z i) ((3 : ℝ) ^ (m + 2))
    rw [Classical.openCube_eq_supBall _ (by positivity), Classical.openCube_eq_supBall _ (by positivity)]
    exact Metric.ball_subset_ball (div_le_div_of_nonneg_right
      (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num))
  have hU (i : V) : IsOpen (U i) := by
    change IsOpen (openCube (z i) ((3 : ℝ) ^ (m + 1)))
    rw [Classical.openCube_eq_supBall _ (by positivity)]
    exact Metric.isOpen_ball
  let vv (i : V) := (v i ω).restrict (hU i) (hUT i)
  have hvv (i : V) : (vv i).grad =ᵐ[volumeMeasureOn (U i)] u.grad := by
    have he := (hω i).filter_mono (ae_mono (Measure.restrict_mono (hUT i) le_rfl))
    exact he.trans (ae_of_all _ fun x => (congrFun huGrad x).symm)
  have hloc (i : V) : pairingHolderSeminormOn (U i) (1 - β) (vv i).toFun ≤
      ENNReal.ofReal ((3 : ℝ) ^ (β * (m : ℝ)) * (f ω).toReal) := by
    have hmul : ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ))) *
        pairingHolderSeminormOn (U i) (1 - β) (vv i).toFun ≤ f ω :=
      (le_add_of_nonneg_right bot_le : _ ≤ N i ω).trans
        (Finset.le_sup (f := fun i : V => N i ω) (Finset.mem_univ i))
    have ht := mul_le_mul_right hmul (ENNReal.ofReal ((3 : ℝ) ^ (β * (m : ℝ))))
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num),
      show β * (m : ℝ) + -β * (m : ℝ) = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
      ← ENNReal.ofReal_toReal hfinω.ne, ← ENNReal.ofReal_mul (by positivity)] at ht
    exact ht
  have hCreg1 := hreg.2.1
  have hβ : 0 ≤ β := mul_nonneg (zero_le_one.trans hCreg1) (Real.sqrt_nonneg _)
  have hβ₁ : β ≤ 1 / 4 := by
    have hh := hreg.2.2.1
    dsimp only [β]
    linarith only [hh, hreg.1]
  obtain ⟨w, _, hw, hwQ, hseminorm⟩ := exists_omission_large_holder_potential
    (Nat.one_le_of_lt (by omega : 0 < d)) m n hmn hβ hβ₁ ENNReal.toReal_nonneg u vv hvv hloc
  have hwPotential : isBlockPotentialOn e F ω w := by
    change w.grad =ᵐ[volume.restrict W] blockGradientRealization e F ω
    rw [hw]
    exact huGrad'
  refine ⟨hfinω, w, hwPotential, hwQ, hseminorm.trans_eq ?_⟩
  rw [← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hfinω.ne]

end SpontaneousStochasticity.Omit
