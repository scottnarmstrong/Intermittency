module

public import SpontaneousStochasticity.LocalBlock.GoodParentAffine
public import SpontaneousStochasticity.LocalBlock.GoodChildSplit
public import SpontaneousStochasticity.LocalBlock.TranslatedCellMatrix
import SpontaneousStochasticity.Dirmean.LocalPairing
import Homogenization.Ambient.BlockMatrix

/-! # Common parent slopes and the signed child decompositions -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open Interfaces.Dirmean Interfaces.Blocksetup Pairing
open scoped ENNReal

private theorem localBlock_slopeSum_le {d : ℕ} (p : Vec d) (K : ℝ) (hp : vecNorm p ≤ K) :
    (∑ i, |p i|) ≤ d * K := by
  calc
    _ ≤ ∑ _i : Fin d, K := by
      apply Finset.sum_le_sum
      intro i _
      have hn : vecNorm (basisVec i) = 1 := by
        have hh := vecNorm_sq_eq_vecNormSq (basisVec i)
        rw [vecNormSq_basisVec] at hh
        exact (sq_eq_sq₀ (vecNorm_nonneg _) zero_le_one).1 (hh.trans (one_pow _).symm)
      have hh := abs_vecDot_le_vecNorm_mul_vecNorm (basisVec i) p
      rw [hn, one_mul, vecDot_basisVec_left] at hh
      exact hh.trans hp
    _ = _ := by simp

/-- On a good parent the two signed top witnesses have one slope each.
On each assigned child their gradients split using the affine-trace
potentials defining the translated raw matrix. The child value errors
and the child load have the same quantitative sizes on all children. -/
theorem localBlock_goodParentChildren (d : ℕ) (hd : 2 ≤ d) :
    letI : NeZero d := ⟨by omega⟩
    ∃ C' C ε : ℝ, 0 < C' ∧ 0 < C ∧ 0 < ε ∧
    ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
      (hγ : 0 < γ) (ν : {v : ℝ // 0 < v}) (ω : OmegaReg d γ)
      (m h k k1 k2 : ℤ) (hk : 2 ≤ k) (_hk1 : 0 ≤ k1) (_hk2 : 3 ≤ k2)
      (_hh : 4 * (k + k1 + k2) ≤ h) (z : Vec d) (Creg δ Cψ : ℝ)
      (Z : Finset (Vec d)) (ψ : Vec d → ℝ) (hψ : isDirichletCellBump (m + k) Cψ ψ),
      let n1 := m + k + k1
      let n2 := n1 + k2
      let t := (effectiveDiffusivity P hP (m + h) ν).1
      let s := effectiveDiffusivity P hP m ν
      let β := Creg * Real.sqrt γ
      let V := openCube (0 : Vec d) ((3 : ℝ) ^ (m + h + 1))
      let R := openCube z ((3 : ℝ) ^ (n2 + 3))
      let K := pairingLocalCutoffField (m + h) 0 ω.1
      let Kb (b : Bool) := if b then pairingAdjoint K else K
      let κ := cutoff m (Gauge.cutoffSampleOfOmegaReg hγ ω)
      let a (b : Bool) : CoeffField d := fun x => ν.1 • (1 : Mat d) +
        (if b then -1 else (1 : ℝ)) • κ x
      0 < β → β + γ ≤ 1 / 4 → 0 ≤ δ → δ ≤ 1 →
      (3 : ℝ) ^ (β * (h : ℝ)) ≤ 2 →
      t ≤ 5 / 3 * (3 : ℝ) ^ (γ * (h : ℝ)) * s.1 →
      δ + (3 : ℝ) ^ (-(h : ℝ) / 2) ≤ ε →
      Blocks.blockDerivativeSize (n2 + 3) z (Blocks.normalizedUpperBlock P hP ν m h 0 ω.1) ≤ δ →
      ω.1 ∈ localBlock_parentGood hP ν Creg δ 40 m k hk n2 z Z →
      R ⊆ V →
      (∀ y ∈ Z, openCube y ((3 : ℝ) ^ (m + k + 2)) ⊆ openCube z ((3 : ℝ) ^ (n1 + 2))) →
      ∀ (u : Bool → H1Function V) (F : Bool → Vec d → Vec d),
        (∀ b, IsLocalPairingSolution (m + h) β ν t (Kb b) (u b) (F b)) →
        ∃ p : Bool → Vec d, (∀ b, vecNorm (p b) ≤ C') ∧
        ∀ y ∈ Z,
          let j := m + k + 2
          let W := openCube y ((3 : ℝ) ^ j)
          let Q := openCube y ((3 : ℝ) ^ (m + k))
          let E := C * ((3 : ℝ) ^ (-k2) + (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((k1 + k2 : ℤ) : ℝ)) *
            (δ + (3 : ℝ) ^ (-(h : ℝ) / 2)) + δ)
          let B := C * (δ + (3 : ℝ) ^ (-(h : ℝ) / 2))
          ∃ (v : Bool → Fin d → H1Function W) (η : Bool → H1Function W)
            (w : Bool → H10Function W) (g : Bool → Vec d → Vec d),
            (∀ b i, isDirichletCellPotential W (a b) (basisVec i) (v b i)) ∧
            (∀ b, IsDivFormWeakSolutionOn (a b) W (η b) 0) ∧
            (∀ b, IsDivFormWeakSolutionOn (a b) W (w b).toH1Function (g b)) ∧
            (∀ b, ContinuousOn (g b) (closure W)) ∧
            (∀ b x, (u b).grad x = (∑ i, p b i • (v b i).grad x) + (η b).grad x + (w b).grad x) ∧
            (∀ b, (3 : ℝ) ^ (-(m + k)) * normalizedL2On W (η b).toFun ≤ E) ∧
            (∀ b, ENNReal.ofReal (s.1⁻¹ * (3 : ℝ) ^ ((1 - β) * (j : ℝ))) *
                pairingHolderSeminormOn W (1 - β) (HilbertVec.ofVec ∘ g b) ≤ ENNReal.ofReal B) ∧
            ∀ i j, localBlock_cellMatrix m k ν s Cψ ψ hψ (ShellField.translateSequence y ω.1) i j =
              (ν.1 / s.1) * volumeAverage Q
                (fun x => ψ (x - y) * vecDot ((v false i).grad x) ((v true j).grad x)) := by
  classical
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C', C₀, ε, hC', hC₀, hε, HA⟩ := localBlock_goodParentAffine d hd
  obtain ⟨C₁, hC₁, HS⟩ := localBlock_goodChildSplit d hd
  let C := C' + C₀ + C₁ * ((d : ℝ) * C' + 1)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C', C, ε, hC', hC, hε, ?_⟩
  intro γ cstar P hP hγ ν ω m h k k1 k2 hk hk1 hk2 hh z Creg δ Cψ Z ψ hψ
    n1 n2 t s β V R K Kb κ a hβ hβγ hδ hδ₁ hscale hst hsmall hUpper hgood hRV hZ u F hu
  choose p hp hA using fun b : Bool => HA hP hγ ν ω m h k k1 k2 hk hk1 hk2 hh 0 z b Creg δ Z
    hβ hβγ hδ hδ₁ hscale hst hsmall hUpper hgood hRV (u b) (F b) (hu b)
  refine ⟨p, hp, ?_⟩
  intro y hy j W Q E B
  have hW := hZ y hy
  have hWR : W ⊆ R := hW.trans (Dirmean.dirichlet_openCube_mono z (by dsimp only [n2]; omega))
  have hgood' : ω.1 ∈ localBlock_childGood hP ν Creg δ 40 m k hk y :=
    Set.mem_iInter.1 (Set.mem_iInter.1 hgood.2 y) hy
  obtain ⟨v₀, v₁, hv₀, hv₁, hM⟩ := localBlock_translatedCellMatrix_agree hγ m k ν s Cψ ψ hψ ω y
  let v (b : Bool) := if b then v₁ else v₀
  have hv (b : Bool) (i : Fin d) : isDirichletCellPotential W (a b) (basisVec i) (v b i) := by
    cases b
    · simpa only [a, κ, v, Bool.false_eq_true, ite_false, one_smul] using hv₀ i
    · have he : (fun x => (ν.1 • (1 : Mat d) + κ x).transpose) = a true := by
        funext x
        rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one]
        simp only [a, κ, ite_true, neg_one_smul, cutoff_skew]
      have h := hv₁ i
      change isDirichletCellPotential W (fun x => (ν.1 • (1 : Mat d) + κ x).transpose)
        (basisVec i) (v₁ i) at h
      rw [he] at h
      exact h
  let B₀ := δ + (3 : ℝ) ^ (-(h : ℝ) / 2)
  let R₀ := (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((k1 + k2 : ℤ) : ℝ))
  let E₀ := C' * (3 : ℝ) ^ (-k2) + C₀ * R₀ * B₀
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  have hR₀ : 1 ≤ R₀ := by
    have hh : (0 : ℝ) ≤ ((k1 + k2 : ℤ) : ℝ) := by exact_mod_cast (show 0 ≤ k1 + k2 by omega)
    exact Real.one_le_rpow (by norm_num) (by positivity)
  have hB₁ : C₁ * B₀ ≤ B := by
    apply mul_le_mul_of_nonneg_right _ hB₀
    dsimp only [C]
    nlinarith only [hC', hC₀, mul_nonneg (show 0 ≤ (d : ℝ) * C' by positivity) hC₁.le]
  have hE₁ (b : Bool) : E₀ + C₁ * ((∑ i, |p b i|) * δ + B₀) ≤ E := by
    have hdp := mul_le_mul_of_nonneg_right (localBlock_slopeSum_le _ _ (hp b)) hδ
    have hR := le_mul_of_one_le_left hB₀ hR₀
    have hA₁ := mul_le_mul_of_nonneg_left hdp hC₁.le
    change _ ≤ C * ((3 : ℝ) ^ (-k2) + R₀ * B₀ + δ)
    have hCC : 0 ≤ (d : ℝ) * C' * C₁ := by positivity
    have hC₀' : C₀ + C₁ ≤ C := by
      dsimp only [C]
      nlinarith only [hC', hCC]
    have hC'' : C' ≤ C := by dsimp only [C]; linarith only [hC₀, hC₁, hCC]
    have hC₁' : C₁ * ((d : ℝ) * C') ≤ C := by dsimp only [C]; nlinarith only [hC', hC₀, hC₁]
    dsimp only [E₀]
    nlinarith only [hA₁, mul_le_mul_of_nonneg_left hR hC₁.le,
      mul_le_mul_of_nonneg_right hC₀' (show 0 ≤ R₀ * B₀ by positivity),
      mul_le_mul_of_nonneg_right hC'' (show 0 ≤ (3 : ℝ) ^ (-k2) by positivity),
      mul_le_mul_of_nonneg_right hC₁' hδ]
  have hsplit (b : Bool) : ∃ (η : H1Function W) (w : H10Function W) (g : Vec d → Vec d),
      IsDivFormWeakSolutionOn (a b) W η 0 ∧ IsDivFormWeakSolutionOn (a b) W w.toH1Function g ∧
        ContinuousOn g (closure W) ∧
        (∀ x, (u b).grad x = (∑ i, p b i • (v b i).grad x) + η.grad x + w.grad x) ∧
        (3 : ℝ) ^ (-(m + k)) * normalizedL2On W η.toFun ≤ E ∧
        ENNReal.ofReal (s.1⁻¹ * (3 : ℝ) ^ ((1 - β) * (j : ℝ))) *
          pairingHolderSeminormOn W (1 - β) (HilbertVec.ofVec ∘ g) ≤ ENNReal.ofReal B := by
    obtain ⟨c, hc⟩ := hA b y hW
    obtain ⟨η, w, g, hη, hw, hg, hgrad, hload, hVal⟩ :=
      HS hP hγ ν ω Creg δ m h k (n2 + 3) hk (by dsimp only [n2, n1] at *; omega) y z b
        hβ hβγ hδ hscale hst (by dsimp only [n2, n1, j]; omega) hWR (hWR.trans hRV) hUpper hgood'
        (u b) (F b) (hu b) (p b) c E₀ hc (v b) (hv b)
    exact ⟨η, w, g, hη, hw, hg, hgrad, hVal.trans (hE₁ b), hload.trans (ENNReal.ofReal_le_ofReal hB₁)⟩
  choose η w g hη hw hg hgrad hVal hload using hsplit
  refine ⟨v, η, w, g, hv, hη, hw, hg, hgrad, hVal, hload, fun i j => ?_⟩
  simpa only [v, Bool.false_eq_true, ite_false, ite_true] using hM i j

end SpontaneousStochasticity.LocalBlock
