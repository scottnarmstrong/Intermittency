module

public import SpontaneousStochasticity.LocalBlock.GoodChildComponents
public import SpontaneousStochasticity.PairingScaling.Normalize
import SpontaneousStochasticity.LocalBlock.ChildPairing
import SpontaneousStochasticity.LocalBlock.ComponentPacking
import SpontaneousStochasticity.LocalBlock.PairingLinear
import SpontaneousStochasticity.LocalBlock.MatrixPairing
import SpontaneousStochasticity.LocalBlock.FinePartition
import SpontaneousStochasticity.Dirmean.LocalPairing
import all SpontaneousStochasticity.LocalBlock.CrudeLocalization

/-! # The signed remainder estimate on one good child -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open Interfaces.Dirmean Interfaces.Common Pairing PairingScaling
open scoped ENNReal

/-- The good-child pairing differs from the signed product of the
basis components by at most the fine score sum times the mixed and
quadratic remainder costs. Both witnesses use the same event. -/
theorem localBlock_goodChildPairing (d : ℕ) (hd : 2 ≤ d) (cstar Creg : ℝ)
    (hcs : 0 < cstar) :
    letI : NeZero d := ⟨by omega⟩
    isCutoffPairingRegularityConstant d cstar Creg →
    ∃ γ₀ A C Cχ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < A ∧ 0 < C ∧ 0 < Cχ ∧
    ∀ {γ : ℝ} (hγ : 0 < γ), γ ≤ γ₀ →
    ∀ {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
      (ν : {v : ℝ // 0 < v}) (m : ℤ),
      let σ := (effectiveDiffusivity P hP m ν).1
      let β := Creg * Real.sqrt γ
      ∀ᵐ ω ∂P.toMeasure, ∀ (hω : ω ∈ OmegaReg d γ)
        (k : ℤ) (hk : 2 ≤ k) (z : Vec d) (δ E B : ℝ),
        0 ≤ δ → 0 ≤ E → 0 ≤ B → β ≤ 1 / 4 →
        ω ∈ localBlock_childGood hP ν Creg δ 40 m k hk z →
        let j := m + k + 2
        let W := openCube z ((3 : ℝ) ^ j)
        let Q := openCube z ((3 : ℝ) ^ (m + k))
        let κ := cutoff m (Gauge.cutoffSampleOfOmegaReg hγ ⟨ω, hω⟩)
        let a (b : Bool) : CoeffField d := fun x => ν.1 • (1 : Mat d) +
          (if b then -1 else (1 : ℝ)) • κ x
        ∀ (v : Bool → Fin d → H1Function W) (η : Bool → H1Function W)
          (w : Bool → H10Function W) (F : Bool → Vec d → Vec d),
          (∀ b i, isDirichletCellPotential W (a b) (basisVec i) (v b i)) →
          (∀ b, IsDivFormWeakSolutionOn (a b) W (η b) 0) →
          (∀ b, IsDivFormWeakSolutionOn (a b) W (w b).toH1Function (F b)) →
          (∀ b, ContinuousOn (F b) (closure W)) →
          (∀ b, (3 : ℝ) ^ (-(m + k)) * normalizedL2On W (η b).toFun ≤ E) →
          (∀ b, ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((1 - β) * (j : ℝ))) *
            pairingHolderSeminormOn W (1 - β) (HilbertVec.ofVec ∘ F b) ≤ ENNReal.ofReal B) →
          ∀ (p q : Vec d) (t : Vec d → ℝ), ContDiff ℝ 1 t → HasCompactSupport t → tsupport t ⊆ Q →
          let u₀ := ∑ i, p i • v false i
          let v₀ := ∑ i, q i • v true i
          let U := u₀ + η false + (w false).toH1Function
          let V := v₀ + η true + (w true).toH1Function
          let M := A * (3 : ℝ) ^ ((d : ℝ) / 2 * (k : ℝ))
          let D := C * (3 : ℝ) ^ ((d : ℝ) / 2 * (k : ℝ)) * (E + B)
          let S := localBlock_fineNeighbors m k z
          let y (l : Fin d → ℤ) : Vec d := (3 : ℝ) ^ (m - 1) • fun i => (l i : ℝ)
          |(ν.1 / σ) * volumeAverage Q (fun x => t x * vecDot (U.grad x) (V.grad x)) -
            (ν.1 / σ) * volumeAverage Q (fun x => t x * vecDot (u₀.grad x) (v₀.grad x))| ≤
          ((volume (openCube z ((3 : ℝ) ^ m))).toReal / (volume Q).toReal) *
            Cχ * (pairingTestSize m t).toReal *
            (∑ l ∈ S, (localPairingRandomScore hP Creg m ν (y l) ω).toReal) *
            (2 * M * D * ((∑ i, |p i|) + ∑ i, |q i|) + 4 * D ^ 2) := by
  let : NeZero d := ⟨by omega⟩
  intro hreg
  obtain ⟨γ₀, A, C, hγ₀, hγ₁, hA, hC, HC⟩ :=
    localBlock_goodChildComponents d hd cstar Creg hcs hreg
  obtain ⟨Cχ, hCχ, Hχ⟩ := localBlock_finePartition d hd
  refine ⟨γ₀, A, C, Cχ, hγ₀, hγ₁, hA, hC, hCχ, ?_⟩
  intro γ hγ hsmall P hP ν m σ β
  have hCreg : 0 ≤ Creg := by
    obtain ⟨_, _, _, _, _, h, _⟩ := hreg
    exact zero_le_one.trans h
  have hβ : 0 ≤ β := mul_nonneg hCreg (Real.sqrt_nonneg _)
  filter_upwards [HC hγ hsmall hP ν m] with ω hωC
  intro hω k hk z δ E B hδ hE hB hβ₁ hgood j W Q κ a
    v η w F hv hη hw hF hηVal hFSize p q t ht htc hts u₀ v₀ U V M D S y
  classical
  obtain ⟨χ, hχ, _⟩ := Hχ m
  let J := Fin d ⊕ Fin 2
  let c (b : Bool) : J → H1Function W := Sum.elim (v b) (fun i => if i = 0 then η b else (w b).toH1Function)
  let N : J → ℝ := Sum.elim (fun _ => M) (fun _ => D)
  let G (b : Bool) : J → Vec d → Vec d := Sum.elim (fun _ => 0) (fun i => if i = 0 then 0 else F b)
  have hN (i : J) : 0 ≤ N i := by cases i <;> dsimp only [N, Sum.elim_inl, Sum.elim_inr, M, D] <;> positivity
  have hrep (b : Bool) (i : J) (l : Fin d → ℤ) (hl : l ∈ S) :
      let Wl := openCube (y l) ((3 : ℝ) ^ (m + 1))
      ∃ u : H1Function Wl, u.grad = (c b i).grad ∧ ContinuousOn u.toFun (closure Wl) ∧
        ContinuousOn (G b i) (closure Wl) ∧ IsDivFormWeakSolutionOn (a b) Wl u (G b i) ∧
        holderPairNorm m β σ Wl u.toFun (G b i) ≤ ENNReal.ofReal (N i) := by
    intro Wl
    obtain ⟨hBasis, hCont, η', w', hη', hw', hηC, hwC, hηW, hwW, hErr⟩ :=
      hωC hω k hk z b δ E B hδ hE hB hβ₁ hgood (v b) (η b) (w b) (F b)
        (hv b) (hη b) (hw b) (hF b) (hηVal b) (hFSize b) l hl
    cases i with
    | inl i =>
      obtain ⟨u, hu, hCu, hWu, hNu⟩ := hBasis i
      exact ⟨u, hu, hCu, continuous_zero.continuousOn, hWu, hNu⟩
    | inr i =>
      fin_cases i
      · exact ⟨η', hη', hηC, continuous_zero.continuousOn, hηW,
          (le_add_right le_rfl).trans hErr⟩
      · exact ⟨w', hw', hwC, hCont, hwW, (le_add_left le_rfl).trans hErr⟩
  have hQW : Q ⊆ W := Dirmean.dirichlet_openCube_mono z (by dsimp only [j]; omega)
  let L := localBlock_pairingLinear hQW t ht.continuous htc (ν.1 / σ)
  let R := ((volume (openCube z ((3 : ℝ) ^ m))).toReal / (volume Q).toReal) *
      Cχ * (pairingTestSize m t).toReal *
      ∑ l ∈ S, (localPairingRandomScore hP Creg m ν (y l) ω).toReal
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hpair (i i' : J) : |L (c false i) (c true i')| ≤ R * N i * N i' := by
    simp only [L, localBlock_pairingLinear_apply]
    have hh := localBlock_childPairing_le hP hγ ν ⟨ω, hω⟩ Creg m k hk z Cχ χ t hχ ht htc
      hts hβ (hβ₁.trans_lt (by norm_num)) (c false i) (c true i')
      (fun _ => N i) (fun _ => N i') (fun l hl => by
        obtain ⟨u, hu, hCu, hCG, hWu, hNu⟩ := hrep false i l hl
        obtain ⟨v', hv', hCv, hCF, hWv, hNv⟩ := hrep true i' l hl
        exact ⟨u, v', G false i, G true i', hu, hv', hCu, hCv, hCG, hCF,
          by simpa only [a, Bool.false_eq_true, ite_false, one_smul] using hWu,
          by simpa only [a, ite_true, neg_one_smul] using hWv, hN i, hN i', hNu, hNv⟩)
    refine hh.trans_eq ?_
    rw [max_eq_left hCχ.le, ← Finset.mul_sum]
    dsimp only [R]
    ring
  have hh := localBlock_linearPairingRemainder_le L (Finset.univ : Finset J) (Finset.univ : Finset J)
    (c false) (c true) (localBlock_componentWeight p) (localBlock_componentWeight q)
    N N Sum.isLeft Sum.isLeft R hR (fun i _ => hN i) (fun i _ => hN i)
    (fun i _ i' _ => hpair i i')
  dsimp only [J, c, N] at hh
  rw [localBlock_component_sum, localBlock_component_sum, localBlock_component_basis_sum,
    localBlock_component_basis_sum, localBlock_component_basis_size, localBlock_component_basis_size,
    localBlock_component_remainder_size, localBlock_component_remainder_size] at hh
  rw [← localBlock_pairingLinear_apply hQW t ht.continuous htc (ν.1 / σ) U V,
    ← localBlock_pairingLinear_apply hQW t ht.continuous htc (ν.1 / σ) u₀ v₀]
  change |L U V - L u₀ v₀| ≤ _
  refine hh.trans_eq ?_
  ring

end SpontaneousStochasticity.LocalBlock
