module

public import SpontaneousStochasticity.LocalBlock.GroupCrude
public import SpontaneousStochasticity.LocalBlock.ParentTests
import SpontaneousStochasticity.LocalBlock.GroupWindow
import SpontaneousStochasticity.LocalBlock.TestProduct
import SpontaneousStochasticity.LocalBlock.ChildWindows
import SpontaneousStochasticity.Dirmean.LocalPairing
import SpontaneousStochasticity.Perturb.SmoothLoad

/-! # The bound for an exterior group and the cost of freezing the top test -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support
open Interfaces.Dirmean Pairing PairingScaling
open scoped ENNReal

/-- On the common upper event, the original top test is bounded
on every assigned group by its lower-shell score average. For a parent
inside the top cube the same argument controls the cost of replacing
the top test by its value at the parent center. -/
theorem localBlock_groupTopTest (d : ℕ) (hd : 2 ≤ d) (Cψ : ℝ) (hCψ : 0 < Cψ) :
    letI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ, 0 < C ∧
    ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
      (_hγ : 0 < γ) (ν : {v : ℝ // 0 < v}) (ω : OmegaReg d γ)
      (Creg : ℝ) (m h k k1 k2 : ℤ)
      (_hk : 2 ≤ k) (_hk1 : 3 ≤ k1) (_hk2 : 3 ≤ k2) (_hh : 4 * (k + k1 + k2) ≤ h)
      (M : ℕ) (a : Fin d → ℤ) (_hM : 2 * (M : ℝ) + 1 = (3 : ℝ) ^ (k1 + 1))
      (ψ : Vec d → ℝ) (_hψ : isDirichletCellBump (m + k) Cψ ψ),
      let n1 := m + k + k1
      let L := (3 : ℝ) ^ (m + h)
      let b := (3 : ℝ) ^ (m + k - 1)
      let z : Vec d := (3 : ℝ) ^ n1 • fun i => (a i : ℝ)
      let y (l : Fin d → ℤ) : Vec d := b • fun i => (l i : ℝ)
      let Q (l : Fin d → ℤ) := openCube (y l) ((3 : ℝ) ^ (m + k))
      let S := localBlock_assignedChildren M b L a
      let Z := S.image y
      let V := openCube (0 : Vec d) ((3 : ℝ) ^ (m + h + 1))
      let W := openCube (0 : Vec d) ((3 : ℝ) ^ n1)
      let s := (effectiveDiffusivity P hP m ν).1
      let t := (effectiveDiffusivity P hP (m + h) ν).1
      let β := Creg * Real.sqrt γ
      let K := pairingLocalCutoffField (m + h) 0 ω.1
      let Y := localBlock_scoreAverage hP Creg m ν (localBlock_groupNeighbors m k Z) ω.1
      0 ≤ β → β ≤ 1 / 4 → β + γ ≤ 1 →
      (3 : ℝ) ^ (β * (h : ℝ)) ≤ 2 →
      3 / 5 * s ≤ t → t ≤ 5 / 3 * (3 : ℝ) ^ (γ * (h : ℝ)) * s →
      (∀ a, openCube a ((3 : ℝ) ^ (m + 1)) ⊆ V →
        Blocks.blockDerivativeSize (m + 1) a (Blocks.normalizedUpperBlock P hP ν m h 0 ω.1) ≤ 2) →
      ∀ (u v : H1Function V) (F G : Vec d → Vec d),
        IsLocalPairingSolution (m + h) β ν t K u F →
        IsLocalPairingSolution (m + h) β ν t (pairingAdjoint K) v G →
      ∀ φ : Vec d → ℝ, IsLocalPairingTest (m + h) (openCube 0 L) φ →
      let I (f : Vec d → ℝ) := (ν.1 / t) * (volume W).toReal⁻¹ *
        ∑ l ∈ S, ∫ x in Q l, (ψ (x - y l) * f x) * vecDot (u.grad x) (v.grad x)
      |I φ| ≤ C * Y ∧
      (z ∈ openCube 0 L → |I φ - φ z * I (fun _ => 1)| ≤ C * (3 : ℝ) ^ (n1 - m - h) * Y) := by
  classical
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C₀, hC₀, HC⟩ := localBlock_groupCrude_le d hd
  let C := C₀ * ((2 * (d : ℝ) + 1) * Cψ)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro γ cstar P hP hγ ν ω Creg m h k k1 k2 hk hk1 hk2 hh M a hM ψ hψ n1 L b z y Q S Z V W s t β K Y
    hβ hβ₁ hβγ hscale ht₀ ht hUpper u v F G hu hv φ hφ I
  have hb : 0 < b := by dsimp only [b]; positivity
  have hS (l : Fin d → ℤ) (hl : l ∈ S) : l ∈ localBlock_childIndices M a :=
    Finset.mem_of_mem_filter l hl
  have hcard : (S.card : ℝ) ≤ ((3 : ℝ) ^ (k1 + 1)) ^ d := by
    have hh : S.card ≤ (localBlock_childIndices M a).card := Finset.card_le_card (Finset.filter_subset _ _)
    have h : (S.card : ℝ) ≤ (localBlock_childIndices M a).card := by exact_mod_cast hh
    rw [localBlock_card_childIndices, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, hM] at h
    exact h
  have hY : 0 ≤ Y := by
    dsimp only [Y, localBlock_scoreAverage]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  have hInclus : openCube (0 : Vec d) L ⊆ V :=
    Dirmean.dirichlet_openCube_mono 0 (by omega)
  have hφsize := localBlock_pairingTestSize_le_one (by omega : m ≤ m + h) hφ
  have hψl (l : Fin d → ℤ) := localBlock_childBump_test m k (by omega) Cψ ψ hψ (y l)
  have hBound := HC hP hγ ν ω Creg m h k k1 (by omega) (by omega) (by omega) S
    hβ hβ₁ hβγ hscale ht₀ ht hcard hUpper u v F G hu hv
  constructor
  · have hh := hBound (fun l x => ψ (x - y l) * φ x) Cψ hCψ.le (fun l _ => by
      obtain ⟨hψd, _, hψQ, hψS⟩ := hψl l
      let χ := fun x => ψ (x - y l)
      have hd' : ContDiff ℝ 1 (χ * φ) := hψd.mul hφ.1
      have ht' : HasCompactSupport (χ * φ) := HasCompactSupport.mul_left hφ.2.1
      have hQ' : tsupport (χ * φ) ⊆ Q l := (tsupport_mul_subset_left (f := χ) (g := φ)).trans hψQ
      have hV' := (tsupport_mul_subset_right (f := χ) (g := φ)).trans (hφ.2.2.1.trans hInclus)
      have hSize := (localBlock_pairingTestSize_mul m χ φ hψd hφ.1).trans
        ((mul_le_mul' hψS hφsize).trans_eq (mul_one _))
      exact ⟨hd', ht', hQ', hV', hSize⟩) (fun l _ i _ hi => by
        let χ := fun x => ψ (x - y l)
        exact localBlock_topTest_fineWindow_subset m h (by omega) _ (χ * φ)
          ((tsupport_mul_subset_right (f := χ) (g := φ)).trans hφ.2.2.1) hi)
    refine hh.trans (mul_le_mul_of_nonneg_right ?_ hY)
    have hn : (1 : ℝ) ≤ 2 * (d : ℝ) + 1 := le_add_of_nonneg_left (by positivity)
    dsimp only [C]
    nlinarith only [mul_le_mul_of_nonneg_right hn (mul_nonneg hC₀.le hCψ.le)]
  · intro hz
    let Δ := (2 * (d : ℝ) + 1) * Cψ * (3 : ℝ) ^ (n1 - m - h)
    have hΔ : 0 ≤ Δ := by dsimp only [Δ]; positivity
    have hUV := localBlock_cellWindow_subset_topParent
      (m := m) (h := h) (k := k) (k1 := k1) (k2 := k2) (by omega) (by omega) hk2 hh hz
    have hQV (l : Fin d → ℤ) (hl : l ∈ S) : Q l ⊆ V := by
      apply (Dirmean.dirichlet_openCube_mono (y l) (show m + k ≤ m + k + 2 by omega)).trans
      exact (localBlock_childCore_subset (m + k) k1 (by omega) hM (hS l hl)).trans
        ((Dirmean.dirichlet_openCube_mono z (by omega)).trans hUV)
    have hR : (3 : ℝ) ^ m ≤ (3 : ℝ) ^ n1 := zpow_le_zpow_right₀ (by norm_num)
      (by dsimp only [n1]; omega)
    have hZb (r : Vec d) (hr : r ∈ Z) : ∀ i, z i - (3 : ℝ) ^ n1 / 2 ≤ r i ∧ r i ≤ z i + (3 : ℝ) ^ n1 / 2 := by
      have hEq : b * (2 * (M : ℝ) + 1) = (3 : ℝ) ^ n1 := by
        rw [hM]
        dsimp only [b, n1]
        rw [← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
        congr 1
        omega
      have hB := localBlock_groupCenters_bounds M (L := L) hb a
      rw [hEq] at hB
      exact hB r hr
    let t' (l : Fin d → ℤ) (x : Vec d) := ψ (x - y l) * (φ x - φ z)
    have hD (l : Fin d → ℤ) (hl : l ∈ S) :
        ContDiff ℝ 1 (t' l) ∧ HasCompactSupport (t' l) ∧ tsupport (t' l) ⊆ Q l ∧
          tsupport (t' l) ⊆ V ∧ pairingTestSize m (t' l) ≤ ENNReal.ofReal Δ := by
      obtain ⟨hdψ, hcψ, hsψ, hsizeψ⟩ := hψl l
      let χ := fun x => ψ (x - y l)
      let φ' := fun x => φ x - φ z
      have hd' : ContDiff ℝ 1 (χ * φ') := hdψ.mul (hφ.1.sub contDiff_const)
      have hc' : HasCompactSupport (χ * φ') := HasCompactSupport.mul_right hcψ
      have hs' : tsupport (χ * φ') ⊆ Q l := (tsupport_mul_subset_left (f := χ) (g := φ')).trans hsψ
      have hRadius := localBlock_childSupport_parentRadius m k k1 (by omega) (y l) z
        (hZb _ (Finset.mem_image_of_mem y hl)) Cψ ψ hψ
      have hS := localBlock_centeredTestSize_le m (m + h) φ χ hφ.1 hdψ hφ.2.2.2 Cψ ((3 : ℝ) ^ n1)
        hCψ.le hsizeψ hR z hRadius
      have he : (3 : ℝ) ^ n1 / (3 : ℝ) ^ (m + h) = (3 : ℝ) ^ (n1 - m - h) := by
        rw [← zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)]
        congr 1
        omega
      rw [he] at hS
      exact ⟨hd', hc', hs', hs'.trans (hQV l hl), hS⟩
    have hws (l : Fin d → ℤ) (hl : l ∈ S) (i : Fin d → ℤ) (hi : i ∈ localBlock_fineNeighbors m k (y l)) :
        openCube ((3 : ℝ) ^ (m - 1) • fun j => (i j : ℝ)) ((3 : ℝ) ^ (m + 1)) ⊆ V := by
      let x : Vec d := (3 : ℝ) ^ (m - 1) • fun j => (i j : ℝ)
      have hx : x ∈ localBlock_groupNeighbors m k Z := by
        classical
        unfold localBlock_groupNeighbors
        exact Finset.mem_biUnion.2 ⟨y l, Finset.mem_image_of_mem y hl, Finset.mem_image_of_mem _ hi⟩
      exact (localBlock_groupWindows_subset m k k1 (by omega) (by omega) z Z hZb x hx).trans
        ((Dirmean.dirichlet_openCube_mono z (by omega)).trans hUV)
    have hh' := hBound t' Δ hΔ hD (fun l hl i hi _ => hws l hl i hi)
    have he : I φ - φ z * I (fun _ => 1) = (ν.1 / t) * (volume W).toReal⁻¹ *
        ∑ l ∈ S, ∫ x in Q l, t' l x * vecDot (u.grad x) (v.grad x) := by
      simp only [I, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro l hl
      let f (x : Vec d) := (ψ (x - y l) * φ x) * vecDot (u.grad x) (v.grad x)
      let g (x : Vec d) := ψ (x - y l) * vecDot (u.grad x) (v.grad x)
      have hInt : IntegrableOn (fun x => vecDot (u.grad x) (v.grad x)) (Q l) :=
        (integrableOn_vecDot_of_memVectorL2 u.grad_memVectorL2 v.grad_memVectorL2).mono_set (hQV l hl)
      obtain ⟨K₁, hK₁⟩ := hφ.2.1.exists_bound_of_continuous hφ.1.continuous
      obtain ⟨hdψ, hcψ, _, _⟩ := hψl l
      obtain ⟨K₂, hK₂⟩ := hcψ.exists_bound_of_continuous hdψ.continuous
      have hg : IntegrableOn g (Q l) :=
        hInt.bdd_mul hdψ.continuous.aestronglyMeasurable (Filter.Eventually.of_forall hK₂)
      have hf : IntegrableOn f (Q l) := by
        have hI := hg.bdd_mul hφ.1.continuous.aestronglyMeasurable (Filter.Eventually.of_forall hK₁)
        exact Integrable.congr hI (Filter.Eventually.of_forall fun x => by dsimp only [f, g]; ring)
      change _ = (ν.1 / t * (volume W).toReal⁻¹) * ∫ x in Q l, t' l x * vecDot (u.grad x) (v.grad x)
      have hx : (∫ x in Q l, t' l x * vecDot (u.grad x) (v.grad x)) =
          (∫ x in Q l, f x) - φ z * ∫ x in Q l, g x := by
        rw [← integral_const_mul, ← integral_sub hf (hg.const_mul _)]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by dsimp only [t', f, g]; ring
      rw [hx]
      simp only [f, g, mul_one]
      ring
    rw [he]
    exact hh'.trans_eq (by dsimp only [C, Δ]; ring)

end SpontaneousStochasticity.LocalBlock
