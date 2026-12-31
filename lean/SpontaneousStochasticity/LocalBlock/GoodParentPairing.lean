module

public import SpontaneousStochasticity.LocalBlock.GoodParentChildren
public import SpontaneousStochasticity.LocalBlock.PhysicalMatrixAverage
import all SpontaneousStochasticity.LocalBlock.GoodParentChildren
import SpontaneousStochasticity.LocalBlock.GoodChildPairing
import SpontaneousStochasticity.LocalBlock.GroupRemainder
import SpontaneousStochasticity.LocalBlock.GroupMatrixAlgebra
import SpontaneousStochasticity.LocalBlock.ChildCovariance
import SpontaneousStochasticity.LocalBlock.ChildWindows
import SpontaneousStochasticity.LocalBlock.ParentTests
import all SpontaneousStochasticity.LocalBlock.GroupMultiplicity
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Perturb.SmoothLoad

/-! # The good-parent pairing with the top test frozen at its center -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open Interfaces.Dirmean Interfaces.Common Pairing PairingScaling
open scoped ENNReal

/-- On a good parent the signed cell integrals are bounded by the
operator norm of the raw truncated matrix average and the mixed and
quadratic good-cell errors. This is the estimate before reintroducing
the variation of the top test on the parent. -/
theorem localBlock_goodParentPairing (d : ℕ) (hd : 2 ≤ d) (cstar Creg Cψ : ℝ)
    (hcs : 0 < cstar) (hCψ : 0 < Cψ) :
    letI : NeZero d := ⟨by omega⟩
    isCutoffPairingRegularityConstant d cstar Creg →
    ∃ γ₀ C' A C D ε : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < C' ∧ 0 < A ∧ 0 < C ∧ 0 < D ∧ 0 < ε ∧
    ∀ {γ : ℝ} (_hγ : 0 < γ), γ ≤ γ₀ →
    ∀ {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
      (ν : {v : ℝ // 0 < v}) (m : ℤ),
      let s := effectiveDiffusivity P hP m ν
      let β := Creg * Real.sqrt γ
      ∀ᵐ ω ∂P.toMeasure, ∀ (hω : ω ∈ OmegaReg d γ)
        (h k k1 k2 : ℤ) (hk : 2 ≤ k) (hk1 : 3 ≤ k1) (hk2 : 3 ≤ k2)
        (hh : 4 * (k + k1 + k2) ≤ h) (δ : ℝ) (M : ℕ) (a : Fin d → ℤ)
        (hM : 2 * (M : ℝ) + 1 = (3 : ℝ) ^ (k1 + 1))
        (ψ : Vec d → ℝ) (hψ : isDirichletCellBump (m + k) Cψ ψ),
        let n1 := m + k + k1
        let n2 := n1 + k2
        let b := (3 : ℝ) ^ (m + k - 1)
        let z : Vec d := (3 : ℝ) ^ n1 • fun i => (a i : ℝ)
        let y (l : Fin d → ℤ) : Vec d := b • fun i => (l i : ℝ)
        let S := localBlock_childIndices M a
        let Z := S.image y
        let V := openCube (0 : Vec d) ((3 : ℝ) ^ (m + h + 1))
        let U := openCube z ((3 : ℝ) ^ (n2 + 3))
        let t := (effectiveDiffusivity P hP (m + h) ν).1
        let K := pairingLocalCutoffField (m + h) 0 ω
        let Kb (b : Bool) := if b then pairingAdjoint K else K
        let J := (localBlock_childGood hP ν Creg δ 40 m k hk 0).indicator
          (localBlock_cellMatrix m k ν s Cψ ψ hψ)
        let X := localBlock_physicalMatrixAverage Z J ω
        let E₁ := A * (3 : ℝ) ^ ((d : ℝ) / 2 * (k : ℝ))
        let E₂ := C * (3 : ℝ) ^ ((d : ℝ) / 2 * (k : ℝ)) *
          ((3 : ℝ) ^ (-k2) + (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((k1 + k2 : ℤ) : ℝ)) *
              (δ + (3 : ℝ) ^ (-(h : ℝ) / 2)) + δ)
        0 < β → β + γ ≤ 1 / 4 → 0 ≤ δ → δ ≤ 1 →
        (3 : ℝ) ^ (β * (h : ℝ)) ≤ 2 →
        3 / 5 * s.1 ≤ t → t ≤ 5 / 3 * (3 : ℝ) ^ (γ * (h : ℝ)) * s.1 →
        δ + (3 : ℝ) ^ (-(h : ℝ) / 2) ≤ ε →
        Blocks.blockDerivativeSize (n2 + 3) z (Blocks.normalizedUpperBlock P hP ν m h 0 ω) ≤ δ →
        ω ∈ localBlock_parentGood hP ν Creg δ 40 m k hk n2 z Z → U ⊆ V →
        ∀ (u : Bool → H1Function V) (F : Bool → Vec d → Vec d),
        (∀ b, IsLocalPairingSolution (m + h) β ν t (Kb b) (u b) (F b)) →
        |(ν.1 / t) * (volume (openCube (0 : Vec d) ((3 : ℝ) ^ n1))).toReal⁻¹ *
          ∑ l ∈ S, ∫ x in openCube (y l) ((3 : ℝ) ^ (m + k)),
            ψ (x - y l) * vecDot ((u false).grad x) ((u true).grad x)| ≤
        (5 / 3) * C' ^ 2 * (3 : ℝ) ^ d * matrixOperatorNorm X +
          D * (E₁ * E₂ + E₂ ^ 2) *
            localBlock_scoreAverage hP Creg m ν (localBlock_groupNeighbors m k Z) ω := by
  classical
  let : NeZero d := ⟨by omega⟩
  intro hreg
  obtain ⟨C', C₀, ε, hC', hC₀, hε, HP⟩ := localBlock_goodParentChildren d hd
  obtain ⟨γ₀, A, C₁, Cχ, hg, hg₁, hA, hC₁, hCχ, HC⟩ :=
    localBlock_goodChildPairing d hd cstar Creg hcs hreg
  let C := 2 * C₁ * C₀
  let D := (5 / 3) * (147 : ℝ) ^ d * Cχ * Cψ * (4 * (d : ℝ) * C' + 4)
  refine ⟨γ₀, C', A, C, D, ε, hg, hg₁, hC', hA, by dsimp only [C]; positivity,
    by dsimp only [D]; positivity, hε, ?_⟩
  intro γ hγ hsmall P hP ν m s β
  have hCreg : 0 ≤ Creg := by
    obtain ⟨_, _, _, _, _, h, _⟩ := hreg
    exact zero_le_one.trans h
  filter_upwards [HC hγ hsmall hP ν m] with ω ho
  intro hω h k k1 k2 hk hk1 hk2 hh δ M a hM ψ hψ n1 n2 b z y S Z V U t K Kb J X E₁ E₂
    hβ hβγ hδ hδ₁ hscale ht₀ ht hsmallE hUpper hgood hUV u F hu
  have hβ₁ : β ≤ 1 / 4 := by linarith only [hγ, hβγ]
  have hZ (x : Vec d) (hx : x ∈ Z) : openCube x ((3 : ℝ) ^ (m + k + 2)) ⊆
      openCube z ((3 : ℝ) ^ (n1 + 2)) := by
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hx
    exact localBlock_childCore_subset (m + k) k1 (by omega) hM hl
  obtain ⟨p, hp, hsplit⟩ := HP hP hγ ν ⟨ω, hω⟩ m h k k1 k2 hk (by omega) hk2 hh z Creg δ Cψ Z ψ hψ
    hβ hβγ hδ hδ₁ hscale ht hsmallE hUpper hgood hUV hZ u F hu
  let q (j : ℤ) := (volume (openCube (0 : Vec d) ((3 : ℝ) ^ j))).toReal
  let Q (l : Fin d → ℤ) := openCube (y l) ((3 : ℝ) ^ (m + k))
  let Jl (l : Fin d → ℤ) := ∫ x in Q l, ψ (x - y l) * vecDot ((u false).grad x) ((u true).grad x)
  let f (l : Fin d → ℤ) := (ν.1 / s.1) * (q (m + k))⁻¹ * Jl l
  let T (l : Fin d → ℤ) := vecDot (p false) (matVecMul (J (ShellField.translateSequence (y l) ω)) (p true))
  let K₀ := Cχ * Cψ * ((4 * (d : ℝ) * C' + 4) * (E₁ * E₂ + E₂ ^ 2))
  have hE₁ : 0 ≤ E₁ := by dsimp only [E₁]; positivity
  have hE₂ : 0 ≤ E₂ := by dsimp only [E₂]; positivity
  have hK₀ : 0 ≤ K₀ := by dsimp only [K₀]; positivity
  have hts : 0 < t := (effectiveDiffusivity P hP (m + h) ν).2
  have hss : 0 < s.1 := s.2
  have hc : s.1 / t ≤ (5 / 3 : ℝ) := (div_le_iff₀ hts).2 (by linarith only [ht₀])
  have hv (r : ℤ) (x : Vec d) : (volume (openCube x ((3 : ℝ) ^ r))).toReal = q r := by
    dsimp only [q]
    rw [Classical.volume_openCube_side _ (by positivity), Classical.volume_openCube_side _ (by positivity)]
  have hq (r : ℤ) : 0 < q r := by
    dsimp only [q]
    rw [Classical.volume_openCube_side _ (by positivity), ENNReal.toReal_ofReal (by positivity)]
    positivity
  have hErr (l : Fin d → ℤ) (hl : l ∈ S) :
      |f l - T l| ≤ q m / q (m + k) * K₀ *
        ∑ i ∈ localBlock_fineNeighbors m k (y l),
          (localPairingRandomScore hP Creg m ν ((3 : ℝ) ^ (m - 1) • fun j => (i j : ℝ)) ω).toReal := by
    have hy := Finset.mem_image_of_mem y hl
    have hgood' : ω ∈ localBlock_childGood hP ν Creg δ 40 m k hk (y l) :=
      Set.mem_iInter.1 (Set.mem_iInter.1 hgood.2 (y l)) hy
    obtain ⟨v, η, w, g, hvp, hη, hw, hg, hgrad, hval, hload, hMraw⟩ := hsplit (y l) hy
    let ψl (x : Vec d) := ψ (x - y l)
    obtain ⟨hdψ, hcψ, hsψ, hsizeψ⟩ := localBlock_childBump_test m k (by omega) Cψ ψ hψ (y l)
    let W := openCube (y l) ((3 : ℝ) ^ (m + k + 2))
    let S₀ := ∑ i, p false i • v false i
    let S₁ := ∑ i, p true i • v true i
    let w₀ := S₀ + η false + (w false).toH1Function
    let w₁ := S₁ + η true + (w true).toH1Function
    let E := C₀ * ((3 : ℝ) ^ (-k2) + (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((k1 + k2 : ℤ) : ℝ)) *
        (δ + (3 : ℝ) ^ (-(h : ℝ) / 2)) + δ)
    let B := C₀ * (δ + (3 : ℝ) ^ (-(h : ℝ) / 2))
    let E₃ := C₁ * (3 : ℝ) ^ ((d : ℝ) / 2 * (k : ℝ)) * (E + B)
    have hE : 0 ≤ E := by dsimp only [E]; positivity
    have hB : 0 ≤ B := by dsimp only [B]; positivity
    have hE₃ : 0 ≤ E₃ := by dsimp only [E₃]; positivity
    have hB₀ : B ≤ E := by
      have hR : 1 ≤ (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((k1 + k2 : ℤ) : ℝ)) := by
        have h : (0 : ℝ) ≤ ((k1 + k2 : ℤ) : ℝ) := by exact_mod_cast (show 0 ≤ k1 + k2 by omega)
        exact Real.one_le_rpow (by norm_num) (by positivity)
      dsimp only [B, E]
      refine mul_le_mul_of_nonneg_left ?_ hC₀.le
      have hh := le_mul_of_one_le_left (show 0 ≤ δ + (3 : ℝ) ^ (-(h : ℝ) / 2) by positivity) hR
      linarith only [hh, hδ, show 0 ≤ (3 : ℝ) ^ (-k2) by positivity]
    have hD₃ : E₃ ≤ E₂ := by
      dsimp only [E₃]
      have he : C₁ * (3 : ℝ) ^ ((d : ℝ) / 2 * (k : ℝ)) * (E + E) = E₂ := by
        dsimp only [E, E₂, C]
        ring
      exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hB₀) (by positivity)).trans_eq he
    have hpair := ho hω k hk (y l) δ E B hδ hE hB hβ₁ hgood'
      v η w g hvp hη hw hg hval hload (p false) (p true) ψl hdψ hcψ hsψ
    have hJ : f l = (ν.1 / s.1) * volumeAverage (Q l)
        (fun x => ψl x * vecDot (w₀.grad x) (w₁.grad x)) := by
      have he (b : Bool) (x : Vec d) : (u b).grad x =
          ((∑ i, p b i • v b i) + η b + (w b).toH1Function).grad x := by
        simpa only [H1Function.add_grad, H1Function.sum_grad, H1Function.smul_grad] using hgrad b x
      simp only [f, Jl, ψl, volumeAverage, Q, hv, w₀, w₁, S₀, S₁]
      simp_rw [he]
      rw [mul_assoc]
    have hMat : T l = (ν.1 / s.1) * volumeAverage (Q l)
        (fun x => ψl x * vecDot (S₀.grad x) (S₁.grad x)) := by
      have hsub : Q l ⊆ W := Dirmean.dirichlet_openCube_mono (y l) (by omega)
      obtain ⟨L, hL⟩ := hcψ.exists_bound_of_continuous hdψ.continuous
      have hi (i j : Fin d) : IntegrableOn (fun x => ψl x * vecDot ((v false i).grad x) ((v true j).grad x)) (Q l) :=
        ((integrableOn_vecDot_of_memVectorL2 (v false i).grad_memVectorL2 (v true j).grad_memVectorL2).mono_set hsub).bdd_mul
          hdψ.continuous.aestronglyMeasurable (Filter.Eventually.of_forall hL)
      have hh := localBlock_matrixPairing_eq (Q l) (p false) (p true)
        (fun i => (v false i).grad) (fun i => (v true i).grad) ψl (ν.1 / s.1) hi
      have hM_eq : J (ShellField.translateSequence (y l) ω) = fun i j =>
          (ν.1 / s.1) * volumeAverage (Q l) (fun x => ψl x * vecDot ((v false i).grad x) ((v true j).grad x)) := by
        have he := localBlock_childCenter_fineLattice m k (by omega) l
        have hh := localBlock_childGood_translate hP ν Creg δ 40 hCreg m k hk 0
          (fun i => (3 : ℤ) ^ k.toNat * l i)
        have hmem : ShellField.translateSequence (y l) ω ∈ localBlock_childGood hP ν Creg δ 40 m k hk 0 := by
          have hr : y l = (3 : ℝ) ^ (m - 1) • fun i => (((3 : ℤ) ^ k.toNat * l i : ℤ) : ℝ) := he
          rw [hr]
          simpa only [zero_add, Set.mem_preimage] using
            (Set.ext_iff.mp hh ω).1 (by simpa only [zero_add, ← hr] using hgood')
        ext i j
        exact (congrArg (fun M : Mat d => M i j) (Set.indicator_of_mem hmem _)).trans (hMraw i j)
      dsimp only [T]
      rw [hM_eq, ← hh]
      simp only [S₀, S₁, H1Function.sum_grad, H1Function.smul_grad]
    have hP₀ : 0 ≤ ∑ i, |p false i| := by positivity
    have hP₁ : 0 ≤ ∑ i, |p true i| := by positivity
    have hSl b : (∑ i, |p b i|) ≤ d * C' := by
      exact localBlock_slopeSum_le _ _ (hp b)
    have hERR : 2 * E₁ * E₃ * ((∑ i, |p false i|) + ∑ i, |p true i|) + 4 * E₃ ^ 2 ≤
        (4 * (d : ℝ) * C' + 4) * (E₁ * E₂ + E₂ ^ 2) := by
      have h₁ := mul_le_mul (mul_le_mul_of_nonneg_left hD₃
        (show 0 ≤ 2 * E₁ by positivity)) (add_le_add (hSl false) (hSl true))
        (add_nonneg hP₀ hP₁) (by positivity)
      have h₂ := pow_le_pow_left₀ hE₃ hD₃ 2
      nlinarith only [h₁, h₂, mul_nonneg (show 0 ≤ 4 * (d : ℝ) * C' by positivity)
        (sq_nonneg E₂), mul_nonneg (show 0 ≤ 4 * E₁ by positivity) hE₂]
    rw [hJ, hMat]
    refine hpair.trans ?_
    have hsize := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsizeψ).trans_eq
      (ENNReal.toReal_ofReal hCψ.le)
    rw [hv, hv]
    dsimp only [K₀]
    calc
      _ ≤ q m / q (m + k) * Cχ * Cψ *
        (∑ i ∈ localBlock_fineNeighbors m k (y l),
          (localPairingRandomScore hP Creg m ν ((3 : ℝ) ^ (m - 1) • fun j => (i j : ℝ)) ω).toReal) *
        ((4 * (d : ℝ) * C' + 4) * (E₁ * E₂ + E₂ ^ 2)) := by gcongr
      _ = _ := by ring
  have hcard : (S.card : ℝ) = ((3 : ℝ) ^ (k1 + 1)) ^ d := by
    dsimp only [S]
    rw [localBlock_card_childIndices]
    push_cast
    rw [hM]
  let Y := localBlock_scoreAverage hP Creg m ν (localBlock_groupNeighbors m k Z) ω
  have hEr := localBlock_groupRemainder_le hP Creg ν ω m k k1 (by omega) (by omega) S
    hcard.le (fun l => f l - T l) K₀ hK₀ hErr
  have hVol := localBlock_childVolume_ratio (m + k) k1 hM a
  have hT := localBlock_groupMatrix_signed b (by dsimp only [b]; positivity) S J ω
    (p false) (p true) (q (m + k) / q n1) hVol
  have hsum : (ν.1 / t) * (q n1)⁻¹ * ∑ l ∈ S, Jl l =
      (s.1 / t) * (q (m + k) / q n1) * ∑ l ∈ S, f l := by
    simp only [f, ← Finset.mul_sum]
    field_simp [hss.ne', (hq (m + k)).ne', (hq n1).ne', hts.ne']
  have he : ∑ l ∈ S, f l = ∑ l ∈ S, T l + ∑ l ∈ S, (f l - T l) := by
    rw [Finset.sum_sub_distrib]
    ring
  change |(ν.1 / t) * (q n1)⁻¹ * ∑ l ∈ S, Jl l| ≤ _
  rw [hsum, he, abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans ?_
  have hh : q (m + k) / q n1 * |∑ l ∈ S, T l| =
      (3 : ℝ) ^ d * |vecDot (p false) (matVecMul X (p true))| := by
    have hv₀ := div_nonneg (hq (m + k)).le (hq n1).le
    rw [← abs_of_nonneg hv₀, ← abs_mul, hT, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (3 : ℝ) ^ d)]
  have hMain := (localBlock_abs_matrixPairing_le X (p false) (p true)).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul (hp false) (hp true) (vecNorm_nonneg _) hC'.le) (matrixOperatorNorm_nonneg _))
  have hY : 0 ≤ Y := by
    let P₀ := localBlock_groupNeighbors m k Z
    change 0 ≤ (P₀.card : ℝ)⁻¹ * ∑ a ∈ P₀, (localPairingRandomScore hP Creg m ν a ω).toReal
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  change s.1 / t * (q (m + k) / q n1) * (|∑ l ∈ S, T l| + |∑ l ∈ S, (f l - T l)|) ≤ _
  rw [mul_assoc, mul_add, hh]
  refine (mul_le_mul hc (add_le_add (mul_le_mul_of_nonneg_left hMain (by positivity)) hEr)
    (by positivity) (by norm_num)).trans_eq ?_
  dsimp only [D, K₀, Y]
  ring

end SpontaneousStochasticity.LocalBlock
