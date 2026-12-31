module

public import AZCondensed.Local.OneCube.Partition
public import AZCondensed.Prelim.Fractional.Besov
public import AZCondensed.Prelim.Fractional.Norms
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.Carrier
public import Homogenization.PDE.Harmonic
public import Homogenization.Sobolev.Fractional.EuclideanWspLocalization
import AZCondensed.Local.OneCube.ForcingPairing
import AZCondensed.Local.OneCube.Adjoint
import AZCondensed.Prelim.DirichletMap.Boundary
import AZCondensed.Local.OneCube.AdjointPairing
import AZCondensed.Model.Basic.Domains
import AZCondensed.Prelim.Cubes.Geometry
import Homogenization.Sobolev.Foundations.CoerciveH1
import Algsuperdiff.Section4.Provider.ExcessDecay.AffineSplitLift

/-! # The energy of the harmonic replacement of a forced solution -/

public section

open MeasureTheory Homogenization AZCondensed.Prelim AZCondensed.DirichletMap
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

namespace AZCondensed.Local.OneCube

variable {d : ℕ}

private theorem replacement_trace {Q : Set (Vec d)} {u v : H1Function Q}
    (p : H10Function Q) (h : u = v + p.toH1Function) :
    HasZeroTraceDifferenceOn Q u v := by
  refine ⟨p, ?_, ?_⟩
  · intro x
    rw [h, H1Function.add_toFun]
  · intro x
    rw [h, H1Function.add_grad]

private theorem normalized_pair_le {Q : Set (Vec d)} {F G : Vec d → Vec d}
    (hF : MemVectorL2 Q F) (hG : MemVectorL2 Q G) :
    volumeAverage Q (fun x ↦ vecDot (F x) (G x)) ≤
      vectorNormalizedL2On Q F * vectorNormalizedL2On Q G := by
  let c := (volume Q).toReal⁻¹
  have hc : 0 ≤ c := by positivity
  have he {f : Vec d → Vec d} (hf : MemVectorL2 Q f) :
      vectorNormalizedL2On Q f = Real.sqrt c * ‖toHilbertVectorL2OfVecField hf‖ := by
    unfold vectorNormalizedL2On normalizedL2On
    simp only [euclideanNorm_sq]
    change Real.sqrt (c * ∫ x in Q, vecNormSq (f x)) = _
    have h : (∫ x in Q, vecNormSq (f x)) = ‖toHilbertVectorL2OfVecField hf‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_toHilbertVectorL2OfVecField_eq_integral]
      rfl
    rw [h, Real.sqrt_mul hc, Real.sqrt_sq (norm_nonneg _)]
  rw [he hF, he hG]
  change c * (∫ x in Q, vecDot (F x) (G x)) ≤ _
  rw [← inner_toHilbertVectorL2OfVecField_eq_integral hF hG]
  calc
    _ ≤ c * (‖toHilbertVectorL2OfVecField hF‖ * ‖toHilbertVectorL2OfVecField hG‖) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_real_inner_le_norm _ _)) hc
    _ = _ := by nth_rw 1 [← Real.sq_sqrt hc]; ring

section

variable [NeZero d]
    (e_J_var : ∀ (z : Vec d) (n : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (cube z n) a →
      ∀ ν σ : ℝ, 0 < ν → 0 < σ →
      (∀ᵐ x ∂volume.restrict (cube z n), symmPart (a x) = ν • (1 : Mat d)) →
      ∀ (b : CoeffField d), (b = a ∨ b = fun x ↦ matTranspose (a x)) →
      ∀ f : AHarmonicFunction b (cube z n),
      vecNormSq (volumeAverageVec (cube z n) (fun x ↦
        matVecMul (b x - σ • (1 : Mat d)) (f.toH1.grad x))) ≤
        2 * σ * ν * homogenizationAtom (cube z n) a σ *
          volumeAverage (cube z n) (fun x ↦ vecNormSq (f.toH1.grad x)))
    (e_app_error : ∀ (y : Vec d) (n : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (cube y n) a →
      ∀ ν σ t : ℝ, 0 < ν → 0 < σ → 0 < t →
      (∀ᵐ x ∂volume.restrict (cube y n), symmPart (a x) = ν • (1 : Mat d)) →
      HasSum (fun j : ℕ ↦ (1 - (3 : ℝ) ^ (-2 * t)) *
        (3 : ℝ) ^ (-2 * t * (j : ℝ)) *
          ⨆ i : {i // i ∈ cellIndex d (n - (j : ℤ)) n},
            homogenizationAtom
              (cube (y + (3 : ℝ) ^ (n - (j : ℤ)) • fun k ↦ (i.1 k : ℝ))
                (n - (j : ℤ))) a σ)
        (homogenizationError y n t a σ ^ 2))
    (e_full_pair : ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (k L : ℤ), L ≤ k →
      ∀ (F φ : Vec d → Vec d) (v : H10Function (cube z k)),
        MemVectorL2 (cube z k) F → MemVectorL2 (cube z k) φ →
        fracSeminorm (1 / 4) (cube z k) φ ≠ ∞ →
        (∀ w : H10Function (cube z k),
          (∫ x in cube z k, vecDot (v.grad x) (w.grad x)) =
            ∫ x in cube z k, vecDot (F x) (w.grad x)) →
        ENNReal.ofReal |volumeAverage (cube z k) (fun x ↦ vecDot (v.grad x) (φ x))| ≤
          ENNReal.ofReal C * fracFullNorm L (cube z k) (fun x ↦ φ x - volumeAverageVec (cube z k) φ) *
            (descendantsENNAverage (originCube d k) (k - L).toNat (fun R ↦
              (ENNReal.ofReal ((3 : ℝ) ^ (-(L : ℝ) / 4)) *
                besovNegNorm (1 / 4) (triadicCubeShift R + z) L F) ^ 2)) ^ (1 / 2 : ℝ))

include e_J_var e_app_error e_full_pair in
/-- Lemma 3.6 (adjoint pairing). The energy cross term of the harmonic replacement defect is bounded
by the partition error and the mixed forcing norm. -/
theorem exists_adjoint_replacement_pairing_le_of_inputs :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (n c : ℤ) (hc : c ≤ n)
      (a : CoeffField d) (ν : ℝ), 0 < ν →
      IsUniformlyElliptic (cube z n) a →
      (∀ᵐ x ∂volume.restrict (cube z n), a x + matTranspose (a x) = (2 * ν) • (1 : Mat d)) →
      ∀ (u : H1Function (cube z n)) (w : AHarmonicFunction a (cube z n))
        (w' : AStarHarmonicFunction (cube z n) a) (w₀ : H1Function (cube z n))
        (p p' : H10Function (cube z n)),
        w.toH1 = u + p.toH1Function → w'.toH1 = u + p'.toH1Function →
        IsWeaklyHarmonicOn (cube z n) w₀ →
        HasZeroTraceDifferenceOn (cube z n) w.toH1 w₀ →
        HasZeroTraceDifferenceOn (cube z n) w'.toH1 w₀ →
        ∀ g : Vec d → Vec d, MemVectorL2 (cube z n) g →
          fracSeminorm (1 / 4) (cube z n) g ≠ ∞ → volumeAverageVec (cube z n) g = 0 →
          IsDivFormWeakSolutionOn a (cube z n) u g →
          2 * ν * volumeAverage (cube z n) (fun x ↦ vecDot (w.toH1.grad x) (p.grad x)) ≤
            C * partitionErrorMax z n c hc a 1 * (fracFullNorm c (cube z n) g).toReal *
              Real.sqrt ν * vectorNormalizedL2On (cube z n) w.toH1.grad := by
  obtain ⟨C, hC, hpair⟩ := exists_harmonic_defect_forcing_pair_le_of_inputs d
    e_J_var e_app_error e_full_pair
  refine ⟨2 * C, by positivity, ?_⟩
  intro z n c hc a ν hν ha hs u w w' w₀ p p' hp hp' hw₀ htr htr' g hg hgf hmean hu
  let Q := cube z n
  let a' : CoeffField d := fun x ↦ matTranspose (a x)
  have hw : IsDivFormWeakSolutionOn a Q w.toH1 0 := by
    intro φ
    simpa only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] using w.isHarmonic.2 φ
  have hw' : IsDivFormWeakSolutionOn a' Q w'.toH1 0 := by
    intro φ
    simpa only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] using w'.isHarmonic.2 φ
  have h₁ := hpair z n c hc a a ν hν ha hs (Or.inl rfl) w.toH1 w₀ g
    hw hw₀ htr hg hgf hmean
  have h₂ := hpair z n c hc a a' ν hν ha hs (Or.inr rfl) w'.toH1 w₀ g
    hw' hw₀ htr' hg hgf hmean
  have hsym : ∀ᵐ x ∂volume.restrict Q, symmPart (a x) = ν • (1 : Mat d) := by
    filter_upwards [hs] with x hx
    rw [symmPart_eq_smul_add_transpose, hx, smul_smul]
    congr 1
    ring
  have hnorm := harmonic_adjoint_energy ha hν hsym w w' (p-p') (by
    rw [hp, hp']
    change p.toH1Function - p'.toH1Function = _
    rw [add_sub_add_left_eq_sub])
  have hnorm' : vectorNormalizedL2On Q w'.toH1.grad =
      vectorNormalizedL2On Q w.toH1.grad := by
    simpa only [vectorNormalizedL2On, normalizedL2On, euclideanNorm_sq] using hnorm.symm
  rw [hnorm'] at h₂
  rw [adjoint_replacement_pairing_eq ha hs u w w' p p' hp hp' g hu]
  have hleft (x : Vec d) : vecDot (g x) (w.toH1.grad x - w'.toH1.grad x) =
      vecDot (g x) (w.toH1.grad x - w₀.grad x) - vecDot (g x) (w'.toH1.grad x - w₀.grad x) := by
    simp only [vecDot_sub_right]
    ring
  have hi (v : H1Function Q) : IntegrableOn
      (fun x ↦ vecDot (g x) (v.grad x - w₀.grad x)) Q :=
    integrableOn_vecDot_of_memVectorL2 hg
      (v.grad_memVectorL2.sub w₀.grad_memVectorL2)
  simp_rw [hleft]
  rw [volumeAverage, integral_sub (hi _) (hi _), mul_sub]
  change volumeAverage Q _ - volumeAverage Q _ ≤ _
  have habs : ∀ x y : ℝ, x - y ≤ |x| + |y| := fun x y ↦ by
    rw [sub_eq_add_neg]
    exact add_le_add (le_abs_self _) (neg_le_abs _)
  exact (habs _ _).trans
    ((add_le_add h₁ h₂).trans_eq (by ring))

include e_J_var e_app_error e_full_pair in
/-- Equation (3.42). The harmonic replacement's gradient energy is at most that of the forced
solution plus the mixed forcing error. -/
theorem exists_harmonic_replacement_energy_le_of_inputs :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (n c : ℤ) (hc : c ≤ n)
      (a : CoeffField d) (ν : ℝ), 0 < ν →
      IsUniformlyElliptic (cube z n) a →
      (∀ᵐ x ∂volume.restrict (cube z n), a x + matTranspose (a x) = (2 * ν) • (1 : Mat d)) →
      ∀ (u : H1Function (cube z n)) (w : AHarmonicFunction a (cube z n))
        (p : H10Function (cube z n)), w.toH1 = u + p.toH1Function →
        ∀ g : Vec d → Vec d, MemVectorL2 (cube z n) g →
          fracSeminorm (1 / 4) (cube z n) g ≠ ∞ → volumeAverageVec (cube z n) g = 0 →
          IsDivFormWeakSolutionOn a (cube z n) u g →
          Real.sqrt ν * vectorNormalizedL2On (cube z n) w.toH1.grad ≤
            Real.sqrt ν * vectorNormalizedL2On (cube z n) u.grad +
              C * partitionErrorMax z n c hc a 1 * (fracFullNorm c (cube z n) g).toReal := by
  obtain ⟨C, hC, hpair⟩ := exists_adjoint_replacement_pairing_le_of_inputs
    (d := d) e_J_var e_app_error e_full_pair
  refine ⟨C / 2, by positivity, ?_⟩
  intro z n c hc a ν hν ha hs u w p hp g hg hgf hmean hu
  let Q := cube z n
  have hQ : IsOpenBoundedConvexDomain Q := by
    change IsOpenBoundedConvexDomain (cube z n)
    rw [cube_eq_axisCube]
    exact isOpenBoundedConvexDomain_axisCube _ _
  let : IsFiniteMeasure (volumeMeasureOn Q) := hQ.isFiniteMeasure_restrict_volume
  have hone : IsUniformlyElliptic Q (fun _ ↦ (1 : Mat d)) := by
    refine ⟨fun i j ↦ memLp_const _, 1, one_pos, .of_forall fun x ξ ↦ ?_⟩
    rw [one_mul, show matVecMul 1 ξ = ξ from Matrix.one_mulVec _]
    rfl
  obtain ⟨w', ⟨q, hq⟩, _⟩ := exists_harmonic_boundary_correction hQ
    (isUniformlyElliptic_transpose ha) w.toH1
  obtain ⟨w₀, ⟨r, hr⟩, _⟩ := exists_harmonic_boundary_correction hQ hone w.toH1
  have hq' : w'.toH1 = u + (p + q).toH1Function := by
    rw [hq, hp]
    change _ = u + (p.toH1Function + q.toH1Function)
    exact add_assoc _ _ _
  have hw₀ : IsWeaklyHarmonicOn Q w₀.toH1 := by
    intro φ
    simpa only [show ∀ v : Vec d, matVecMul 1 v = v from Matrix.one_mulVec]
      using w₀.isHarmonic.2 φ
  have htr : HasZeroTraceDifferenceOn Q w.toH1 w₀.toH1 := replacement_trace (-r) (by
    rw [hr]
    change w.toH1 = w.toH1 + r.toH1Function + (-1 : ℝ) • r.toH1Function
    rw [neg_one_smul, add_neg_cancel_right])
  have htr' : HasZeroTraceDifferenceOn Q w'.toH1 w₀.toH1 := replacement_trace (q-r) (by
    rw [hq, hr]
    change w.toH1 + q.toH1Function = w.toH1 + r.toH1Function + (q.toH1Function - r.toH1Function)
    rw [add_assoc, add_comm r.toH1Function, sub_add_cancel])
  have h := hpair z n c hc a ν hν ha hs u w w' w₀.toH1 p (p+q) hp hq'
    hw₀ htr htr' g hg hgf hmean hu
  let X := vectorNormalizedL2On Q w.toH1.grad
  let Y := vectorNormalizedL2On Q u.grad
  let B := partitionErrorMax z n c hc a 1 * (fracFullNorm c Q g).toReal
  let V := volumeAverage Q (fun x ↦ vecDot (w.toH1.grad x) (p.grad x))
  have hX : 0 ≤ X := normalizedL2On_nonneg _ _
  have hY : 0 ≤ Y := normalizedL2On_nonneg _ _
  have hB : 0 ≤ B := by
    have hcard : (cellIndex d c n).ncard ≠ 0 := by rw [ncard_cellIndex hc]; positivity
    obtain ⟨i, hi⟩ := Set.nonempty_of_ncard_ne_zero hcard
    exact mul_nonneg ((Real.sqrt_nonneg _).trans (partitionError_ge hc z a 1 i hi))
      ENNReal.toReal_nonneg
  have hsplit : X ^ 2 = volumeAverage Q (fun x ↦ vecDot (w.toH1.grad x) (u.grad x)) + V := by
    dsimp only [X]
    rw [vectorNormalizedL2On, normalizedL2On]
    simp only [euclideanNorm_sq]
    have hpos : 0 ≤ volumeAverage Q (fun x ↦ vecNormSq (w.toH1.grad x)) :=
      mul_nonneg (by positivity) (integral_nonneg fun _ ↦ vecNormSq_nonneg _)
    rw [Real.sq_sqrt hpos]
    have hpoint (x : Vec d) :
        vecNormSq (w.toH1.grad x) =
          vecDot (w.toH1.grad x) (u.grad x) + vecDot (w.toH1.grad x) (p.grad x) := by
      have hgrad := congrArg (fun t : H1Function Q ↦ t.grad x) hp
      simp only [H1Function.add_grad] at hgrad
      rw [← vecDot_add_right, ← hgrad]
      rfl
    simp_rw [hpoint]
    unfold V volumeAverage
    rw [integral_add
      (integrableOn_vecDot_of_memVectorL2 w.toH1.grad_memVectorL2 u.grad_memVectorL2)
      (integrableOn_vecDot_of_memVectorL2 w.toH1.grad_memVectorL2 p.toH1Function.grad_memVectorL2),
      mul_add]
  have hCS := normalized_pair_le w.toH1.grad_memVectorL2 u.grad_memVectorL2
  change _ ≤ X * Y at hCS
  change 2 * ν * V ≤ C * _ * _ * Real.sqrt ν * X at h
  have hV : ν * V ≤ (C/2) * B * (Real.sqrt ν * X) := by dsimp [B]; linarith only [h]
  have henergy : (Real.sqrt ν * X) ^ 2 ≤
      (Real.sqrt ν * X) * (Real.sqrt ν * Y + (C/2) * B) := by
    rw [mul_pow, Real.sq_sqrt hν.le, hsplit, mul_add]
    have hprod : Real.sqrt ν * X * (Real.sqrt ν * Y + C / 2 * B) =
        ν * (X * Y) + (C / 2 * B) * (Real.sqrt ν * X) := by
      rw [mul_add, show Real.sqrt ν * X * (Real.sqrt ν * Y) =
        (Real.sqrt ν) ^ 2 * (X * Y) by ring, Real.sq_sqrt hν.le, mul_comm (C / 2 * B)]
    rw [hprod]
    exact add_le_add (mul_le_mul_of_nonneg_left hCS hν.le) hV
  change Real.sqrt ν * X ≤ Real.sqrt ν * Y + C / 2 * partitionErrorMax z n c hc a 1 * _
  rw [mul_assoc (C / 2)]
  change Real.sqrt ν * X ≤ Real.sqrt ν * Y + C / 2 * B
  by_cases hx : X = 0
  · rw [hx, mul_zero]
    positivity
  exact le_of_mul_le_mul_left (by rw [← sq]; exact henergy)
    (mul_pos (Real.sqrt_pos.2 hν) (lt_of_le_of_ne hX (Ne.symm hx)))

end

end AZCondensed.Local.OneCube
