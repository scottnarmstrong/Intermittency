module

public import AZCondensed.Local.OneCube.Partition
public import AZCondensed.Prelim.Fractional.Besov
public import AZCondensed.Prelim.Fractional.Norms
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.Carrier
public import Homogenization.PDE.Harmonic
public import Homogenization.Sobolev.Fractional.EuclideanWspLocalization
import AZCondensed.Local.OneCube.LocalFlux
import AZCondensed.Model.Basic.Domains
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import Homogenization.Ambient.BlockMatrix
import Homogenization.PDE.DirichletRHS

/-! # The forced flux restricted to a subcube -/

public section

open MeasureTheory Homogenization AZCondensed.Prelim
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

namespace AZCondensed.Local.OneCube

variable {d : ℕ}

private theorem subcube_frac_finite {Q U : Set (Vec d)} {g : Vec d → Vec d}
    (hsub : U ⊆ Q) (hU : volume U ≠ 0) (hQ : volume Q ≠ ∞)
    (hg : fracSeminorm (1 / 4) Q g ≠ ∞) : fracSeminorm (1 / 4) U g ≠ ∞ := by
  let K := fun (x y : Vec d) ↦ ENNReal.ofReal (vecNormSq (g x - g y)) *
    ENNReal.ofReal (euclideanDist x y) ^ (-((d : ℝ) + 2 * (1 / 4 : ℝ)))
  have ht : (∫⁻ x in Q, ∫⁻ y in Q, K x y) ≠ ∞ := by
    intro ht
    apply hg
    unfold fracSeminorm
    change ((volume Q)⁻¹ * (∫⁻ x in Q, ∫⁻ y in Q, K x y)) ^ (1 / 2 : ℝ) = ∞
    rw [ht, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr hQ), ENNReal.top_rpow_of_pos (by norm_num)]
  exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.mpr hU) (ne_top_of_le_ne_top ht
      ((lintegral_mono fun x ↦ lintegral_mono_set hsub).trans (lintegral_mono_set hsub))))

theorem volumeAverageVec_sub_average_eq_zero {Q : Set (Vec d)} {g : Vec d → Vec d}
    [IsFiniteMeasure (volume.restrict Q)] (hg : MemVectorL2 Q g)
    (hQ : (volume Q).toReal ≠ 0) :
    volumeAverageVec Q (fun x ↦ g x - volumeAverageVec Q g) = 0 := by
  ext i
  change volumeAverage Q (fun x ↦ g x i - volumeAverage Q (fun x ↦ g x i)) = 0
  unfold volumeAverage
  rw [integral_sub ((hg.eval i).integrable one_le_two) (integrable_const _),
    setIntegral_const, smul_eq_mul, ← mul_assoc]
  change (volume Q).toReal⁻¹ * (_ - ((volume Q).toReal * (volume Q).toReal⁻¹) * _) = 0
  rw [mul_inv_cancel₀ hQ, one_mul, sub_self, mul_zero]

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
    (e_atom_partition : ∀ (z : Vec d) (n : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (cube z n) a → ∀ ν σ : ℝ, 0 < ν → 0 < σ →
      (∀ᵐ x ∂volume.restrict (cube z n), symmPart (a x) = ν • (1 : Mat d)) →
      ∀ (I : Type) [Countable I] (P : I → Set (Vec d)),
        (∀ i, ∃ (R : Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d) (r : ℝ),
          0 < r ∧ P i = matVecMul R.1 '' axisCube x r) →
        Pairwise (fun i j ↦ Disjoint (P i) (P j)) →
        (⋃ i, P i) =ᵐ[volume] cube z n →
        homogenizationAtom (cube z n) a σ ≤ ∑' i,
          (volume (P i)).toReal / (volume (cube z n)).toReal * homogenizationAtom (P i) a σ)
    (e_local_inherit : ∀ (z : Vec d) (m l : ℤ) (_hlm : l ≤ m)
      (i : Fin d → ℤ) (_hi : i ∈ cellIndex d l m)
      (a : CoeffField d) (_ha : IsUniformlyElliptic (cube z m) a)
      (ν σ s t : ℝ) (_hν : 0 < ν) (_hσ : 0 < σ)
      (_hs : 0 < s) (_hst : s ≤ t)
      (_haSym : ∀ᵐ x ∂volume.restrict (cube z m), symmPart (a x) = ν • (1 : Mat d)),
      let y := z + (3 : ℝ) ^ l • fun j ↦ (i j : ℝ)
      Real.sqrt (homogenizationAtom (cube y l) a σ) ≤ homogenizationError y l t a σ ∧
        homogenizationError y l t a σ ≤ homogenizationError y l s a σ ∧
        homogenizationError y l s a σ ≤
          (3 : ℝ) ^ (s * ((m - l : ℤ) : ℝ)) * homogenizationError z m s a σ)

include e_J_var e_app_error e_full_pair e_atom_partition e_local_inherit in
/-- Equation (3.47). Restricting to a subcube gives the directional estimate in Euclidean norm with
the inherited partition error and the recentered forcing. -/
theorem exists_subcube_mean_forced_flux_le_of_inputs :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (n c l : ℤ) (hc : c ≤ n) (_hl : l ≤ n)
      (i : Fin d → ℤ), i ∈ cellIndex d l n →
      ∀ (a : CoeffField d) (ν : ℝ), 0 < ν →
      IsUniformlyElliptic (cube z n) a →
      (∀ᵐ x ∂volume.restrict (cube z n), a x + matTranspose (a x) = (2 * ν) • (1 : Mat d)) →
      ∀ (u : H1Function (cube z n)) (g : Vec d → Vec d),
        MemVectorL2 (cube z n) g → fracSeminorm (1 / 4) (cube z n) g ≠ ∞ →
        IsDivFormWeakSolutionOn a (cube z n) u g →
        let U := cube (z + triadicLatticePoint l i) l
        let B := partitionErrorMax z n c hc a 1
        Real.sqrt (vecNormSq (volumeAverageVec U (fun x ↦ matVecMul (a x - 1) (u.grad x)))) ≤
          Real.sqrt (2 * ν * homogenizationAtom U a 1) * vectorNormalizedL2On U u.grad +
          C * (3 : ℝ) ^ ((max (c-l) 0 : ℤ) / (8 : ℝ)) * B * (1 + B) *
            (fracFullNorm (min c l) U (fun x ↦ g x - volumeAverageVec U g)).toReal := by
  obtain ⟨C, hC, hflux⟩ := exists_mean_forced_flux_le_of_inputs (d := d)
    e_J_var e_app_error e_full_pair e_atom_partition e_local_inherit
  refine ⟨C, hC, ?_⟩
  intro z n c l hc hl i hi a ν hν ha hs u g hg hfrac hu U B
  let Q := cube z n
  let y := z + triadicLatticePoint l i
  let G := fun x ↦ g x - volumeAverageVec U g
  let N := (fracFullNorm (min c l) U G).toReal
  let Y := volumeAverageVec U (fun x ↦ matVecMul (a x - 1) (u.grad x))
  let s := Real.sqrt (vecNormSq Y)
  let A := Real.sqrt (2 * ν * homogenizationAtom U a 1) * vectorNormalizedL2On U u.grad
  let T := (3 : ℝ) ^ ((max (c-l) 0 : ℤ) / (16 : ℝ))
  have hspos : 0 ≤ s := Real.sqrt_nonneg _
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have B_nonneg (m k : ℤ) (hk : k ≤ m) (x : Vec d) : 0 ≤ partitionErrorMax x m k hk a 1 := by
    have hcard : (cellIndex d k m).ncard ≠ 0 := by rw [ncard_cellIndex hk]; positivity
    obtain ⟨j, hj⟩ := Set.nonempty_of_ncard_ne_zero hcard
    exact (Real.sqrt_nonneg _).trans (partitionError_ge hk x a 1 j hj)
  have hB : 0 ≤ B := B_nonneg n c hc z
  change s ≤ A + C * _ * B * (1+B) * N
  by_cases hzero : s = 0
  · rw [hzero]
    exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg _ _)) (by positivity)
  have hsub : U ⊆ Q := by
    apply (cube_subset_cube_iff hl _ _).2
    rw [add_sub_cancel_left]
    exact latticePoint_margin hl hi
  have hU := Model.cube_isDomain y l
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU.2.1.measure_lt_top.ne
  have hvol : 0 < (volume U).toReal := by
    change 0 < (volume (cube y l)).toReal
    rw [volume_cube_toReal]
    positivity
  have hμ : volume.restrict U ≤ volume.restrict Q := Measure.restrict_mono hsub le_rfl
  have hgU : MemVectorL2 U g := hg.mono_measure hμ
  have hgG : MemVectorL2 U G := hgU.sub (memLp_const _)
  have hfracG : fracSeminorm (1 / 4) U G ≠ ∞ := by
    rw [fracSeminorm_sub_const]
    exact subcube_frac_finite hsub (ENNReal.toReal_pos_iff.1 hvol).1.ne'
      (Model.cube_isDomain z n).2.1.measure_lt_top.ne hfrac
  let v : H1Function U := u.restrict hU.1 hsub
  have hv : IsDivFormWeakSolutionOn a U v G := by
    intro φ
    have ht := isDivFormWeakSolutionOn_restrict hU.1 hsub hu φ
    change (∫ x in U, vecDot (matVecMul (a x) (v.grad x)) (φ.grad x)) =
      -∫ x in U, vecDot (g x) (φ.grad x) at ht
    rw [ht]
    unfold G
    rw [integral_vecDot_sub_const_zeroTraceGrad_eq hgU φ (volumeAverageVec U g)]
  obtain ⟨lam, hlam, hae⟩ := ha.2
  have haU : IsUniformlyElliptic U a :=
    ⟨fun i j ↦ (ha.1 i j).mono_measure hμ, lam, hlam, ae_mono hμ hae⟩
  let e := s⁻¹ • Y
  have he : vecNormSq e = 1 := by
    rw [show e = s⁻¹ • Y from rfl, vecNormSq_smul, ← Real.sq_sqrt (vecNormSq_nonneg Y)]
    change s⁻¹ ^ 2 * s ^ 2 = 1
    rw [← mul_pow, inv_mul_cancel₀ hzero, one_pow]
  have heY : vecDot e Y = s := by
    rw [show e = s⁻¹ • Y from rfl, vecDot_smul_left, ← show vecNormSq Y = vecDot Y Y from rfl,
      ← Real.sq_sqrt (vecNormSq_nonneg Y)]
    change s⁻¹ * s ^ 2 = s
    field_simp
  have hbound := hflux y l (min c l) (min_le_right _ _) a ν hν haU (ae_mono hμ hs)
    v G hgG hfracG (volumeAverageVec_sub_average_eq_zero hgU hvol.ne') hv e he
  let B' := partitionErrorMax y l (min c l) (min_le_right _ _) a 1
  change vecDot e Y ≤ A + C * B' * (1 + B') * N at hbound
  rw [heY] at hbound
  have hsym : ∀ᵐ x ∂volume.restrict Q, symmPart (a x) = ν • (1 : Mat d) := by
    filter_upwards [hs] with x hx
    rw [symmPart_eq_smul_add_transpose, hx, smul_smul]
    congr 1
    ring
  have hB' : B' ≤ T * B :=
    partitionError_subcube_le_of_inputs e_local_inherit z n c l hc hl i hi a ha ν 1 hν one_pos hsym
  have hT : 1 ≤ T := Real.one_le_rpow (by norm_num) (by positivity)
  have hb' : B' * (1 + B') ≤ T ^ 2 * (B * (1+B)) := by
    have := B_nonneg l (min c l) (min_le_right c l) y
    calc
      _ ≤ (T * B) * (1 + T * B) := by gcongr
      _ ≤ (T * B) * (T * (1 + B)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [mul_add, mul_one]
        exact add_le_add_left hT _
      _ = _ := by ring
  have hpow : T ^ 2 = (3 : ℝ) ^ ((max (c-l) 0 : ℤ) / (8 : ℝ)) := by
    dsimp [T]
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    norm_num
    ring
  refine hbound.trans ?_
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb' hN) hC.le
  rw [hpow] at h
  exact add_le_add_right (by simpa only [mul_assoc] using h) A

end AZCondensed.Local.OneCube
