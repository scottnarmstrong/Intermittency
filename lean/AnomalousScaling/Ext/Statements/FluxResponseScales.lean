module

public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Prelim.HomogDet.CompareNorms
public import Algsuperdiff.Section4.Support.Dirichlet
import AnomalousScaling.FirstOrder.PropAB.Cells
import AnomalousScaling.Ext.Statements.ErrorExponents
import AnomalousScaling.Ext.Statements.GeometricNorm
import AnomalousScaling.Prelim.Compare.Flux
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.Prelim.HomogDet.FluxResponse
import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.Prelim.HomogDet2.FracSeminorm
import AnomalousScaling.Prelim.Perturb.SmoothTransport
import AnomalousScaling.Prelim.Perturb.SubcubeBudget
import Algsuperdiff.Section3.Provider.ErrorComparison.Monotonicity
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction

/-!
# Coarse-graining an elliptic operator with forcing, at every pair of scales

ABK26 Lemma 2.13, (2.94), for all `n ≤ m`: the flux defect `(a - σ₀)∇u` on `□_m` is bounded in
`H^{-s}` by the truncated error `ℰ_{s,∞,1}(□_m, n; a, σ₀)`, and the forcing enters with the factor
`3^{-s(m-n)}`. The case `n = m` is `exists_fluxResponse_forced_rotCube`; the general case applies it
on the cubes `z + □_n` and sums with the Cauchy–Schwarz inequality.
-/

public section

open MeasureTheory Homogenization Homogenization.Book
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ} {R : Mat d}

/-- `ℰ_{s,∞,q}(R(x + □_l), k; a, σ)`, ABK26 Definition 2.4 with `a₀ = σ I`: the scales above `k` are
left out. For `k = l` this is `homogError`. -/
@[expose] noncomputable def homogErrorUpTo [NeZero d] (s : ℝ) (q : Ch02.MultiscaleExponent)
    (R : Mat d) (x : Vec d) (l k : ℤ) (a : CoeffField d) (σ : ℝ) : ℝ :=
  Ch02.HomogenizationError (originCube d l) k s .infinity q (cubeFamily l (rigidPull R x a))
    (σ • (1 : Mat d))

theorem homogErrorUpTo_self [NeZero d] (s : ℝ) (q : Ch02.MultiscaleExponent) (R : Mat d)
    (x : Vec d) (l : ℤ) (a : CoeffField d) (σ : ℝ) :
    homogErrorUpTo s q R x l l a σ = homogError s .infinity q R x l a σ := rfl

private theorem cell_subset (R : Mat d) (x : Vec d) {k l : ℤ} (hk : k ≤ l) {z : Fin d → ℤ}
    (hz : z ∈ cellIndex d k l) :
    rotCube R (x + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) k ⊆ rotCube R x l :=
  perturb_subcube_subset R x hk hz

private theorem error_eq [NeZero d] (Q : TriadicCube d) (n : ℤ) (s : ℝ) (q : Ch02.MultiscaleExponent)
    (F : Ch02.TriadicCoeffFamily d) (a0 : Mat d) :
    Ch02.HomogenizationError Q n s .infinity q F a0 =
      geometricNorm s q fun l : ℕ ↦ Ch02.scaleResponseAtScale Q (n - l) .infinity F a0 := by
  cases q <;> rfl

/-- The error on a cell is at most the truncated error of the whole cube. -/
private theorem homogError_cell_le [NeZero d] (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {x : Vec d} {k l : ℤ} (hk : k ≤ l) {a : CoeffField d}
    (ha : IsUniformlyElliptic (rotCube R x l) a) {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ)
    {q : Ch02.MultiscaleExponent} (hq : q.IsAdmissible) {z : Fin d → ℤ}
    (hz : z ∈ cellIndex d k l) :
    0 ≤ homogError s .infinity q R (x + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) k a σ ∧
    homogError s .infinity q R (x + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) k a σ ≤
      homogErrorUpTo s q R x l k a σ := by
  set y := x + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ) with hy
  have hF := isFamilyOn_cubeFamily (exists_isFamilyOn_rigidPull hR ha)
  have hG := isFamilyOn_cubeFamily (exists_isFamilyOn_rigidPull hR
    (perturb_elliptic_restrict ha (cell_subset R x hk hz)))
  rw [← hy] at hG
  set F := cubeFamily l (rigidPull R x a)
  set G := cubeFamily k (rigidPull R y a)
  have hle : ∀ n : ℕ,
      Ch02.scaleResponseAtScale (originCube d k) (k - n) .infinity G (σ • (1 : Mat d)) ≤
        Ch02.scaleResponseAtScale (originCube d l) (k - n) .infinity F (σ • (1 : Mat d)) := by
    intro n
    have hkn : k - (n : ℤ) ≤ k := by lia
    change Ch02.maxDescendantNormalizedBlockResponseAtScale (originCube d k) (k - n) G _ ^
      (1 / 2 : ℝ) ≤ Ch02.maxDescendantNormalizedBlockResponseAtScale (originCube d l) (k - n) F _ ^
        (1 / 2 : ℝ)
    rw [← sSup_coarseJ_triadicSubcubes hR hG hkn hσ,
      ← sSup_coarseJ_triadicSubcubes hR hF (hkn.trans hk) hσ]
    refine Real.rpow_le_rpow (Real.sSup_nonneg (by rintro _ ⟨Q, _, rfl⟩; exact coarseJ_nonneg ..))
      ?_ (by norm_num)
    refine Real.sSup_le ?_ (Real.sSup_nonneg (by rintro _ ⟨Q, _, rfl⟩; exact coarseJ_nonneg ..))
    rintro _ ⟨Q, hQ, rfl⟩
    refine le_csSup (Set.Finite.bddAbove (Set.Finite.image _ ?_))
      ⟨Q, perturb_nested_subcubes R x hk hkn hz hQ, rfl⟩
    refine ((finite_cellIndex_of_le (d := d) (hkn.trans hk)).image
      fun w ↦ rotCube R (x + (3 : ℝ) ^ (k - n : ℤ) • fun i ↦ (w i : ℝ)) (k - n)).subset ?_
    rintro Q ⟨w, hw, rfl⟩
    exact ⟨w, hw, rfl⟩
  have h0 : ∀ n : ℕ, 0 ≤
      Ch02.scaleResponseAtScale (originCube d k) (k - n) .infinity G (σ • (1 : Mat d)) := fun n ↦
    Ch02.scaleResponseAtScale_infinity_nonneg (originCube d k)
      (show k - (n : ℤ) ≤ (originCube d k).scale by change k - (n : ℤ) ≤ k; lia) G _
  have hC : ∀ n : ℕ,
      Ch02.scaleResponseAtScale (originCube d l) (k - n) .infinity F (σ • (1 : Mat d)) ≤ _ :=
    fun n ↦ Ch02.scaleResponseAtScale_infinity_le_uniform (originCube d l)
      (show k - (n : ℤ) ≤ (originCube d l).scale by change k - (n : ℤ) ≤ l; lia) F _
  change 0 ≤ Ch02.HomogenizationError (originCube d k) k s .infinity q G _ ∧
    Ch02.HomogenizationError (originCube d k) k s .infinity q G _ ≤
      Ch02.HomogenizationError (originCube d l) k s .infinity q F _
  rw [error_eq, error_eq]
  exact ⟨geometricNorm_nonneg hs hq h0, geometricNorm_mono hs hq h0 hle hC⟩

/-- The average over a rotated cube is the mean of the averages over its cells. -/
private theorem volumeAverage_eq_cells (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d)
    {k l : ℤ} (hk : k ≤ l) {f : Vec d → ℝ} (hf : IntegrableOn f (rotCube R x l)) :
    volumeAverage (rotCube R x l) f = (∑ z ∈ (finite_cellIndex_of_le (d := d) hk).toFinset,
      volumeAverage (rotCube R (x + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) k) f) /
        (finite_cellIndex_of_le (d := d) hk).toFinset.card := by
  have hav : ∀ (w : Vec d) (j : ℤ), volumeAverage (rotCube R w j) f =
      volumeAverage (cube w j) fun y ↦ f (matVecMul R (y + 0)) := fun w j ↦ by
    have h := volumeAverage_comp_rigid hR 0 (rotCube R w j) f
    have hpre := preimage_rigid_rotCube hR 0 w j
    rw [zero_add] at hpre
    rw [← h, hpre]
  have hint : IntegrableOn (fun y ↦ f (matVecMul R (y + 0))) (cube x l) := by
    have h := measurePreserving_rigid_cube hR 0 x l
    rw [zero_add] at h
    exact h.integrable_comp_of_integrable hf
  rw [hav, FirstOrder.foProp_average_cells hk hint,
    finsum_mem_eq_finite_toFinset_sum _ (finite_cellIndex_of_le (d := d) hk),
    Set.ncard_eq_toFinset_card _ (finite_cellIndex_of_le (d := d) hk)]
  exact congrArg (· / _) (Finset.sum_congr rfl fun z _ ↦ (hav _ _).symm)

/-- The mean of the squares of the seminorms on the cells. -/
private theorem mean_fracSeminorm_sq_le (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d)
    {k l : ℤ} (hk : k ≤ l) (s : ℝ) {g : Vec d → Vec d}
    (hg : fracSeminorm s (rotCube R x l) g ≠ ∞) :
    (∀ z ∈ cellIndex d k l,
      fracSeminorm s (rotCube R (x + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) k) g ≠ ∞) ∧
    (∑ z ∈ (finite_cellIndex_of_le (d := d) hk).toFinset,
      (fracSeminorm s (rotCube R (x + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) k) g).toReal ^ 2) /
        (finite_cellIndex_of_le (d := d) hk).toFinset.card ≤
      (fracSeminorm s (rotCube R x l) g).toReal ^ 2 := by
  have hfin := finite_cellIndex_of_le (d := d) hk
  have h := average_fracSeminorm_sq_le hR x hk s g
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Set.ncard_eq_toFinset_card _ hfin] at h
  have htop : fracSeminorm s (rotCube R x l) g ^ 2 ≠ ∞ := ENNReal.pow_ne_top hg
  have hsum : ∑ z ∈ hfin.toFinset,
      fracSeminorm s (rotCube R (x + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) k) g ^ 2 ≠ ∞ := by
    intro h'
    rw [h', ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top _)] at h
    exact htop (top_le_iff.1 h)
  have hterm := ENNReal.sum_ne_top.1 hsum
  refine ⟨fun z hz h' ↦ hterm z (hfin.mem_toFinset.2 hz) (by rw [h']; rfl), ?_⟩
  have h2 := ENNReal.toReal_mono htop h
  rw [ENNReal.toReal_div, ENNReal.toReal_sum hterm, ENNReal.toReal_natCast,
    ENNReal.toReal_pow] at h2
  simpa only [ENNReal.toReal_pow] using h2

/-- The Cauchy–Schwarz inequality for means. -/
private theorem mean_mul_le {ι : Type*} (S : Finset ι) {p q : ι → ℝ} {P Q : ℝ} (hP : 0 ≤ P)
    (hQ : 0 ≤ Q) (hp : (∑ i ∈ S, p i ^ 2) / S.card ≤ P ^ 2)
    (hq : (∑ i ∈ S, q i ^ 2) / S.card ≤ Q ^ 2) : (∑ i ∈ S, p i * q i) / S.card ≤ P * Q := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hP hQ)
  rw [div_pow, mul_pow, sq (S.card : ℝ), ← div_div]
  refine le_trans ?_ (mul_le_mul hp hq (by positivity) (sq_nonneg P))
  rw [div_mul_div_comm, div_div]
  exact div_le_div_of_nonneg_right (Finset.sum_mul_sq_le_sq_mul_sq S p q) (by positivity)

/-- **ABK26 Lemma 2.13, (2.94)**, for all `k ≤ l`, on `R(x + □_l)`, for a field which is uniformly
elliptic there; the dual norm is expressed by pairing with fields of `H^s`. -/
theorem exists_fluxResponse_forced_scales (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ R : Mat d, R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ (x : Vec d) (k l : ℤ), k ≤ l → ∀ a : CoeffField d,
      IsUniformlyElliptic (rotCube R x l) a →
      ∀ σ : ℝ, 0 < σ → ∀ s : ℝ, 0 < s → s < 1 → ∀ g : Vec d → Vec d,
        MemVectorL2 (rotCube R x l) g → fracSeminorm s (rotCube R x l) g ≠ ∞ →
      ∀ u : H1Function (rotCube R x l), IsDivFormWeakSolutionOn a (rotCube R x l) u g →
      ∀ ψ : Vec d → Vec d, MemVectorL2 (rotCube R x l) ψ →
        fracSeminorm s (rotCube R x l) ψ ≠ ∞ →
        |volumeAverage (rotCube R x l)
            (fun y ↦ vecDot (matVecMul (a y) (u.grad y) - σ • u.grad y) (ψ y))| ≤
          C * (s⁻¹ * Real.sqrt σ *
                Real.sqrt (volumeAverage (rotCube R x l)
                  fun y ↦ vecDot (u.grad y) (matVecMul (a y) (u.grad y))) *
                homogErrorUpTo s (.finite 1) R x l k a σ +
              (3 : ℝ) ^ (-(s * ((l - k : ℤ) : ℝ))) * s ^ (-(9 / 2) : ℝ) *
                (1 + homogErrorUpTo (s / 2) (.finite 2) R x l k a σ ^ 2) *
                ((3 : ℝ) ^ (s * l) * (fracSeminorm s (rotCube R x l) g).toReal)) *
            ((3 : ℝ) ^ (s * l) * fracFullNorm s l (rotCube R x l) ψ) := by
  obtain ⟨C, hC, H⟩ := exists_fluxResponse_forced_rotCube d
  refine ⟨C, hC, fun R hR x k l hk a ha σ hσ s hs hs1 g hg hgfin u hu ψ hψ hψfin ↦ ?_⟩
  have hS := finite_cellIndex_of_le (d := d) hk
  set S := hS.toFinset with hSdef
  have hSmem : ∀ z ∈ S, z ∈ cellIndex d k l := fun z hz ↦ hS.mem_toFinset.1 hz
  set V : (Fin d → ℤ) → Set (Vec d) := fun z ↦
    rotCube R (x + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) k with hV
  have hVQ : ∀ z ∈ S, V z ⊆ rotCube R x l := fun z hz ↦ cell_subset R x hk (hSmem z hz)
  have h3k : 0 < (3 : ℝ) ^ (s * k) := Real.rpow_pos_of_pos three_pos _
  have h3l : (3 : ℝ) ^ (s * k) ≤ (3 : ℝ) ^ (s * l) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (Int.cast_le.2 hk) hs.le)
  -- integrability and positivity
  have hflux := compare_memVectorL2_flux ha u.grad_memVectorL2
  have hdef : MemVectorL2 (rotCube R x l)
      fun y ↦ matVecMul (a y) (u.grad y) - σ • u.grad y :=
    hflux.sub (u.grad_memVectorL2.const_smul σ)
  have hen0 : ∀ W ⊆ rotCube R x l, 0 ≤ volumeAverage W
      fun y ↦ vecDot (u.grad y) (matVecMul (a y) (u.grad y)) := by
    intro W hW
    obtain ⟨-, lam, hlam, h⟩ := ha
    refine mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg_of_ae ?_)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hW h] with y hy
    exact (mul_nonneg hlam.le (vecNormSq_nonneg _)).trans (hy _)
  have hsq0 : ∀ W : Set (Vec d), 0 ≤ volumeAverage W fun y ↦ vecNormSq (ψ y) := fun W ↦
    mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg fun y ↦ vecNormSq_nonneg _)
  -- the four quantities on the cells
  set e : (Fin d → ℤ) → ℝ := fun z ↦ Real.sqrt (volumeAverage (V z)
    fun y ↦ vecDot (u.grad y) (matVecMul (a y) (u.grad y))) with he
  set h : (Fin d → ℤ) → ℝ := fun z ↦ Real.sqrt (volumeAverage (V z)
    fun y ↦ vecNormSq (ψ y)) with hh
  set G : (Fin d → ℤ) → ℝ := fun z ↦ (fracSeminorm s (V z) g).toReal with hGdef
  set W : (Fin d → ℤ) → ℝ := fun z ↦ (fracSeminorm s (V z) ψ).toReal with hWdef
  set eQ := Real.sqrt (volumeAverage (rotCube R x l)
    fun y ↦ vecDot (u.grad y) (matVecMul (a y) (u.grad y))) with heQ
  set hQ := Real.sqrt (volumeAverage (rotCube R x l) fun y ↦ vecNormSq (ψ y)) with hhQ
  set GQ := (fracSeminorm s (rotCube R x l) g).toReal with hGQ
  set WQ := (fracSeminorm s (rotCube R x l) ψ).toReal with hWQ
  have he2 : (∑ z ∈ S, e z ^ 2) / S.card ≤ eQ ^ 2 := by
    rw [heQ, Real.sq_sqrt (hen0 _ subset_rfl), volumeAverage_eq_cells hR x hk
      (integrableOn_vecDot_of_memVectorL2 u.grad_memVectorL2 hflux)]
    refine le_of_eq (congrArg (· / _) (Finset.sum_congr rfl fun z hz ↦ ?_))
    exact Real.sq_sqrt (hen0 _ (hVQ z hz))
  have hh2 : (∑ z ∈ S, h z ^ 2) / S.card ≤ hQ ^ 2 := by
    have hint : IntegrableOn (fun y ↦ vecNormSq (ψ y)) (rotCube R x l) :=
      integrableOn_vecDot_of_memVectorL2 hψ hψ
    rw [hhQ, Real.sq_sqrt (hsq0 _), volumeAverage_eq_cells hR x hk hint]
    exact le_of_eq (congrArg (· / _) (Finset.sum_congr rfl fun z _ ↦ Real.sq_sqrt (hsq0 _)))
  obtain ⟨hGfin, hG2⟩ := mean_fracSeminorm_sq_le hR x hk s hgfin
  obtain ⟨hWfin, hW2⟩ := mean_fracSeminorm_sq_le hR x hk s hψfin
  have heQ0 : 0 ≤ eQ := Real.sqrt_nonneg _
  have hhQ0 : 0 ≤ hQ := Real.sqrt_nonneg _
  have hGQ0 : 0 ≤ GQ := ENNReal.toReal_nonneg
  have hWQ0 : 0 ≤ WQ := ENNReal.toReal_nonneg
  -- the errors
  set E₁ := homogErrorUpTo s (.finite 1) R x l k a σ with hE₁
  set E₂ := homogErrorUpTo (s / 2) (.finite 2) R x l k a σ with hE₂
  have h1adm : (Ch02.MultiscaleExponent.finite 1).IsAdmissible := le_refl (1 : ℝ)
  have h2adm : (Ch02.MultiscaleExponent.finite 2).IsAdmissible := one_le_two (α := ℝ)
  have hSne : S.Nonempty := by
    refine ⟨0, hS.mem_toFinset.2 ?_⟩
    change ((3 : ℝ) ^ k • fun i : Fin d ↦ (((0 : Fin d → ℤ) i : ℤ) : ℝ)) ∈
      openCubeSet (originCube d l)
    rw [mem_openCubeSet_originCube_iff]
    intro i
    have h3 : 0 < (3 : ℝ) ^ l := zpow_pos three_pos _
    simp only [Pi.smul_apply, Pi.zero_apply, Int.cast_zero, smul_zero]
    constructor <;> linarith
  set A := s⁻¹ * Real.sqrt σ * E₁ with hA
  set B := s ^ (-(9 / 2) : ℝ) * (1 + E₂ ^ 2) * (3 : ℝ) ^ (s * k) with hB
  have hB0 : 0 ≤ B := by positivity
  have hcell : ∀ z ∈ S, |volumeAverage (V z)
      (fun y ↦ vecDot (matVecMul (a y) (u.grad y) - σ • u.grad y) (ψ y))| ≤
        C * ((A * e z + B * G z) * (h z + (3 : ℝ) ^ (s * k) * W z)) := by
    intro z hz
    have hz' := hSmem z hz
    have ho := (rotCube_isDomain hR (x + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) k).1
    obtain ⟨h10, h11⟩ := homogError_cell_le hR hk ha hs hσ h1adm hz'
    obtain ⟨h20, h21⟩ := homogError_cell_le hR hk ha (half_pos hs) hσ h2adm hz'
    have h4 := H R hR _ k a (perturb_elliptic_restrict ha (hVQ z hz)) σ hσ s hs hs1 g
      (MemLp.mono_measure (Measure.restrict_mono (hVQ z hz) le_rfl) hg) (hGfin z hz')
      (u.restrict ho (hVQ z hz))
      (Algsuperdiff.Section4.Provider.ExcessDecay.isDivFormWeakSolutionOn_restrict ho
        (hVQ z hz) hu) ψ
      (MemLp.mono_measure (Measure.restrict_mono (hVQ z hz) le_rfl) hψ) (hWfin z hz')
    have hfull : (3 : ℝ) ^ (s * k) * fracFullNorm s k (V z) ψ =
        h z + (3 : ℝ) ^ (s * k) * W z := by
      rw [fracFullNorm, mul_add, ← mul_assoc, ← Real.rpow_add three_pos, add_neg_cancel,
        Real.rpow_zero, one_mul]
    rw [hfull] at h4
    refine h4.trans ?_
    rw [mul_assoc C]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) ?_) hC.le
    · rw [hA, mul_right_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      exact mul_le_mul_of_nonneg_left h11 (by positivity)
    · rw [hB, mul_assoc _ _ (G z)]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
        (mul_nonneg h3k.le ENNReal.toReal_nonneg)
      exact add_le_add le_rfl (pow_le_pow_left₀ h20 h21 2)
    · exact add_nonneg (Real.sqrt_nonneg _) (mul_nonneg h3k.le ENNReal.toReal_nonneg)
  -- summation
  have hA0 : 0 ≤ A := by
    obtain ⟨z, hz⟩ := hSne
    obtain ⟨h10, h11⟩ := homogError_cell_le hR hk ha hs hσ h1adm (hSmem z hz)
    exact mul_nonneg (by positivity) (h10.trans h11)
  have hsum : (∑ z ∈ S, (A * e z + B * G z) * (h z + (3 : ℝ) ^ (s * k) * W z)) / S.card ≤
      (A * eQ + B * GQ) * (hQ + (3 : ℝ) ^ (s * k) * WQ) := by
    have h1 := mean_mul_le S heQ0 hhQ0 he2 hh2
    have h2 := mean_mul_le S heQ0 hWQ0 he2 hW2
    have h3 := mean_mul_le S hGQ0 hhQ0 hG2 hh2
    have h4 := mean_mul_le S hGQ0 hWQ0 hG2 hW2
    have h5 := mul_nonneg hB0 h3k.le
    calc (∑ z ∈ S, (A * e z + B * G z) * (h z + (3 : ℝ) ^ (s * k) * W z)) / S.card =
          A * ((∑ z ∈ S, e z * h z) / S.card) +
            A * (3 : ℝ) ^ (s * k) * ((∑ z ∈ S, e z * W z) / S.card) +
            B * ((∑ z ∈ S, G z * h z) / S.card) +
            B * (3 : ℝ) ^ (s * k) * ((∑ z ∈ S, G z * W z) / S.card) := by
          simp only [← mul_div_assoc, Finset.mul_sum, ← add_div, ← Finset.sum_add_distrib]
          exact congrArg (· / _) (Finset.sum_congr rfl fun z _ ↦ by ring)
      _ ≤ A * (eQ * hQ) + A * (3 : ℝ) ^ (s * k) * (eQ * WQ) + B * (GQ * hQ) +
            B * (3 : ℝ) ^ (s * k) * (GQ * WQ) := by
          gcongr
      _ = _ := by ring
  have hav : |volumeAverage (rotCube R x l)
      (fun y ↦ vecDot (matVecMul (a y) (u.grad y) - σ • u.grad y) (ψ y))| ≤
        C * ((∑ z ∈ S, (A * e z + B * G z) * (h z + (3 : ℝ) ^ (s * k) * W z)) / S.card) := by
    rw [volumeAverage_eq_cells hR x hk (integrableOn_vecDot_of_memVectorL2 hdef hψ), abs_div,
      Nat.abs_cast, ← mul_div_assoc, Finset.mul_sum]
    exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum hcell)) (Nat.cast_nonneg _)
  refine hav.trans ((mul_le_mul_of_nonneg_left hsum hC.le).trans ?_)
  have hfull : (3 : ℝ) ^ (s * l) * fracFullNorm s l (rotCube R x l) ψ =
      hQ + (3 : ℝ) ^ (s * l) * WQ := by
    rw [fracFullNorm, mul_add, ← mul_assoc, ← Real.rpow_add three_pos, add_neg_cancel,
      Real.rpow_zero, one_mul]
  have hB' : (3 : ℝ) ^ (-(s * ((l - k : ℤ) : ℝ))) * s ^ (-(9 / 2) : ℝ) * (1 + E₂ ^ 2) *
      ((3 : ℝ) ^ (s * l) * GQ) = B * GQ := by
    have h3 : (3 : ℝ) ^ (-(s * ((l - k : ℤ) : ℝ))) * (3 : ℝ) ^ (s * l) = (3 : ℝ) ^ (s * k) := by
      rw [← Real.rpow_add three_pos]
      congr 1
      push_cast
      ring
    rw [hB, ← h3]
    ring
  rw [hfull, hB', mul_assoc C, show s⁻¹ * Real.sqrt σ * eQ * E₁ = A * eQ by rw [hA]; ring]
  have h6 : 0 ≤ A * eQ + B * GQ := by positivity
  gcongr

end AnomalousScaling
