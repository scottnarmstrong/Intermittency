module

public import SpontaneousStochasticity.Brown.Dirichlet
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import SpontaneousStochasticity.Resolvent.Killed.Stream

/-!
# Discounted contractions and their powers

The maximum principle gives a contraction in the essential supremum norm.
The power comparison uses the noncommutative telescoping identity.
-/

public section

namespace SpontaneousStochasticity.Brown

open DivergenceFormProcess.Form Homogenization MeasureTheory Resolvent
open ZeroTraceSobolev
open scoped ENNReal

variable {d : ℕ} {gamma : ℝ} {Q : Set (Vec d)}

section

variable [NeZero d]

private theorem existsUnique_brownianViscousResolvent
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) (nu : Set.Ioi (0 : ℝ)) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃! R : ScalarL2 (openCube z r) →L[ℝ] ScalarL2 (openCube z r),
      ∀ f, R f = toL2 (killedResolvent hg j z r nu.property hlam f) := by
  let hQ := killed_openCube_domain z r
  obtain ⟨_, hEll⟩ := killed_exists_viscous_ellipticity hQ nu.property
    (killed_anchoredStream_skew hg j) (killed_anchoredStream_continuous hg j).continuousOn
  refine ⟨killedResolventL2 hQ nu.property hlam hEll, ?_, ?_⟩
  · intro f
    change toL2 (killedResolventLinear hQ nu.property hlam hEll f) = _
    congr 1
    exact (killedResolvent_weak_iff hg j z r nu.property hlam f _).1
      ((killedResolventLinear_weak_iff hQ nu.property hlam hEll f _).2 rfl)
  · intro R hR
    ext f : 1
    rw [hR]
    change _ = toL2 (killedResolventLinear hQ nu.property hlam hEll f)
    congr 1
    exact ((killedResolvent_weak_iff hg j z r nu.property hlam f _).1
      ((killedResolventLinear_weak_iff hQ nu.property hlam hEll f _).2 rfl)).symm

/-- The viscous killed resolvent, acting linearly on scalar classes. -/
noncomputable def brownianViscousResolvent
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) (nu : Set.Ioi (0 : ℝ)) {lam : ℝ} (hlam : 0 ≤ lam) :
    ScalarL2 (openCube z r) →L[ℝ] ScalarL2 (openCube z r) :=
  Classical.choose (existsUnique_brownianViscousResolvent hg j z r nu hlam)

/-- The linear realization has the value component of the killed resolvent. -/
theorem brownianViscousResolvent_apply
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) (nu : Set.Ioi (0 : ℝ)) {lam : ℝ} (hlam : 0 ≤ lam)
    (f : ScalarL2 (openCube z r)) :
    brownianViscousResolvent hg j z r nu hlam f =
      toL2 (killedResolvent hg j z r nu.property hlam f) :=
  (Classical.choose_spec (existsUnique_brownianViscousResolvent hg j z r nu hlam)).1 f

end

theorem brownian_lpNorm_smul (c : ℝ) (u : ScalarL2 Q) :
    lpNorm ⇑(c • u) ∞ (volume.restrict Q) = |c| * lpNorm u ∞ (volume.restrict Q) := by
  simp only [← toReal_eLpNorm, eLpNorm_congr_ae (Lp.coeFn_smul c u),
    eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm, Real.norm_eq_abs]

theorem brownian_lpNorm_sub_le (u v : ScalarL2 Q) (hu : MemLp u ∞ (volume.restrict Q)) :
    lpNorm ⇑(u - v) ∞ (volume.restrict Q) ≤
      lpNorm u ∞ (volume.restrict Q) + lpNorm v ∞ (volume.restrict Q) := by
  simpa only [← toReal_eLpNorm, eLpNorm_congr_ae (Lp.coeFn_sub u v)] using
    (lpNorm_sub_le hu (g := (v : Vec d → ℝ)) (le_top : (1 : ℝ≥0∞) ≤ ∞))

theorem brownian_memLp_sub (u v : ScalarL2 Q)
    (hu : MemLp u ∞ (volume.restrict Q)) (hv : MemLp v ∞ (volume.restrict Q)) :
    MemLp ⇑(u - v) ∞ (volume.restrict Q) :=
  (hu.sub hv).ae_eq (Lp.coeFn_sub _ _).symm

private theorem discounted_contraction {lam : ℝ} (hlam : 0 < lam) (u f : ScalarL2 Q)
    (hu : MemLp u ∞ (volume.restrict Q))
    (h : (eLpNorm u ∞ (volume.restrict Q)).toReal ≤
      lam⁻¹ * (eLpNorm f ∞ (volume.restrict Q)).toReal) :
    MemLp ⇑(lam • u) ∞ (volume.restrict Q) ∧
      lpNorm ⇑(lam • u) ∞ (volume.restrict Q) ≤ lpNorm f ∞ (volume.restrict Q) := by
  refine ⟨(hu.const_smul lam).ae_eq (Lp.coeFn_smul _ _).symm, ?_⟩
  rw [brownian_lpNorm_smul, abs_of_pos hlam]
  calc
    _ ≤ lam * (lam⁻¹ * lpNorm f ∞ (volume.restrict Q)) :=
      mul_le_mul_of_nonneg_left (by simpa only [toReal_eLpNorm] using h) hlam.le
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]

variable [NeZero d]

/-- The normalized viscous resolvent contracts the essential supremum norm. -/
theorem brownianViscousResolvent_discounted_contract
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) (nu : Set.Ioi (0 : ℝ)) {lam : ℝ} (hlam : 0 < lam)
    (f : ScalarL2 (openCube z r)) (hf : MemLp f ∞ (volume.restrict (openCube z r))) :
    let A := lam • brownianViscousResolvent hg j z r nu hlam.le
    MemLp (A f) ∞ (volume.restrict (openCube z r)) ∧
      lpNorm (A f) ∞ (volume.restrict (openCube z r)) ≤
        lpNorm f ∞ (volume.restrict (openCube z r)) := by
  let hQ := killed_openCube_domain z r
  have hk := killed_anchoredStream_skew hg j
  obtain ⟨_, hEll⟩ := killed_exists_viscous_ellipticity hQ nu.property hk
    (killed_anchoredStream_continuous hg j).continuousOn
  have he := (killedResolvent_weak_iff hg j z r nu.property hlam.le f _).1
    ((killedResolventLinear_weak_iff hQ nu.property hlam.le hEll f _).2 rfl)
  have h := killedResolventL2_linf hQ nu.property hlam (Filter.Eventually.of_forall hk) hEll f hf
  change MemLp ⇑(lam • brownianViscousResolvent hg j z r nu hlam.le f) ∞
      (volume.restrict (openCube z r)) ∧
    lpNorm ⇑(lam • brownianViscousResolvent hg j z r nu hlam.le f) ∞
      (volume.restrict (openCube z r)) ≤ lpNorm f ∞ (volume.restrict (openCube z r))
  rw [brownianViscousResolvent_apply, ← he]
  exact discounted_contraction hlam _ _ h.1 h.2

/-- The normalized scalar Dirichlet resolvent contracts the essential supremum norm. -/
theorem brownianDirichlet_discounted_contract (z : Vec d) (r : ℝ) (sigma : Set.Ioi (0 : ℝ))
    {lam : ℝ} (hlam : 0 < lam) (f : ScalarL2 (openCube z r))
    (hf : MemLp f ∞ (volume.restrict (openCube z r))) :
    let B := lam • (toL2.comp (brownianDirichlet z r sigma hlam.le))
    MemLp (B f) ∞ (volume.restrict (openCube z r)) ∧
      lpNorm (B f) ∞ (volume.restrict (openCube z r)) ≤
        lpNorm f ∞ (volume.restrict (openCube z r)) := by
  let hQ := killed_openCube_domain z r
  have hEll : IsEllipticFieldOn sigma.1 sigma.1 (openCube z r)
      (fun _ => sigma.1 • (1 : Mat d) + 0) := by
    simpa only [add_zero] using brownianScalar_elliptic hQ.isOpen.measurableSet sigma.property
  have hs : ∀ᵐ _ ∂volume.restrict (openCube z r), matTranspose (0 : Mat d) = -0 := by
    simp [matTranspose]
  have h := killedResolventL2_linf hQ sigma.property hlam (k := fun _ => 0) hs hEll f hf
  apply discounted_contraction hlam _ _
  · simpa only [killedResolventL2, ContinuousLinearMap.comp_apply, brownianDirichlet, add_zero]
      using! h.1
  · simpa only [killedResolventL2, ContinuousLinearMap.comp_apply, brownianDirichlet, add_zero]
      using! h.2

/-- The noncommutative telescope for two resolvent factors. -/
theorem brownian_pow_sub_pow {R : Type*} [Ring R] (A B : R) (k : ℕ) :
    A ^ k - B ^ k =
      ∑ j ∈ Finset.range k, A ^ (k - 1 - j) * (A - B) * B ^ j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hsum : (∑ j ∈ Finset.range k, A ^ (k + 1 - 1 - j) * (A - B) * B ^ j) =
        A * (A ^ k - B ^ k) := by
      rw [ih, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hjk := Finset.mem_range.mp hj
      have he : k + 1 - 1 - j = (k - 1 - j) + 1 := by omega
      rw [he, pow_succ', mul_assoc A, mul_assoc A]
    rw [hsum, show k + 1 - 1 - k = 0 by omega, pow_zero, one_mul, pow_succ', pow_succ']
    noncomm_ring

omit [NeZero d] in
/-- Two contractions with a one-factor error `δ` differ after `k` steps by
at most `k δ` in the essential supremum norm. The recurrence groups the
telescoping terms by their outermost factor. -/
theorem brownian_contracting_powers
    (A B : ScalarL2 Q →L[ℝ] ScalarL2 Q) {delta : ℝ} (hdelta : 0 ≤ delta)
    (hA : ∀ f : ScalarL2 Q, MemLp f ∞ (volume.restrict Q) →
      MemLp (A f) ∞ (volume.restrict Q) ∧
        lpNorm (A f) ∞ (volume.restrict Q) ≤ lpNorm f ∞ (volume.restrict Q))
    (hB : ∀ f : ScalarL2 Q, MemLp f ∞ (volume.restrict Q) →
      MemLp (B f) ∞ (volume.restrict Q) ∧
        lpNorm (B f) ∞ (volume.restrict Q) ≤ lpNorm f ∞ (volume.restrict Q))
    (hAB : ∀ f : ScalarL2 Q, MemLp f ∞ (volume.restrict Q) →
      lpNorm ⇑(A f - B f) ∞ (volume.restrict Q) ≤ delta * lpNorm f ∞ (volume.restrict Q))
    (f : ScalarL2 Q) (hf : MemLp f ∞ (volume.restrict Q)) (k : ℕ) :
    lpNorm ⇑((A ^ k) f - (B ^ k) f) ∞ (volume.restrict Q) ≤
      k * delta * lpNorm f ∞ (volume.restrict Q) := by
  let mu := volume.restrict Q
  have hnorm (T : ScalarL2 Q →L[ℝ] ScalarL2 Q)
      (hT : ∀ g : ScalarL2 Q, MemLp g ∞ mu →
        MemLp (T g) ∞ mu ∧ lpNorm (T g) ∞ mu ≤ lpNorm g ∞ mu) (n : ℕ) :
      MemLp ((T ^ n) f) ∞ mu ∧ lpNorm ((T ^ n) f) ∞ mu ≤ lpNorm f ∞ mu := by
    induction n with
    | zero => exact ⟨hf, le_rfl⟩
    | succ n ih =>
      rw [pow_succ']
      change MemLp (T ((T ^ n) f)) ∞ mu ∧ lpNorm (T ((T ^ n) f)) ∞ mu ≤ lpNorm f ∞ mu
      exact ⟨(hT _ ih.1).1, (hT _ ih.1).2.trans ih.2⟩
  induction k with
  | zero =>
    change lpNorm ⇑(f - f) ∞ mu ≤ _
    have he : eLpNorm ⇑(0 : ScalarL2 Q) ∞ mu = eLpNorm (0 : Vec d → ℝ) ∞ mu :=
      eLpNorm_congr_ae (Lp.coeFn_zero _ _ _)
    simp only [sub_self, ← toReal_eLpNorm, he, eLpNorm_zero, ENNReal.toReal_zero,
      Nat.cast_zero, zero_mul, le_refl]
  | succ k ih =>
    let u := (A ^ k) f
    let v := (B ^ k) f
    have hu := (hnorm A hA k).1
    have hv := hnorm B hB k
    have huv := brownian_memLp_sub u v hu hv.1
    rw [pow_succ', pow_succ']
    change lpNorm ⇑(A u - B v) ∞ mu ≤ _
    have decomp : A u - B v = A (u - v) + (A v - B v) := by rw [map_sub]; abel
    rw [decomp]
    calc
      _ ≤ lpNorm (A (u - v)) ∞ mu + lpNorm ⇑(A v - B v) ∞ mu := by
        have he : eLpNorm ⇑(A (u - v) + (A v - B v)) ∞ mu =
            eLpNorm ((⇑(A (u - v)) : Vec d → ℝ) + ⇑(A v - B v)) ∞ mu :=
          eLpNorm_congr_ae (Lp.coeFn_add _ _)
        rw [← toReal_eLpNorm, he, toReal_eLpNorm]
        exact lpNorm_add_le (hA _ huv).1
          (g := (⇑(A v - B v) : Vec d → ℝ)) (le_top : (1 : ℝ≥0∞) ≤ ∞)
      _ ≤ lpNorm ⇑(u - v) ∞ mu + delta * lpNorm v ∞ mu := add_le_add (hA _ huv).2 (hAB v hv.1)
      _ ≤ k * delta * lpNorm f ∞ mu + delta * lpNorm f ∞ mu :=
        add_le_add ih (mul_le_mul_of_nonneg_left hv.2 hdelta)
      _ = _ := by push_cast; ring

end SpontaneousStochasticity.Brown
