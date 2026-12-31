module

public import AnomalousScaling.FirstOrder.Defs.Lattice
public import AnomalousScaling.FirstOrder.OneShellA.Pathwise
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import AnomalousScaling.Block.Block.Factors
import AnomalousScaling.Block.Block.Matrix
import AnomalousScaling.FirstOrder.Defs.Input
import AnomalousScaling.FirstOrder.Moments.Error
import AnomalousScaling.FirstOrder.Moments.Moments
import AnomalousScaling.Fresh.Fresh.OneShellAverage
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Root.Defs.Shell
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# The moments of one shell

The probabilistic inputs of the proof of Proposition `p.oneshell`(a): the moments of the errors
of the fields `a_{L''}` (also with one shell negated), the moment of `ς` and the probability of
the complement of the good event of a finite family (`sections/13-first-order.tex:183-189`),
the size of a shell near `□_m`, and the moment of `T_z`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Homogenization.Book.Ch02 (matrixOperatorNorm matrixOperatorNorm_nonneg)
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling.FirstOrder

variable {d : ℕ} [NeZero d]

private theorem osa_eLpNorm_natCast {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ) {r : ℕ} (hr : r ≠ 0) :
    eLpNorm X r μ = (∫⁻ ω, ‖X ω‖ₑ ^ r ∂μ) ^ (1 / (r : ℝ)) := by
  rw [eLpNorm_eq_eLpNorm' (Nat.cast_ne_zero.2 hr) (ENNReal.natCast_ne_top r) hX,
    ENNReal.toReal_natCast, eLpNorm'_eq_lintegral_enorm]
  simp only [ENNReal.rpow_natCast]

/-- The error of `a_{L''}` on a cube is a measurable function of the sample. -/
theorem osa_measurable_foError (M : ABKModel d) (L'' : ℤ) (x : Vec d) (l : ℤ) {t σ : ℝ}
    (ht : 0 < t) (hσ : 0 < σ) :
    Measurable fun ω ↦ foError t σ x l (coeffField M.nu L'' ω).toFun :=
  measurable_foError M.nu_pos
    (fun ω i j ↦ (continuous_coeffField M.nu L'' ω).matrix_elem i j)
    (fun ω y i j ↦ coeffField_add_swap M.nu L'' ω y i j)
    (fun y i j ↦ (measurable_apply_entry y i j).comp (measurable_coeffField M.nu L''))
    (fun ω ↦ coeffField_isUniformlyElliptic M.nu_pos L'' ω
      (compare_cube_domain x l).1.isBoundedDomain.isBounded) ht hσ

/-- `l.fo.moments` for the field `a_{L''}` itself. -/
theorem osa_error_moments (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ Chom₀ : ℝ, 8 ≤ Chom₀ ∧ ∀ Chom : ℝ, Chom₀ ≤ Chom →
      ∀ κ : ℝ, 2 / 3 < κ → κ < 1 → ∀ (Nstar : ℕ) (s : ℝ), 0 < s →
      s ≤ 1 / 4 → ∃ C c γ₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < γ₀ ∧
        ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
          γ ≤ γ₀ → ∀ h : ℕ, (h : ℤ) = AnomalousScaling.blockLength κ γ → ∀ q : ℝ, 1 ≤ q → q ≤ c / γ →
            ∀ (L' L'' l : ℤ) (x : Vec d), |l - L'| ≤ Nstar * h → |L'' - L'| ≤ Nstar * h →
              eLpNorm (fun ω ↦ foError (s / 8) (sigmaBar M L') x l
                    (coeffField M.nu L'' ω).toFun) (ENNReal.ofReal q) M.P.toMeasure ≤
                  ENNReal.ofReal (C * Real.sqrt (q * γ)) ∧
                (L'' < l →
                  eLpNorm (fun ω ↦ foError (1 / 16) (sigmaBar M L') x l
                      (coeffField M.nu L'' ω).toFun) (ENNReal.ofReal q) M.P.toMeasure ≤
                    ENNReal.ofReal
                      (C * Real.sqrt ((q + ((l : ℝ) - L'')) * γ) *
                          ((1 + ((l : ℝ) - L'')) ^ (1 / 2 : ℝ) *
                              (3 : ℝ) ^ (-(2 * Chom * Real.log 3)⁻¹ * ((l : ℝ) - L'')) +
                            Real.sqrt γ) +
                        C * γ * (h : ℝ) ^ 2)) := by
  obtain ⟨Chom₀, hChom₀, H⟩ := fo_moments d cstar hcstar
  refine ⟨Chom₀, hChom₀, fun Chom hChom κ hκ hκ1 Nstar s hs hs4 ↦ ?_⟩
  obtain ⟨C, c, γ₀, hC, hc, hγ₀, H'⟩ := H Chom hChom κ hκ hκ1 Nstar s hs hs4
  refine ⟨C, c, γ₀, hC, hc, hγ₀, fun γ M hM hrot hγ h hh q hq hqc L' L'' l x hl hL ↦ ?_⟩
  have : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have : CompactSpace (closure (cube x l)) := isCompact_iff_compactSpace.1
    (compare_cube_domain x l).1.isBoundedDomain.isBounded.isCompact_closure
  set aQ : (ℤ → ShellField d) → C(closure (cube x l), Mat d) := fun ω ↦
    ⟨fun y ↦ (coeffField M.nu L'' ω).toFun y,
      (continuous_coeffField M.nu L'' ω).comp continuous_subtype_val⟩ with haQ
  have hm : Measurable aQ := ContinuousMap.measurable_iff_eval.2 fun y ↦
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
      (measurable_apply_entry y.1 i j).comp (measurable_coeffField M.nu L'')
  exact H' γ M hM hrot hγ h hh q hq hqc L' L'' l x hl hL M.P.toMeasure
    (fun ω ↦ (coeffField M.nu L'' ω).toFun) aQ aQ (fun _ _ ↦ rfl)
    ⟨hm.aemeasurable, hm.aemeasurable, rfl⟩ (Filter.Eventually.of_forall fun _ _ ↦ rfl)

/-- **`ς` and the bad event** of a finite family whose errors have the moment `B` of order
`8h`: `‖ς‖_8 ≤ (m - L' + 1) K B` and `P(bad) ≤ (m - L' + 1) K^{8h} (B/δ)^{8h}`, with
`K = |ι| 3^{(d+1)(j+3)}`. -/
theorem osa_family {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ι : Type*} [Fintype ι] [Nonempty ι] {s σ δ B : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    {L' m : ℤ} {j h : ℕ} (hh : 1 ≤ h) (hm : m - L' = (j + 1) * h) (x : ι → Vec d)
    (mV : ι → ℤ) (hmV : ∀ p, L' ≤ mV p ∧ mV p ≤ m) (η : Ω → ι → CoeffField d)
    (hmeas : ∀ p y l, Measurable fun ω ↦ foError (s / 8) σ y l (η ω p))
    (hB : ∀ p y l, IsFoLatticeCube L' (x p) (mV p) y l →
      eLpNorm (fun ω ↦ foError (s / 8) σ y l (η ω p)) (ENNReal.ofReal (8 * h)) μ ≤
        ENNReal.ofReal B) :
    Measurable (fun ω ↦ foSigma s σ L' m x mV (η ω)) ∧
      eLpNorm (fun ω ↦ foSigma s σ L' m x mV (η ω)) 8 μ ≤
        ((j + 1) * h + 1 : ℕ) *
          (((Fintype.card ι * 3 ^ ((d + 1) * (j + 3)) : ℕ) : ℝ≥0∞) * ENNReal.ofReal B) ∧
      μ {ω | ¬IsFoGood s σ L' δ x mV (η ω)} ≤
        ((j + 1) * h + 1 : ℕ) *
          (((Fintype.card ι * 3 ^ ((d + 1) * (j + 3)) : ℕ) : ℝ≥0∞) ^ (8 * h) *
            (ENNReal.ofReal B / ENNReal.ofReal δ) ^ (8 * h)) := by
  classical
  have h8 : 0 < s / 8 := by linarith only [hs]
  set K : ℕ := Fintype.card ι * 3 ^ ((d + 1) * (j + 3)) with hK
  set r : ℕ := 8 * h with hr
  have hr0 : r ≠ 0 := by omega
  have hrr : ENNReal.ofReal (8 * h) = (r : ℝ≥0∞) := by
    rw [hr, ← ENNReal.ofReal_natCast]
    push_cast
    rfl
  have hr0' : (r : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hr0
  -- the lattice cubes of one scale
  have hfin : ∀ l, {q : ι × Vec d | IsFoLatticeCube L' (x q.1) (mV q.1) q.2 l}.Finite :=
    fun l ↦ (Set.finite_univ.prod (Set.finite_iUnion fun p ↦
      (finite_ncard_foLatticeCube L' (x p) (mV p)).1.image Prod.fst)).subset fun q hq ↦
        ⟨Set.mem_univ _, Set.mem_iUnion.2 ⟨q.1, (q.2, l), hq, rfl⟩⟩
  set T : ℤ → Finset (ι × Vec d) := fun l ↦ (hfin l).toFinset with hT
  have hmemT : ∀ l q, q ∈ T l ↔ IsFoLatticeCube L' (x q.1) (mV q.1) q.2 l := fun l q ↦
    (hfin l).mem_toFinset
  have hcard : ∀ l, (T l).card ≤ K ^ r := by
    intro l
    have hfib : ∀ p : ι, {y : Vec d | IsFoLatticeCube L' (x p) (mV p) y l}.ncard ≤
        3 ^ ((d + 1) * ((j + 3) * h)) := fun p ↦ by
      have h1 := finite_ncard_foLatticeCube (d := d) L' (x p) (mV p)
      have h2 : {y : Vec d | IsFoLatticeCube L' (x p) (mV p) y l}.ncard ≤
          {q : Vec d × ℤ | IsFoLatticeCube L' (x p) (mV p) q.1 q.2}.ncard :=
        Set.ncard_le_ncard_of_injOn (fun y ↦ (y, l)) (fun y hy ↦ hy)
          (fun a _ b _ hab ↦ (Prod.mk.inj hab).1) h1.1
      refine h2.trans (h1.2.trans (Nat.pow_le_pow_right (by norm_num)
        (Nat.mul_le_mul_left _ ?_)))
      have h3 := (hmV p).2
      have h4 : (j + 3) * h = (j + 1) * h + 2 * h := by ring
      have h5 : (((j + 1) * h : ℕ) : ℤ) = m - L' := by
        rw [hm]
        push_cast
        rfl
      omega
    have hsub : T l ⊆ Finset.univ.biUnion fun p : ι ↦
        (((finite_ncard_foLatticeCube (d := d) L' (x p) (mV p)).1.image Prod.fst).toFinset.filter
          fun y ↦ IsFoLatticeCube L' (x p) (mV p) y l).image (Prod.mk p) := by
      intro q hq
      rw [hmemT] at hq
      refine Finset.mem_biUnion.2 ⟨q.1, Finset.mem_univ _, Finset.mem_image.2
        ⟨q.2, Finset.mem_filter.2 ⟨?_, hq⟩, rfl⟩⟩
      exact (Set.Finite.mem_toFinset _).2 ⟨(q.2, l), hq, rfl⟩
    refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le_card_mul _ _
      (3 ^ ((d + 1) * ((j + 3) * h))) fun p _ ↦ ?_).trans ?_)
    · refine Finset.card_image_le.trans (le_trans (le_of_eq ?_) (hfib p))
      rw [← Set.ncard_coe_finset]
      refine congrArg _ (Set.ext fun y ↦ ?_)
      rw [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨fun hy ↦ hy.2, fun hy ↦ ⟨⟨(y, l), hy, rfl⟩, hy⟩⟩
    rw [Finset.card_univ, hK, mul_pow, ← pow_mul]
    refine Nat.mul_le_mul (Nat.le_self_pow hr0 _) (Nat.pow_le_pow_right (by norm_num) ?_)
    rw [hr]
    have h1 : (d + 1) * ((j + 3) * h) ≤ (d + 1) * (j + 3) * (8 * h) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    exact h1
  -- the largest error of one scale
  have hmax : ∀ l, Measurable fun ω ↦ foScaleMax s σ L' x mV (η ω) l := fun l ↦ by
    have : Finite {p : ι × Vec d // IsFoLatticeCube L' (x p.1) (mV p.1) p.2 l} :=
      (hfin l).to_subtype
    exact Measurable.iSup fun q ↦ hmeas q.1.1 q.1.2 l
  have hpow : ∀ p y l, IsFoLatticeCube L' (x p) (mV p) y l →
      ∫⁻ ω, ‖foError (s / 8) σ y l (η ω p)‖ₑ ^ r ∂μ ≤ ENNReal.ofReal B ^ r := by
    intro p y l hq
    have h := hB p y l hq
    rw [hrr, osa_eLpNorm_natCast (hmeas p y l).aestronglyMeasurable hr0, one_div] at h
    have h' := ENNReal.rpow_le_rpow (z := (r : ℝ)) h (Nat.cast_nonneg r)
    rwa [ENNReal.rpow_inv_rpow (Nat.cast_ne_zero.2 hr0), ENNReal.rpow_natCast] at h'
  have hscale : ∀ l, eLpNorm (fun ω ↦ foScaleMax s σ L' x mV (η ω) l) 8 μ ≤
      (K : ℝ≥0∞) * ENNReal.ofReal B := by
    intro l
    refine (eLpNorm_le_eLpNorm_of_exponent_le (q := (r : ℝ≥0∞)) (by
      exact_mod_cast (show 8 ≤ r by omega))).trans ?_
    have hpt : ∀ ω, ‖foScaleMax s σ L' x mV (η ω) l‖ₑ ^ r ≤
        ∑ q ∈ T l, ‖foError (s / 8) σ q.2 l (η ω q.1)‖ₑ ^ r := fun ω ↦ by
      have : Finite {p : ι × Vec d // IsFoLatticeCube L' (x p.1) (mV p.1) p.2 l} :=
        (hfin l).to_subtype
      rcases isEmpty_or_nonempty
        {p : ι × Vec d // IsFoLatticeCube L' (x p.1) (mV p.1) p.2 l} with he | he
      · rw [foScaleMax, Real.iSup_of_isEmpty, enorm_zero, zero_pow hr0]
        exact zero_le
      obtain ⟨q, hq⟩ := exists_eq_ciSup_of_finite (f := fun q :
        {p : ι × Vec d // IsFoLatticeCube L' (x p.1) (mV p.1) p.2 l} ↦
          foError (s / 8) σ q.1.2 l (η ω q.1.1))
      unfold foScaleMax
      rw [← hq]
      exact Finset.single_le_sum (f := fun q : ι × Vec d ↦
        ‖foError (s / 8) σ q.2 l (η ω q.1)‖ₑ ^ r) (fun _ _ ↦ zero_le)
        ((hmemT l q.1).2 q.2)
    have hsum : ∫⁻ ω, ‖foScaleMax s σ L' x mV (η ω) l‖ₑ ^ r ∂μ ≤
        ((K : ℝ≥0∞) * ENNReal.ofReal B) ^ r := by
      refine (lintegral_mono hpt).trans ?_
      rw [lintegral_finsetSum _ fun q _ ↦ ((hmeas q.1 q.2 l).enorm.pow_const r)]
      refine (Finset.sum_le_card_nsmul _ _ _ fun q hq ↦
        hpow q.1 q.2 l ((hmemT l q).1 hq)).trans ?_
      rw [nsmul_eq_mul, mul_pow]
      refine mul_le_mul' ?_ le_rfl
      refine (Nat.cast_le.2 (hcard l)).trans ?_
      rw [Nat.cast_pow]
    rw [osa_eLpNorm_natCast (hmax l).aestronglyMeasurable hr0, one_div]
    refine (ENNReal.rpow_le_rpow hsum (by positivity)).trans_eq ?_
    rw [← ENNReal.rpow_natCast, ENNReal.rpow_rpow_inv (Nat.cast_ne_zero.2 hr0)]
  have hIcc : (Finset.Icc L' m).card = (j + 1) * h + 1 := by
    have h5 : (((j + 1) * h : ℕ) : ℤ) = m - L' := by
      rw [hm]
      push_cast
      rfl
    rw [Int.card_Icc]
    omega
  refine ⟨Finset.measurable_fun_sum _ fun l _ ↦ hmax l, ?_, ?_⟩
  · have he : (fun ω ↦ foSigma s σ L' m x mV (η ω)) =
        ∑ l ∈ Finset.Icc L' m, fun ω ↦ foScaleMax s σ L' x mV (η ω) l := by
      funext ω
      rw [Finset.sum_apply]
      rfl
    rw [he]
    refine (eLpNorm_sum_le (by norm_num)).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun l _ ↦ hscale l).trans_eq ?_
    rw [nsmul_eq_mul, hIcc]
  · have hsub : {ω | ¬IsFoGood s σ L' δ x mV (η ω)} ⊆
        ⋃ l ∈ Finset.Icc L' m, ⋃ q ∈ T l,
          {ω | ENNReal.ofReal δ ≤ ‖foError (s / 8) σ q.2 l (η ω q.1)‖ₑ} := by
      intro ω hω
      simp only [IsFoGood, Set.mem_ofPred_eq, not_forall, not_le] at hω
      obtain ⟨p, y, l, hq, hlt⟩ := hω
      refine Set.mem_iUnion₂.2 ⟨l, Finset.mem_Icc.2 ⟨hq.1, hq.2.1.trans (hmV p).2⟩,
        Set.mem_iUnion₂.2 ⟨(p, y), (hmemT l (p, y)).2 hq, ?_⟩⟩
      change ENNReal.ofReal δ ≤ ‖foError (s / 8) σ y l (η ω p)‖ₑ
      rw [Real.enorm_of_nonneg (foError_nonneg h8 ..)]
      exact ENNReal.ofReal_le_ofReal hlt.le
    have hδ0 : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.2 hδ).ne'
    have hone : ∀ l, ∀ q ∈ T l,
        μ {ω | ENNReal.ofReal δ ≤ ‖foError (s / 8) σ q.2 l (η ω q.1)‖ₑ} ≤
          (ENNReal.ofReal B / ENNReal.ofReal δ) ^ r := by
      intro l q hq
      have h := mul_meas_ge_le_pow_eLpNorm' μ (p := (r : ℝ≥0∞)) hr0' (ENNReal.natCast_ne_top r)
        (f := fun ω ↦ foError (s / 8) σ q.2 l (η ω q.1)) (ENNReal.ofReal δ)
      rw [ENNReal.toReal_natCast, ENNReal.rpow_natCast, ENNReal.rpow_natCast] at h
      have h' := h.trans (pow_le_pow_left' (hrr ▸ hB q.1 q.2 l ((hmemT l q).1 hq)) r)
      rw [ENNReal.div_eq_inv_mul, mul_pow, ← ENNReal.inv_pow, ← ENNReal.div_eq_inv_mul]
      exact (ENNReal.le_div_iff_mul_le (Or.inl (pow_ne_zero _ hδ0))
        (Or.inl (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))).2 (by rwa [mul_comm])
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ ((K : ℝ≥0∞) ^ r *
      (ENNReal.ofReal B / ENNReal.ofReal δ) ^ r) fun l _ ↦ ?_).trans_eq ?_
    · refine (measure_biUnion_finset_le _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ _ (hone l)).trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul' ?_ le_rfl
      refine (Nat.cast_le.2 (hcard l)).trans ?_
      rw [Nat.cast_pow]
    · rw [nsmul_eq_mul, hIcc]

/-- The size of the shell `k ≤ m` near `□_m` has moments of order `√h` when `m - k ≤ N h`. -/
theorem osa_size_moment (d N : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (n m k : ℤ) (h : ℕ), 1 ≤ h → k ≤ m → m - k ≤ N * h →
      eLpNorm (fun ω : ℤ → ShellField d ↦ Root.shellSize M.gamma k
          (foNbhd k (cube (latticePt n (0 : Fin d → ℤ)) m)) (ω k)) 8 M.P.toMeasure ≤
        ENNReal.ofReal (C * Real.sqrt h) := by
  obtain ⟨C, hC, H⟩ := Root.eLpNorm_shellSize_le
  set A : ℝ := (d : ℝ) * (N + 2) * Real.log 3 + 1 with hA
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hA0 : 0 ≤ A := by positivity
  refine ⟨C * (3 + Real.sqrt A), mul_pos (zero_lt_one.trans_le hC) (by positivity),
    fun M n m k h hh hkm hmk ↦ ?_⟩
  set e : ℕ := (m + 2 - k).toNat with he
  have hek : (e : ℤ) = m + 2 - k := Int.toNat_of_nonneg (by omega)
  set P : ℕ := 3 ^ e with hP
  have hPR : (P : ℝ) * (3 : ℝ) ^ k = 3 ^ (m + 2) := by
    rw [hP, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (three_ne_zero' ℝ), hek,
      sub_add_cancel]
  have h3k : (0 : ℝ) < 3 ^ k := zpow_pos three_pos _
  set c : (Fin d → Fin P) → Vec d := fun w i ↦ -(3 : ℝ) ^ (m + 2) / 2 +
    ((w i : ℕ) + 1 / 2) * 3 ^ k with hc
  have hcover : foNbhd k (cube (latticePt n (0 : Fin d → ℤ)) m) ⊆
      ⋃ w, closure (cube (c w) k) := by
    have h0 : latticePt n (0 : Fin d → ℤ) = 0 := by
      funext i
      simp [latticePt]
    rintro y ⟨a, ha, b, hb, rfl⟩
    rw [h0, mem_cube_iff_norm_sub_lt, sub_zero] at ha
    have hP0 : 0 < P := by positivity
    have hy : ∀ i, |a i + b i| ≤ (3 : ℝ) ^ (m + 2) / 2 := fun i ↦ by
      have h1 : |a i| ≤ (3 : ℝ) ^ m / 2 :=
        ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm a i)).trans ha.le
      have h2 : |b i| ≤ (3 : ℝ) ^ (k + 1) := by
        obtain ⟨h3, h4⟩ := hb i (Set.mem_univ i)
        exact abs_le.2 ⟨h3.le, h4.le⟩
      have h3 : (3 : ℝ) ^ (k + 1) ≤ 3 * 3 ^ m := by
        rw [zpow_add_one₀ (three_ne_zero' ℝ), mul_comm]
        exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) hkm) (by norm_num)
      have h4 : (3 : ℝ) ^ (m + 2) = 9 * 3 ^ m := by
        rw [zpow_add₀ (three_ne_zero' ℝ), mul_comm]
        norm_num
      have h5 : (0 : ℝ) < 3 ^ m := zpow_pos three_pos _
      linarith only [abs_add_le (a i) (b i), h1, h2, h3, h4, h5]
    have hw : ∀ i, ∃ w : Fin P, |a i + b i - (-(3 : ℝ) ^ (m + 2) / 2 +
        ((w : ℕ) + 1 / 2) * 3 ^ k)| ≤ (3 : ℝ) ^ k / 2 := by
      intro i
      set t : ℝ := (a i + b i + 3 ^ (m + 2) / 2) / 3 ^ k with ht
      have ht0 : 0 ≤ t := div_nonneg (by linarith only [(abs_le.1 (hy i)).1]) h3k.le
      have htP : t ≤ P := by
        rw [ht, div_le_iff₀ h3k, hPR]
        linarith only [(abs_le.1 (hy i)).2]
      have hat : a i + b i = t * 3 ^ k - 3 ^ (m + 2) / 2 := by
        rw [ht, div_mul_cancel₀ _ h3k.ne', add_sub_cancel_right]
      have key : ∀ w : ℕ, (w : ℝ) ≤ t → t ≤ w + 1 → |a i + b i - (-(3 : ℝ) ^ (m + 2) / 2 +
          ((w : ℝ) + 1 / 2) * 3 ^ k)| ≤ (3 : ℝ) ^ k / 2 := by
        intro w h1 h2
        have h : a i + b i - (-(3 : ℝ) ^ (m + 2) / 2 + ((w : ℝ) + 1 / 2) * 3 ^ k) =
            (t - w - 1 / 2) * 3 ^ k := by
          rw [hat]
          ring
        rw [h, abs_mul, abs_of_pos h3k]
        have h' : |t - w - 1 / 2| ≤ 1 / 2 :=
          abs_le.2 ⟨by linarith only [h1], by linarith only [h2]⟩
        exact (mul_le_mul_of_nonneg_right h' h3k.le).trans_eq (by ring)
      by_cases hlt : ⌊t⌋₊ < P
      · exact ⟨⟨⌊t⌋₊, hlt⟩, key _ (Nat.floor_le ht0) (Nat.lt_floor_add_one t).le⟩
      · have h1 : (P : ℝ) ≤ t := (Nat.cast_le.2 (not_lt.1 hlt)).trans (Nat.floor_le ht0)
        have h2 : ((P - 1 : ℕ) : ℝ) = P - 1 := by
          rw [Nat.cast_sub hP0, Nat.cast_one]
        refine ⟨⟨P - 1, by omega⟩, key _ ?_ ?_⟩
        · rw [h2]
          linarith only [h1]
        · rw [h2]
          linarith only [htP]
    choose w hw using hw
    refine Set.mem_iUnion.2 ⟨w, ?_⟩
    have hball : cube (c w) k = Metric.ball (c w) (3 ^ k / 2) := by
      ext p
      rw [mem_cube_iff_norm_sub_lt, mem_ball_iff_norm]
    rw [hball, closure_ball _ (by positivity), mem_closedBall_iff_norm,
      pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [Real.norm_eq_abs]
    exact hw i
  set Nc := Fintype.card (Fin d → Fin P) with hNc
  have hcover' : foNbhd k (cube (latticePt n (0 : Fin d → ℤ)) m) ⊆
      ⋃ q : Fin Nc, closure (cube (c ((Fintype.equivFin _).symm q)) k) := by
    refine hcover.trans (Set.iUnion_subset fun w ↦ ?_)
    refine Set.subset_iUnion_of_subset (Fintype.equivFin _ w) ?_
    rw [Equiv.symm_apply_apply]
  have hH := H d M k _ Nc _ hcover' 8 (by norm_num)
  rw [ENNReal.ofReal_ofNat] at hH
  refine hH.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hC)
  have hhr : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hsh : 1 ≤ Real.sqrt h := Real.one_le_sqrt.2 hhr
  have hlogN : Real.log (1 + Nc) ≤ A * h := by
    have hNc' : Nc = 3 ^ (e * d) := by
      rw [hNc, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hP, ← pow_mul]
    have h1 : (1 : ℝ) ≤ Nc := by
      rw [hNc']
      exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
    have h2 : Real.log (1 + Nc) ≤ Real.log 2 + Real.log Nc := by
      rw [← Real.log_mul two_ne_zero (by positivity)]
      exact Real.log_le_log (by positivity) (by linarith only [h1])
    have h3 : Real.log Nc = (e * d : ℕ) * Real.log 3 := by
      rw [hNc', Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
    have h4 : (e : ℝ) ≤ (N + 2) * h := by
      have h5 : (e : ℤ) ≤ (N + 2) * h := by
        rw [hek, add_mul]
        omega
      exact_mod_cast h5
    have h6 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith only [this]
    have h7 : (e * d : ℕ) * Real.log 3 ≤ (d : ℝ) * (N + 2) * Real.log 3 * h := by
      have := mul_le_mul_of_nonneg_right h4 (mul_nonneg (Nat.cast_nonneg d) hlog3)
      push_cast
      linear_combination this
    rw [hA, add_mul, one_mul]
    linarith only [h2, h3, h6, h7, hhr]
  have h8 : Real.sqrt 8 ≤ 3 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h9 : Real.sqrt (Real.log (1 + Nc)) ≤ Real.sqrt A * Real.sqrt h := by
    rw [← Real.sqrt_mul hA0]
    exact Real.sqrt_le_sqrt hlogN
  rw [add_mul]
  exact add_le_add (h8.trans (le_mul_of_one_le_right (by norm_num) hsh)) h9

/-- A Gaussian tail of width `b` gives an eighth moment at most `2b`. -/
private theorem osa_eLpNorm_of_exp_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ) {b : ℝ} (hb : 0 < b)
    (h : ∫⁻ ω, ENNReal.ofReal (Real.exp (‖X ω‖ ^ 2 / b ^ 2)) ∂μ ≤ 2) :
    eLpNorm X 8 μ ≤ ENNReal.ofReal (2 * b) := by
  have hpt : ∀ ω, ‖X ω‖ₑ ^ 8 ≤
      ENNReal.ofReal (24 * b ^ 8) * ENNReal.ofReal (Real.exp (‖X ω‖ ^ 2 / b ^ 2)) := fun ω ↦ by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := Real.pow_div_factorial_le_exp (‖X ω‖ ^ 2 / b ^ 2) (by positivity) 4
    rw [show ((Nat.factorial 4 : ℕ) : ℝ) = 24 by norm_num [Nat.factorial], div_pow,
      div_div, div_le_iff₀ (by positivity), ← pow_mul, ← pow_mul] at h
    exact h.trans_eq (by ring)
  have h8 : eLpNorm X 8 μ = (∫⁻ ω, ‖X ω‖ₑ ^ 8 ∂μ) ^ (1 / 8 : ℝ) := by
    have h := osa_eLpNorm_natCast (μ := μ) hX (r := 8) (by norm_num)
    rwa [Nat.cast_ofNat, Nat.cast_ofNat] at h
  have hint : ∫⁻ ω, ‖X ω‖ₑ ^ 8 ∂μ ≤ ENNReal.ofReal (2 * b) ^ 8 := by
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul' le_rfl h).trans ?_
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_pow (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hb8 : 0 ≤ b ^ 8 := by positivity
    rw [mul_pow]
    linear_combination 208 * hb8
  rw [h8]
  refine (ENNReal.rpow_le_rpow hint (by norm_num)).trans_eq ?_
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- `‖ |T_z| ‖_8 ≤ C h √γ` for the part of `T_z` of the shells in `(L, k]`, `k ≤ m`. -/
theorem osa_T_moment (d : ℕ) [NeZero d] {cstar κ : ℝ} (hc : 0 < cstar) (hκ : 2 / 3 < κ)
    (hκ1 : κ < 1) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar →
      γ ≤ γ₀ → ∀ h : ℕ, (h : ℤ) = AnomalousScaling.blockLength κ γ →
      ∀ (n L' L m : ℤ), m - L = h → n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m →
        ∀ (i : pairIndex d n L' L m) (k : ℤ), k ≤ m →
        eLpNorm (fun ω ↦ matrixOperatorNorm (osaT M i k ω)) 8 M.P.toMeasure ≤
          ENNReal.ofReal (C * h * Real.sqrt γ) := by
  obtain ⟨Ca, hCa, Ha⟩ := Fresh.exists_psi2Norm_oneShellAverage_le d
  obtain ⟨Ci, γ₀, hCi, hγ₀, Hi⟩ := fo_input d hc hκ hκ1 1
  refine ⟨2 * Ca * Ci, γ₀, by positivity, hγ₀, ?_⟩
  intro γ M hM hγ h hh n L' L m hmL hs i k hk
  have hMγ : M.gamma = γ := hM.1
  have hγpos : 0 < γ := hMγ ▸ M.shellPrefix.gamma_pos
  have hD := osa_inner hs i
  set g := (m - L).toNat with hg
  have hmg : m - (g : ℤ) = L := by omega
  have hσ : 0 < sigmaBar M (m - g) := (Annealed.sigmaBar M (m - g)).2
  have hterm : ∀ j ∈ Finset.Ioc L k,
      AEStronglyMeasurable (fun ω ↦ matrixOperatorNorm (AnomalousScaling.Block.blkShellTerm M
          (latticePt n 0) m g (cube (latticePt n i.1.1) (L - 2)) j ω)) M.P.toMeasure ∧
        eLpNorm (fun ω ↦ matrixOperatorNorm (AnomalousScaling.Block.blkShellTerm M (latticePt n 0) m g
            (cube (latticePt n i.1.1) (L - 2)) j ω)) 8 M.P.toMeasure ≤
          ENNReal.ofReal (2 * Ca * Ci * Real.sqrt γ) := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_Ioc.1 hj
    set b : ℝ := Ca * (3 : ℝ) ^ (γ * (j : ℝ)) / sigmaBar M (m - g) with hb
    have hb0 : 0 < b := div_pos (mul_pos hCa (Real.rpow_pos_of_pos three_pos _)) hσ
    have hpsi := Ha M γ cstar hM j m (latticePt n 0) _ hD.1 hD.2.1 hD.2.2
    obtain ⟨-, hae, hexp⟩ := AnomalousScaling.Block.blk_shellTerm_bounds M (latticePt n 0) m g _ hD
      (k := j) (a := j - 1) (c := j) ⟨by omega, le_rfl⟩ hb0
      (hpsi.trans_eq (by rw [hb, mul_div_cancel₀ _ hσ.ne']))
    have hm : AEStronglyMeasurable (fun ω ↦ matrixOperatorNorm (AnomalousScaling.Block.blkShellTerm M
        (latticePt n 0) m g (cube (latticePt n i.1.1) (L - 2)) j ω)) M.P.toMeasure :=
      AnomalousScaling.Block.blk_aestronglyMeasurable_norm hae
    refine ⟨hm, (osa_eLpNorm_of_exp_sq hm hb0 hexp).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have habs : |j - L| ≤ (1 : ℕ) * h := by
      rw [Nat.cast_one, one_mul, abs_le]
      omega
    have hin := (Hi M hM.2.1 (hMγ ▸ hγ) h (by rw [hMγ]; exact hh) L j habs).1
    rw [hMγ] at hin
    have h1 : b = Ca * ((sigmaBar M L)⁻¹ * (3 : ℝ) ^ (γ * (j : ℝ))) := by
      rw [hb, hmg]
      ring
    rw [h1]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hin hCa.le)
      zero_le_two).trans_eq (by ring)
  have hsum : (Finset.Ioc L k).card ≤ h := by
    rw [Int.card_Ioc]
    omega
  have hle : ∀ ω, ‖matrixOperatorNorm (osaT M i k ω)‖ ≤
      ‖∑ j ∈ Finset.Ioc L k, matrixOperatorNorm (AnomalousScaling.Block.blkShellTerm M (latticePt n 0) m g
        (cube (latticePt n i.1.1) (L - 2)) j ω)‖ := fun ω ↦ by
    rw [Real.norm_of_nonneg (matrixOperatorNorm_nonneg _), Real.norm_of_nonneg
      (Finset.sum_nonneg fun _ _ ↦ matrixOperatorNorm_nonneg _)]
    have hadd : ∀ A B : Mat d,
        matrixOperatorNorm (A + B) ≤ matrixOperatorNorm A + matrixOperatorNorm B := fun A B ↦ by
      change ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (A + B)‖ ≤
        ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A‖ +
          ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B‖
      rw [map_add]
      exact norm_add_le _ _
    exact Finset.le_sum_of_subadditive matrixOperatorNorm
      Homogenization.Book.Ch02.matrixOperatorNorm_zero.le hadd _ _
  refine (eLpNorm_mono (AnomalousScaling.Block.blk_aestronglyMeasurable_norm
    (Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦
      measurable_osaT M hs i k a b : Measurable (osaT M i k)).aemeasurable) hle).trans ?_
  have he : (fun ω ↦ ∑ j ∈ Finset.Ioc L k, matrixOperatorNorm (AnomalousScaling.Block.blkShellTerm M
      (latticePt n 0) m g (cube (latticePt n i.1.1) (L - 2)) j ω)) =
      ∑ j ∈ Finset.Ioc L k, fun ω ↦ matrixOperatorNorm (AnomalousScaling.Block.blkShellTerm M
        (latticePt n 0) m g (cube (latticePt n i.1.1) (L - 2)) j ω) :=
    funext fun ω ↦ by rw [Finset.sum_apply]
  rw [he]
  refine (eLpNorm_sum_le (by norm_num)).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ fun j hj ↦ (hterm j hj).2).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul' (Nat.cast_le.2 hsum) le_rfl).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end AnomalousScaling.FirstOrder
