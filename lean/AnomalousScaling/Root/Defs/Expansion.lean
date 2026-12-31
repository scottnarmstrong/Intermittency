module

public import AnomalousScaling.Common.Range.Arithmetic
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Root.Algebra.Conditional
public import AnomalousScaling.Root.Defs.Canonical
import AnomalousScaling.Prelim.Shared.ShellSigma
import AnomalousScaling.Root.Defs.Measurability
import AnomalousScaling.Root.Defs.ShellSigma

/-!
# Root expansions

AZ `sections/07-root.tex:62-90`: the base radius `𝔯_*`, the profiles `𝔱_𝔯` ((e.root.profile))
and Definition d.root.expansion, an instance of the abstract expansions of `AnomalousScaling.Root.Algebra`.
An index is a rate and a list of triples `(◇, s, 𝔯)` with `s ∈ {1/32, s₀}` and
`𝔯 = 2^n 𝔯_*`; `c_X(a)` is built into `PureIndex.profile`, and the admissible indices are
`PureIndex.Admissible D a_*`.

Since `𝒰_V` is complete and the coefficients are only `𝒰_V`-measurable, expansions are taken
under the completion of the law of the shells; `L^q` norms of measurable functions do not
change. The root instance of Lemma l.root.calculus(c) is `exists_conditionalRoot`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.Root

variable {d : ℕ}

/-! ### The completed law -/

/-- The σ-algebra of the completion of the law of the shells. -/
@[expose, instance_reducible]
noncomputable def completedSigma (M : ABKModel d) : MeasurableSpace (ℤ → ShellField d) :=
  @NullMeasurableSpace.instMeasurableSpace _ MeasurableSpace.pi M.P.toMeasure

/-- The completion of the law of the shells. -/
@[expose] noncomputable def completedLaw (M : ABKModel d) :
    @Measure (ℤ → ShellField d) (completedSigma M) :=
  M.P.toMeasure.completion

instance (M : ABKModel d) :
    @IsProbabilityMeasure (ℤ → ShellField d) (completedSigma M) (completedLaw M) :=
  @IsProbabilityMeasure.mk _ (completedSigma M) (completedLaw M)
    (measure_univ (μ := M.P.toMeasure))

theorem pi_le_completedSigma (M : ABKModel d) :
    (MeasurableSpace.pi : MeasurableSpace (ℤ → ShellField d)) ≤ completedSigma M :=
  fun _ hs ↦ MeasurableSet.nullMeasurableSet hs

theorem completion_le_completedSigma (M : ABKModel d)
    {m : MeasurableSpace (ℤ → ShellField d)} (hm : m ≤ MeasurableSpace.pi) :
    @completion _ MeasurableSpace.pi
      (@ProbabilityMeasure.toMeasure _ MeasurableSpace.pi M.P) m ≤ completedSigma M :=
  sup_le (hm.trans (pi_le_completedSigma M))
    (MeasurableSpace.generateFrom_le fun _ hs ↦ NullMeasurableSet.of_null hs)

private theorem rootEval_le (k : ℤ) (x : Vec d) :
    MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance ≤
      MeasurableSpace.pi := by
  refine measurable_iff_comap_le.1 ?_
  exact (ShellField.measurable_eval x).comp (measurable_pi_apply k)

theorem sigmaLE_le_completedSigma (M : ABKModel d) (l : ℤ) (U : Set (Vec d)) :
    sigmaLE M l U ≤ completedSigma M :=
  completion_le_completedSigma M (iSup₂_le fun k _ ↦ iSup₂_le fun x _ ↦ rootEval_le k x)

theorem outsideSigma_le_completedSigma (M : ABKModel d) (V : Window d) :
    outsideSigma M V ≤ completedSigma M :=
  sup_le (completion_le_completedSigma M
    (iSup₂_le fun k _ ↦ (measurable_pi_apply k).comap_le)) (sigmaLE_le_completedSigma M _ _)

/-- `L^q` norms of measurable functions do not see the completion. -/
theorem eLpNorm_completedLaw (M : ABKModel d) {f : (ℤ → ShellField d) → ℝ≥0∞}
    (hf : AEMeasurable f M.P.toMeasure) (q : ℝ≥0∞) :
    eLpNorm f q (completedLaw M) = eLpNorm f q M.P.toMeasure := by
  have htrim : (completedLaw M).trim (pi_le_completedSigma M) = M.P.toMeasure :=
    Measure.ext fun s hs ↦ by
      rw [trim_measurableSet_eq _ hs]
      rfl
  have hae : f =ᵐ[completedLaw M] hf.mk f := by
    have h : M.P.toMeasure {ω | f ω ≠ hf.mk f ω} = 0 := ae_iff.1 hf.ae_eq_mk
    exact ae_iff.2 h
  rw [eLpNorm_congr_ae hae, eLpNorm_congr_ae hf.ae_eq_mk]
  exact (eLpNorm_trim (pi_le_completedSigma M) hf.measurable_mk.stronglyMeasurable).symm.trans
    (congrArg _ htrim)

/-! ### Radii and profiles -/

/-- The base radius `𝔯_* = 2 c_T c_*^{1/2} γ^{-1/2} h^{-1} 3^{-(1-γ)h}`. -/
@[expose] noncomputable def rStar (cT cstar γ : ℝ) (h : ℕ) : ℝ :=
  2 * cT * Real.sqrt cstar * (Real.sqrt γ)⁻¹ * (h : ℝ)⁻¹ * (3 : ℝ) ^ (-(1 - γ) * h)

/-- `𝔱_𝔯 = C_𝔱 √(pγ) e^{𝔯²/p}`. -/
@[expose] noncomputable def tProfile (Ct p γ r : ℝ) : ℝ :=
  Ct * Real.sqrt (p * γ) * Real.exp (r ^ 2 / p)

/-- The profile of the radius `2^n 𝔯_*`. -/
@[expose] noncomputable def radiusProfile (Ct p γ rs : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (tProfile Ct p γ (2 ^ n * rs))

/-- `𝔯_*² ≤ 4 c_T² c_* γ^{2κ(1-γ)-1}` (`07:64`). -/
theorem rStar_sq_le {κ γ cstar : ℝ} (cT : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hc : 0 ≤ cstar)
    {h : ℕ} (hh : (h : ℤ) = blockLength κ γ) :
    rStar cT cstar γ h ^ 2 ≤ 4 * cT ^ 2 * cstar * γ ^ (2 * κ * (1 - γ) - 1) := by
  have h3 := AnomalousScaling.Range.three_rpow_neg_block_length_le hγ hγ1 hh
  have hpow : (3 : ℝ) ^ (-(1 - γ) * h) ≤ γ ^ (κ * (1 - γ)) := by
    rw [show -(1 - γ) * (h : ℝ) = -(h : ℝ) * (1 - γ) by ring, Real.rpow_mul zero_le_three,
      Real.rpow_mul hγ.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg zero_le_three _) h3 (sub_nonneg.2 hγ1)
  have hsq : ((3 : ℝ) ^ (-(1 - γ) * h)) ^ 2 ≤ γ ^ (2 * κ * (1 - γ)) := by
    refine (pow_le_pow_left₀ (Real.rpow_nonneg zero_le_three _) hpow 2).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hγ.le]
    congr 1
    push_cast
    ring
  have hinv : ((h : ℝ)⁻¹) ^ 2 ≤ 1 := by
    refine pow_le_one₀ (by positivity) ?_
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · simp [h0]
    · exact inv_le_one_of_one_le₀ (by exact_mod_cast h0)
  have heq : rStar cT cstar γ h ^ 2 = 4 * cT ^ 2 * cstar * γ⁻¹ *
      (((h : ℝ)⁻¹) ^ 2 * ((3 : ℝ) ^ (-(1 - γ) * h)) ^ 2) := by
    simp only [rStar, mul_pow, inv_pow, Real.sq_sqrt hc, Real.sq_sqrt hγ.le]
    ring
  rw [heq, Real.rpow_sub_one hγ.ne', div_eq_inv_mul, ← mul_assoc (4 * cT ^ 2 * cstar)]
  refine mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (sq_nonneg _) hinv).trans hsq) ?_
  have := inv_nonneg.2 hγ.le
  positivity

/-- **(e.root.profile)** (`07:65-68`): `𝔱_{𝔯_*} ≤ 2 C_𝔱 √(pγ)` for small `γ`. -/
theorem tProfile_rStar_le {κ cstar : ℝ} (hκ : 2 / 3 < κ) (hc : 0 < cstar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
      ∀ cT : ℝ, 0 ≤ cT → cT ≤ 1 → ∀ Ct p : ℝ, 0 ≤ Ct → 2 ≤ p →
        tProfile Ct p γ (rStar cT cstar γ h) ≤ 2 * Ct * Real.sqrt (p * γ) := by
  refine ⟨min (1 / 256) ((4 * cstar)⁻¹ ^ 4), lt_min (by norm_num) (by positivity),
    fun γ hγ hγ0 h hh cT hcT hcT1 Ct p hCt hp ↦ ?_⟩
  have h256 : γ ≤ 1 / 256 := hγ0.trans (min_le_left _ _)
  have hγ1 : γ ≤ 1 := h256.trans (by norm_num)
  have hr : rStar cT cstar γ h ^ 2 ≤ 1 := by
    have he : (1 / 4 : ℝ) ≤ 2 * κ * (1 - γ) - 1 := by
      have := mul_le_mul hκ.le (show (255 / 256 : ℝ) ≤ 1 - γ by linarith only [h256])
        (by norm_num) (by linarith only [hκ])
      linarith only [this]
    have h4 : γ ^ (1 / 4 : ℝ) ≤ (4 * cstar)⁻¹ := by
      refine (Real.rpow_le_rpow hγ.le (hγ0.trans (min_le_right _ _)) (by norm_num)).trans_eq ?_
      rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num,
        Real.pow_rpow_inv_natCast (by positivity) (by norm_num)]
    have hcT2 : cT ^ 2 ≤ 1 := pow_le_one₀ hcT hcT1
    refine (rStar_sq_le cT hγ hγ1 hc.le hh).trans ?_
    have h5 := (Real.rpow_le_rpow_of_exponent_ge hγ hγ1 he).trans h4
    calc 4 * cT ^ 2 * cstar * γ ^ (2 * κ * (1 - γ) - 1)
        ≤ 4 * 1 * cstar * (4 * cstar)⁻¹ := by
          have := Real.rpow_nonneg hγ.le (2 * κ * (1 - γ) - 1)
          gcongr
      _ = 1 := by rw [mul_one, mul_inv_cancel₀ (by positivity)]
  have hexp : Real.exp (rStar cT cstar γ h ^ 2 / p) ≤ 2 := by
    have h1 : rStar cT cstar γ h ^ 2 / p ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith only [hp])]
      linarith only [hr, hp]
    refine (Real.exp_le_exp.2 h1).trans ?_
    refine (sq_le_sq₀ (Real.exp_pos _).le zero_le_two).1 ?_
    rw [pow_two, ← Real.exp_add, add_halves]
    exact Real.exp_one_lt_d9.le.trans (by norm_num)
  refine (mul_le_mul_of_nonneg_left hexp (mul_nonneg hCt (Real.sqrt_nonneg _))).trans_eq ?_
  ring

/-! ### Definition d.root.expansion -/

/-- A root `(V, c_V)`: a cutoff `c_V ∈ [c, c + N_* h]` and marked scales `𝒯 ∋ c`. -/
@[expose] def IsRoot (h Nstar : ℕ) (V : Window d) (cV : ℤ) (T : Finset ℤ) : Prop :=
  V.scale ≤ cV ∧ cV ≤ V.scale + Nstar * h ∧ V.scale ∈ T ∧ IsMarkedScales h T

/-- The pair `(◇, s)` of a pure factor; `false` stands for `s = 1/32` and `true` for `s = s₀`. -/
abbrev RootAtom := Flavor × Bool

/-- The canonical error `𝔈^{◇,s}_V(2^n 𝔯_*)` labelled by `((◇, s), n)`. -/
@[expose] noncomputable def rootError (ν γ : ℝ) (σbar : ℤ → ℝ) (V : Window d) (cV : ℤ)
    (s₀ rs : ℝ) (j : RootAtom × ℕ) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  canonicalError ν γ σbar V cV j.1.1 (if j.1.2 then s₀ else 1 / 32) (2 ^ j.2 * rs) ω

/-- `e^{C_X 𝒳_V}`. -/
@[expose] noncomputable def rootCountExp [NeZero d] (ν : ℝ) (σbar : ℤ → ℝ) (CX δcnt ε₀ : ℝ)
    (h : ℕ) (T : Finset ℤ) (V : Window d) (cV : ℤ) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  countExponential CX (windowCount ν σbar δcnt ε₀ h T V cV ω)

/-- **Definition d.root.expansion** (`07:70-90`): a root expansion of `Y` at `(V, c_V)`. Its
norm `𝔫_q` is `E.norm C_X (radiusProfile C_𝔱 p γ 𝔯_*) q`, and it is admissible if
`(E.index α).Admissible D a_*` for all `α`. -/
abbrev RootExpansion [NeZero d] (M : ABKModel d) (ν γ : ℝ) (σbar : ℤ → ℝ) (CX δcnt ε₀ : ℝ)
    (h : ℕ) (T : Finset ℤ) (V : Window d) (cV : ℤ) (s₀ rs : ℝ) (ι : Type*) [Countable ι]
    (Y : (ℤ → ShellField d) → ℝ≥0∞) :=
  Algebra.Expansion (m := completedSigma M) ι (completedLaw M) (outsideSigma M V)
    (rootCountExp ν σbar CX δcnt ε₀ h T V cV) (rootError ν γ σbar V cV s₀ rs) Y

/-- Pure factors are `ℒ_V`-measurable. -/
theorem measurable_pureFactor [NeZero d] (M : ABKModel d) {ν : ℝ} (hν : 0 < ν) (γ : ℝ)
    {σbar : ℤ → ℝ} (hσ : ∀ l, 0 < σbar l) (CX δcnt ε₀ : ℝ) (h : ℕ) (T : Finset ℤ) (V : Window d)
    {cV : ℤ} (hcV : V.scale ≤ cV) (s₀ rs : ℝ) (i : PureIndex RootAtom) :
    Measurable[localSigma M V cV]
      (i.eval (rootCountExp ν σbar CX δcnt ε₀ h T V cV) (rootError ν γ σbar V cV s₀ rs)) := by
  have hX := measurable_windowCount M hν hσ δcnt ε₀ h T V hcV
  have herr : ∀ j, Measurable[localSigma M V cV] (rootError ν γ σbar V cV s₀ rs j) := fun j ↦
    measurable_canonicalError M hν γ V (hσ _) hcV _ _ _
  let : MeasurableSpace (ℤ → ShellField d) := localSigma M V cV
  have hcount : Measurable (rootCountExp ν σbar CX δcnt ε₀ h T V cV) := by
    have hf : Measurable (countExponential CX) := by
      unfold countExponential
      exact Measurable.ite (measurableSet_singleton _) measurable_const
        (ENNReal.measurable_ofReal.comp
          (Real.measurable_exp.comp (ENNReal.measurable_toReal.const_mul _)))
    exact hf.comp hX
  have hprod : ∀ l : List (RootAtom × ℕ),
      Measurable fun ω ↦ (l.map fun j ↦ rootError ν γ σbar V cV s₀ rs j ω).prod := fun l ↦ by
    induction l with
    | nil => exact measurable_const
    | cons a l ih =>
        simp only [List.map_cons, List.prod_cons]
        exact (herr a).mul ih
  exact (hcount.pow_const _).mul (hprod _)

/-- The σ-algebra of the values `j_k(x)`, `k ≤ c`, `x` away from `V`. -/
@[instance_reducible]
private noncomputable def rootFar (V : Window d) : MeasurableSpace (ℤ → ShellField d) :=
  ⨆ k ≤ V.scale, ⨆ x ∈ (closure (V.nbhd (rho2 d)))ᶜ,
    MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance

/-- Shell `k` is determined by its values. -/
private theorem rootShell_le_iSup (k : ℤ) :
    MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k) inferInstance ≤
      ⨆ x : Vec d, MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance := by
  refine (MeasurableSpace.comap_mono shellMeasurableSpace_le_iSup_comap_eval).trans ?_
  rw [MeasurableSpace.comap_iSup]
  exact iSup_mono fun x ↦ (MeasurableSpace.comap_comp).le

/-- `𝓕_{≤c_V}` is independent of the shells above `c_V`. -/
private theorem rootIndep (M : ABKModel d) (cV : ℤ) :
    @Indep _ (sigmaLE M cV Set.univ) (shellsSigma d (Set.Ioi cV)) (completedSigma M)
      (completedLaw M) := by
  have h0 : Indep (shellsSigma d (Set.Iic cV)) (shellsSigma d (Set.Ioi cV)) M.P.toMeasure :=
    indep_shellsSigma M (Set.Iic_disjoint_Ioi (le_refl cV))
  have hG : sigmaLE M cV Set.univ ≤
      eventuallyMeasurableSpace (shellsSigma d (Set.Iic cV)) (ae M.P.toMeasure) := by
    refine sup_le (le_trans (iSup₂_le fun k hk ↦ iSup₂_le fun x _ ↦ ?_)
      le_eventuallyMeasurableSpace) (MeasurableSpace.generateFrom_le fun s hs ↦ ?_)
    · refine le_trans ?_ (comap_le_shellsSigma (S := Set.Iic cV) hk)
      refine measurable_iff_comap_le.1 ?_
      exact (ShellField.measurable_eval x).comp (comap_measurable fun ω : ℤ → ShellField d ↦ ω k)
    · exact ⟨∅, MeasurableSpace.measurableSet_empty _, ae_eq_empty.2 hs⟩
  rw [Indep_iff]
  intro s t hs ht
  obtain ⟨s', hs', hss⟩ := hG s hs
  have h := (Indep_iff _ _ _).1 h0 s' t hs' ht
  change M.P.toMeasure (s ∩ t) = M.P.toMeasure s * M.P.toMeasure t
  rw [measure_congr (hss.inter (ae_eq_refl t)), measure_congr hss]
  exact h

/-- **Lemma l.root.calculus(c) at a root**: conditioning on `𝓕_{≤c_V}` keeps the pure factors,
the coefficients stay `𝒰_V`-measurable and `𝔫_q` of the result is at most `𝔫_{q ∨ r}`. -/
theorem exists_conditionalRoot [NeZero d] (M : ABKModel d) {ν : ℝ} (hν : 0 < ν) (γ : ℝ)
    {σbar : ℤ → ℝ} (hσ : ∀ l, 0 < σbar l) (CX δcnt ε₀ : ℝ) (h : ℕ) (T : Finset ℤ) (V : Window d)
    {cV : ℤ} (hcV : V.scale ≤ cV) (s₀ rs : ℝ) {ι : Type*} [Countable ι]
    {Y : (ℤ → ShellField d) → ℝ≥0∞}
    (E : RootExpansion M ν γ σbar CX δcnt ε₀ h T V cV s₀ rs ι Y) {r : ℝ} (hr : 1 ≤ r)
    (profile : ℕ → ℝ≥0∞) :
    ∃ E' : RootExpansion M ν γ σbar CX δcnt ε₀ h T V cV s₀ rs ι
        (fun ω ↦ @condLExp _ (completedSigma M) (sigmaLE M cV Set.univ) (completedLaw M)
          (fun x ↦ Y x ^ r) ω ^ (1 / r)),
      E'.index = E.index ∧
        (∀ i, E'.coeff i =ᵐ[completedLaw M] fun ω ↦
          @condLExp _ (completedSigma M) (sigmaLE M cV Set.univ) (completedLaw M)
            (fun x ↦ E.coeff i x ^ r) ω ^ (1 / r)) ∧
        ∀ q : ℝ, 1 ≤ q → E'.norm CX profile (ENNReal.ofReal q) ≤
          E.norm CX profile (ENNReal.ofReal (max q r)) := by
  have hG := sigmaLE_le_completedSigma M cV Set.univ
  have hupper : shellsSigma d (Set.Ioi cV) ≤ completedSigma M :=
    (shellsSigma_le_pi _).trans (pi_le_completedSigma M)
  -- the shells in `(c, c_V]` and the far values of the shells below `c`, completed
  have hret : completion M.P.toMeasure (shellsSigma d (Set.Ioc V.scale cV) ⊔ rootFar V) ≤
      sigmaLE M cV Set.univ := by
    refine sup_le (sup_le (iSup₂_le fun k hk ↦ ?_) (iSup₂_le fun k hk ↦ iSup₂_le fun x _ ↦ ?_))
      le_sup_right
    · refine (rootShell_le_iSup k).trans (iSup_le fun x ↦ le_trans ?_ le_sup_left)
      exact le_iSup_of_le k (le_iSup_of_le hk.2 (le_iSup_of_le x
        (le_iSup_of_le (Set.mem_univ x) le_rfl)))
    · refine le_trans ?_ le_sup_left
      exact le_iSup_of_le k (le_iSup_of_le (hk.trans hcV) (le_iSup_of_le x
        (le_iSup_of_le (Set.mem_univ x) le_rfl)))
  have hout : completion M.P.toMeasure (shellsSigma d (Set.Ioc V.scale cV) ⊔ rootFar V) ≤
      outsideSigma M V := by
    refine sup_le (sup_le (iSup₂_le fun k hk ↦ ?_) ?_) ?_
    · refine le_trans (le_trans ?_ le_sup_left) le_sup_left
      exact le_iSup_of_le k (le_iSup_of_le hk.1 le_rfl)
    · exact le_trans (show rootFar V ≤ sigmaLE M V.scale (closure (V.nbhd (rho2 d)))ᶜ from
        le_sup_left) le_sup_right
    · exact le_trans (show _ ≤ sigmaGT M V.scale from le_sup_right) le_sup_left
  have hsplit : outsideSigma M V ≤
      completion M.P.toMeasure (shellsSigma d (Set.Ioc V.scale cV) ⊔ rootFar V) ⊔
        shellsSigma d (Set.Ioi cV) := by
    have hnull : MeasurableSpace.generateFrom {s | M.P.toMeasure s = 0} ≤
        completion M.P.toMeasure (shellsSigma d (Set.Ioc V.scale cV) ⊔ rootFar V) ⊔
          shellsSigma d (Set.Ioi cV) :=
      le_trans (show _ ≤ completion M.P.toMeasure _ from le_sup_right) le_sup_left
    refine sup_le (sup_le (iSup₂_le fun k hk ↦ ?_) hnull) (sup_le ?_ hnull)
    · rcases le_or_gt k cV with hk' | hk'
      · refine (comap_le_shellsSigma (S := Set.Ioc V.scale cV) ⟨hk, hk'⟩).trans ?_
        exact le_trans (le_trans le_sup_left
          (show _ ≤ completion M.P.toMeasure _ from le_sup_left)) le_sup_left
      · exact (comap_le_shellsSigma (S := Set.Ioi cV) hk').trans le_sup_right
    · exact le_trans (le_trans (show rootFar V ≤ _ ⊔ rootFar V from le_sup_right)
        (show _ ≤ completion M.P.toMeasure _ from le_sup_left)) le_sup_left
  refine Algebra.Expansion.exists_conditional (m := completedSigma M) (μ := completedLaw M)
    hG hupper hret hout (hsplit.trans le_eventuallyMeasurableSpace) (rootIndep M cV) E
    (fun i ↦ ?_) hr CX profile
  refine (measurable_pureFactor M hν γ hσ CX δcnt ε₀ h T V hcV s₀ rs (E.index i)).mono ?_ le_rfl
  refine sup_le (le_trans (iSup₂_le fun k hk ↦ iSup₂_le fun x _ ↦ ?_) le_sup_left) le_sup_right
  exact le_iSup_of_le k (le_iSup_of_le hk (le_iSup_of_le x
    (le_iSup_of_le (Set.mem_univ x) le_rfl)))

end AnomalousScaling.Root
