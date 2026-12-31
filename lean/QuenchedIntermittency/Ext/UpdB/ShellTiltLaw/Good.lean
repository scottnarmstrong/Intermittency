module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import QuenchedIntermittency.Ext.UpdB.ShellTiltLaw.Events
import AnomalousScaling.Prelim.CountGeo.Paths
import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.LocalLemma
import QuenchedIntermittency.Ext.UpdB.ShellTiltLaw.Prob

/-! # The good event of the tilted law

Step D5.1 of `sections/13-bshells.tex`: `P̃[G_tot] ≥ e^{-(N + 10 L)}`. The events which are not joined
are independent under the tilted law, every event is joined to at most `100 L` events and fails with
probability at most `(404 L)⁻¹`, and there are at most `4 (N + 10 L)` events. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open QuenchedIntermittency.ShellTilt QuenchedIntermittency.OrderTilt
open QuenchedIntermittency.OrderTiltEvent

namespace QuenchedIntermittency.ShellTiltLaw

variable {d : ℕ} [NeZero d]

/-- The offset `a_off = 2 + ⌈log₃ (1 + 20 √d)⌉`. -/
@[expose] noncomputable def aOff (d : ℕ) : ℕ := 2 + ⌈Real.logb 3 (1 + 20 * Real.sqrt d)⌉₊

omit [NeZero d] in
theorem sqrt_le_pow_of_aOff_le {L : ℕ} (hL : aOff d ≤ L) : 1 + 20 * Real.sqrt d ≤ 3 ^ L := by
  have h0 : 0 < 1 + 20 * Real.sqrt d := by positivity
  have h1 : Real.logb 3 (1 + 20 * Real.sqrt d) ≤ L :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by unfold aOff at hL; omega))
  rw [← Real.rpow_natCast]
  exact (Real.logb_le_iff_le_rpow (by norm_num) h0).1 h1

/-- `G_tot` is an event. -/
theorem measurableSet_totalGood (M : ABKModel d) (F : ℤ → ShellField d) {J : ℕ} (hJ : 2 ≤ J) (L : ℕ)
    (Hu Hs Hf : ℝ) (n m : ℤ) : MeasurableSet (totalGood M F J L Hu Hs Hf n m) := by
  have h := measurableSet_goodVertex M F hJ L Hu Hs Hf (n - 3 * L - 10)
  have he : totalGood M F J L Hu Hs Hf n m = {ω | Cutoff.LowerTailGood ω} ∩
      ⋂ v ∈ Vertex.all L (n - 3 * L - 10) n m, goodVertex M F J L Hu Hs Hf (n - 3 * L - 10) v := by
    refine Set.Subset.antisymm (fun ω hω ↦ ⟨hω.1, Set.mem_iInter₂.2 fun v hv ↦ ?_⟩) fun ω hω ↦
      mem_totalGood_of_forall hω.1 (Set.mem_iInter₂.1 hω.2)
    obtain ⟨-, h1, h2, h3, h4⟩ := hω
    rcases Vertex.mem_all.1 hv with rfl | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    exacts [h1, h2 r hr.1 hr.2, h3 r hr.1 hr.2, h4 r hr.1 hr.2]
  rw [he]
  exact (Cutoff.measurableSet_lowerTailGoodSet d).inter
    (Finset.measurableSet_biInter _ fun v _ ↦ h v)

/-- `x (1 - x)^{100 L} ≥ (404 L)⁻¹` for `x = (2 (100 L + 1))⁻¹`. -/
private theorem lll_weight {L : ℕ} (hL : 1 ≤ L) {x : ℝ} (hx : x = (2 * (100 * L + 1) : ℝ)⁻¹) :
    0 < x ∧ x ≤ 1 / 5 ∧ (404 * L : ℝ)⁻¹ ≤ x * (1 - x) ^ (100 * L) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h0 : 0 < x := by rw [hx]; positivity
  have h1 : x * (2 * (100 * L + 1)) = 1 := by rw [hx]; exact inv_mul_cancel₀ (by positivity)
  have h2 : x ≤ 1 / 5 := by nlinarith
  refine ⟨h0, h2, ?_⟩
  have h3 := one_add_mul_le_pow (a := -x) (by linarith) (100 * L)
  push_cast at h3
  have h4 : (1 : ℝ) / 2 ≤ (1 - x) ^ (100 * L) := by
    rw [sub_eq_add_neg]
    refine le_trans ?_ h3
    nlinarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 h0.le)
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  nlinarith

/-- **The local lemma of Step D5.1**, for events with the bounds `Hu`, `Hs` and `Hf` which fail with
probability at most `(404 L)⁻¹`. -/
theorem exp_neg_le_totalGood {M : ABKModel d} {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    {Z : Finset (Fin d → ℤ)} {A : (Fin d → ℤ) → Mat d} (hA : ∀ z ∈ Z, IsTiltMatrix (A z)) {β : ℝ}
    (hβ : 0 ≤ β) (hβ₁ : β ≤ 1 / 2) (S : Finset ℤ) {J L : ℕ} (hJ : 2 ≤ J) (hL : 2 ≤ L)
    (hdL : Real.sqrt d ≤ 3 ^ L) (hZ : siteUnion Z ⊆ cube 0 L) (F : ℤ → ShellField d) {Hu Hs Hf : ℝ}
    {n m : ℤ} {N : ℕ} (hN : m = n + N)
    (hp : ∀ v : Vertex, (stackTilt M β Z A S).real
      (goodVertex M F J L Hu Hs Hf (n - 3 * L - 10) v)ᶜ ≤ (404 * L : ℝ)⁻¹) :
    Real.exp (-(N + 10 * L)) ≤ (stackTilt M β Z A S).real (totalGood M F J L Hu Hs Hf n m) := by
  have hprob := isProbabilityMeasure_stackTilt hM.2.2 hA hβ hβ₁ S
  obtain ⟨q, hq⟩ : ∃ q, q = n - 3 * (L : ℤ) - 10 := ⟨_, rfl⟩
  rw [← hq] at hp
  let V := Vertex.all L q n m
  let G (v : Vertex) := goodVertex M F J L Hu Hs Hf q v
  let E (v : V) : Set (ℤ → ShellField d) := (G v)ᶜ
  let Γ (v : V) : Finset V := Finset.univ.filter fun w ↦ Vertex.Near L q v w
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (2 * (100 * L + 1) : ℝ)⁻¹ := ⟨_, rfl⟩
  obtain ⟨hx0, hx1, hx2⟩ := lll_weight (by omega) hx
  have hx3 : 0 ≤ 1 - x := by linarith
  have hEo (v : V) :
      MeasurableSet[completion M.P.toMeasure (shellObs (Vertex.read d L q v))] (E v) :=
    (measurableSet_goodVertex_read M F hJ L Hu Hs Hf q v).compl
  have hΓ (v : V) : (Γ v).card ≤ 100 * L := by
    refine le_trans ?_ (Vertex.card_near_le hL q n m v)
    refine Finset.card_le_card_of_injOn (fun w ↦ w.1) (fun w hw ↦ ?_) Subtype.val_injective.injOn
    exact Finset.mem_filter.2 ⟨w.2, (Finset.mem_filter.1 hw).2⟩
  have hlll := lll_relative (stackTilt M β Z A S) (A := E)
    (fun v ↦ (measurableSet_goodVertex M F hJ L Hu Hs Hf q v).compl) Γ (fun v W hW ↦ ?_)
    (x := fun _ ↦ x) (fun _ ↦ ⟨hx0.le, by linarith⟩) (fun v ↦ ?_) (H := ∅) (J := Finset.univ)
    (Finset.disjoint_empty_left _)
  · rw [Finset.prod_const, Finset.empty_union] at hlll
    simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ, probReal_univ,
      mul_one] at hlll
    have hcard : (Finset.univ : Finset V).card ≤ 4 * (N + 10 * L) := by
      rw [Finset.card_univ, Fintype.card_coe]
      simp only [V, hq]
      exact Vertex.card_all_le (by omega) hN
    have h1 : Real.exp (-(N + 10 * L)) ≤ (1 - x) ^ (Finset.univ : Finset V).card := by
      refine le_trans ?_ (pow_le_pow_of_le_one hx3 (by linarith) hcard)
      have h2 : Real.exp (-(1 / 4)) ≤ 1 - x := by
        rw [Real.exp_neg]
        have h3 := Real.add_one_le_exp (1 / 4 : ℝ)
        refine (inv_anti₀ (by norm_num) h3).trans ?_
        norm_num
        linarith
      calc Real.exp (-(N + 10 * L)) = Real.exp (-(1 / 4)) ^ (4 * (N + 10 * L)) := by
            rw [← Real.exp_nat_mul]
            push_cast
            ring_nf
        _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h2 _
    refine h1.trans (hlll.trans ?_)
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [(stackTilt_absolutelyContinuous M β Z A S).ae_le (Cutoff.ae_lowerTailGood M)]
      with ω hω hωV
    refine mem_totalGood_of_forall hω fun v hv ↦ ?_
    rw [← hq] at hv ⊢
    exact not_not.1 (Set.mem_iInter₂.1 hωV ⟨v, hv⟩ (Finset.mem_univ _))
  · have h1 := Vertex.indep_read_stackTilt hM hA hβ hβ₁ S hdL hZ (q := q) (by omega) v.2
      (W.image fun w ↦ w.1) fun w hw ↦ by
        obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 hw
        exact ⟨w'.2, fun h ↦ (hW w' hw').2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)⟩
    refine (Indep_iff _ _ _).1 h1 _ _ (hEo v) (.biInter W.countable_toSet fun w hw ↦ ?_)
    exact (completion_mono _ (shellObs_mono fun k ↦ Set.subset_biUnion_of_mem
      (u := fun w ↦ Vertex.read d L q w k) (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hw))) _
        (hEo w)).compl
  · rw [Finset.prod_const]
    exact (hp v).trans (hx2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hx3 (by linarith) (hΓ v)) hx0.le))

/-- The tilted cubes lie in the cells of their sites. -/
theorem siteUnion_subset_of_siteCell {Z : Finset (Fin d → ℤ)} {U : Set (Vec d)}
    (hZ : ∀ z ∈ Z, siteCell z ⊆ U) : siteUnion Z ⊆ U := fun x hx ↦ by
  obtain ⟨z, hz, hx⟩ := mem_siteUnion.1 hx
  refine hZ z hz (siteBlock_subset_siteCell z ⟨x, hx, ?_⟩)
  have h : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos d)
  rw [sub_self]
  simpa [Homogenization.Book.Ch02.vecNorm] using h

/-- **Step D5.1: the probability of the good event.** There are constants `C_u, C_s, C_fl, C₆ ≥ 1` and
a threshold `γ₀ ≤ 1/2048`, depending only on `d` and `c_*`, such that the following holds for
`γ ≤ γ₀`, `L ≥ a_off + 4`, `γ (3L + 10) ≤ 1` and `C₆ L γ ≤ 1`. Let `P̃` be the law with the tilted
shells `k ∈ [n_tilt, m]`, `n_tilt = n - 3L - 10`, with means `F`, and `m = n + N`. Then the event
`G_tot` with the bounds `C_u √(Lγ)` of the errors, `C_s √L` of the shells and `C_fl √(JLγ)` of the
fluctuations satisfies `P̃[G_tot] ≥ e^{-(N + 10 L)}`. -/
theorem exists_totalGood_probability (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hc : 0 < cstar) :
    ∃ Cu Cs Cf C₆ γ₀ : ℝ, 1 ≤ Cu ∧ 1 ≤ Cs ∧ 1 ≤ Cf ∧ 1 ≤ C₆ ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 2048 ∧
      ∀ (M : ABKModel d) (γ : ℝ), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
      ∀ (Z : Finset (Fin d → ℤ)) (A : (Fin d → ℤ) → Mat d), (∀ z ∈ Z, IsTiltMatrix (A z)) →
      ∀ β : ℝ, 0 ≤ β → β ≤ 1 / 2 → ∀ J L : ℕ, 2 ≤ J → aOff d + 4 ≤ L →
      (∀ z ∈ Z, siteCell z ⊆ cube 0 L) → γ * (3 * L + 10) ≤ 1 → C₆ * (L * γ) ≤ 1 →
      ∀ (n m : ℤ) (N : ℕ), m = n + N → ∀ F : ℤ → ShellField d,
      let P := stackTilt M β Z A (Finset.Icc (n - 3 * L - 10) m)
      (∀ k x a b, F k x a b = ∫ ω, ω k x a b ∂P) →
      let G := totalGood M F J L (Cu * Real.sqrt (L * γ)) (Cs * Real.sqrt L)
        (Cf * Real.sqrt (J * L * γ)) n m
      MeasurableSet G ∧ Real.exp (-(N + 10 * L)) ≤ P.real G := by
  obtain ⟨Cu, Cs, Cf, C₆, γ₀, hCu, hCs, hCf, hC₆, hγ₀, hγ₀', h⟩ := exists_goodVertex_compl_le d hd hc
  refine ⟨Cu, Cs, Cf, C₆, γ₀, hCu, hCs, hCf, hC₆, hγ₀, hγ₀', ?_⟩
  intro M γ hM hR hγ Z A hA β hβ hβ₁ J L hJ hL hZ hγL hCL n m N hN F P hF G
  refine ⟨measurableSet_totalGood M F hJ L _ _ _ n m, ?_⟩
  have hZ' := siteUnion_subset_of_siteCell hZ
  have hdL : Real.sqrt d ≤ 3 ^ L := by
    have := sqrt_le_pow_of_aOff_le (d := d) (by omega : aOff d ≤ L)
    linarith [Real.sqrt_nonneg (d : ℝ)]
  exact exp_neg_le_totalGood hM hA hβ hβ₁ _ hJ (by omega) hdL hZ' F hN
    (h M γ hM hR hγ Z A hA β hβ hβ₁ J L hJ (by omega) hdL hZ' hγL hCL _ _
      (fun k hk ↦ (Finset.mem_Icc.1 hk).1) F hF)

end QuenchedIntermittency.ShellTiltLaw
