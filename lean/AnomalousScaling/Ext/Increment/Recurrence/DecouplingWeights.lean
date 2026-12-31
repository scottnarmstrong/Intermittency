module

public import AnomalousScaling.Ext.Increment.PointValues
public import AnomalousScaling.Ext.Increment.Recurrence.ObservedVectors
public import AnomalousScaling.FirstOrder.OneShell12.ReductionWeighted
public import AnomalousScaling.Frozen.residueScale_ge_base
public import AnomalousScaling.LocalStability.Collar.Insert
import AnomalousScaling.Ext.Increment.Recurrence.Bounded
import AnomalousScaling.Ext.Increment.Recurrence.ChainVector
import AnomalousScaling.Ext.Increment.Recurrence.Observations
import AnomalousScaling.Ext.Increment.Recurrence.ObservedFamily
import AnomalousScaling.Ext.Increment.Recurrence.RootMoments
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Proof.Recurrence.Cells

/-!
# The weights of the increment vectors

AZ, Section 14.1 and Lemma 14.17 (`sections/14-increments.tex`): the increment vectors `𝐡_{V,y}` of
the windows at a scale of a residue where `𝒟` is almost monotone are an observed family. Their
normalized moments `𝒟(l)⁻¹ ⨍_y |𝐡_{V,y}|^p` have the moment bounds at the root and at the children,
with constants which depend neither on the model nor on the window. So the one-shell estimate and
the local stability hold for these weights.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra AnomalousScaling.Weighted
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ} [NeZero d]

/-- The normalized moments of the increment vectors of the window `(I, z, l)`, at a scale `l = m_b`
of a residue where `𝒟` is almost monotone. -/
@[expose] def incrementWeights (d : ℕ) [NeZero d] (κ : ℝ) :
    LocalStability.WeightClass d κ := fun M p n res b z ↦
  {w | ∃ (l : ℤ) (hl : n + 2 ≤ l) (ϑ : cube (0 : Vec d) 0) (r : ℝ)
    (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1)) (e' : Vec d) (he' : vecNorm e' = 1)
    (hp : 2 ≤ p), l = residueScale n (blockLength κ M.gamma).toNat res b ∧
    let 𝒟 := incrementCellStructure M n r hr ϑ e' he' p hp
    ENNReal.ofReal (1 / 2) ≤ 𝒟 ⟨n + 2, le_rfl⟩ ∧ 𝒟 ⟨n + 2, le_rfl⟩ ≤ 2 * 𝒟 ⟨l, hl⟩ ∧
    (∀ (a : ℕ) (ha : n + 2 ≤ residueScale n (blockLength κ M.gamma).toNat res a), a ≤ b →
      𝒟 ⟨_, ha⟩ ≤ 2 * 𝒟 ⟨l, hl⟩) ∧
    w = fun ω ↦ (𝒟 ⟨l, hl⟩)⁻¹ * ENNReal.ofReal (cellAvg (cellIndex d n (l - 2)) fun y ↦
      vecNorm (incrementVector M.nu_pos n l hl z (z + y) (by simp) ϑ r hr e' he' ω) ^ p)}

/-- The average over the cells of a window, indexed by the cells or by their offsets. -/
private theorem cellAvg_incrementVector_eq (M : ABKModel d) {n l : ℤ} (hl : n + 2 ≤ l)
    (i : (Fin d → ℤ) × (Fin d → ℤ)) (ϑ : cube (0 : Vec d) 0) {r : ℝ}
    (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1)) {e' : Vec d} (he' : vecNorm e' = 1)
    (p : ℝ) (ω : ℤ → ShellField d) :
    cellAvg (cellIndex d n (l - 2)) (fun y ↦
      vecNorm (incrementVector M.nu_pos n l hl i.2 (i.2 + y) (by simp) ϑ r hr e' he' ω) ^ p) =
      cellAvg (pairCells d n l i) fun y ↦
        vecNorm (incrementVector M.nu_pos n l hl i.2 y.1 y.2 ϑ r hr e' he' ω) ^ p := by
  let E : pairCells d n l i ≃ cellIndex d n (l - 2) := Proof.pairCellOffsetEquiv i
  have := (finite_cellIndex d n (l - 2)).fintype
  have : Fintype (pairCells d n l i) := @Fintype.ofFinite _ (Proof.finite_pairCells i)
  rw [cellAvg, cellAvg, Nat.card_congr E, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact congrArg (· / _) (Equiv.sum_comp E.symm fun y ↦
    vecNorm (incrementVector M.nu_pos n l hl i.2 y.1 y.2 ϑ r hr e' he' ω) ^ p)

/-- **AZ Lemma 14.17(b)**, the family: the increment vectors of a window at a scale `l = m_a` of a
residue where `𝒟` is almost monotone are observed, for the class `incrementWeights`. -/
theorem increment_isObservedFamily {κ : ℝ} (hd : 2 ≤ d) (M : ABKModel d)
    (hR : IsRotationInvariant M)
    {n l : ℤ} (hl : n + 2 ≤ l) (i : (Fin d → ℤ) × (Fin d → ℤ)) (ϑ : cube (0 : Vec d) 0) {r : ℝ}
    (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1)) {e' : Vec d} (he' : vecNorm e' = 1)
    {p : ℝ} (hp : 2 ≤ p) {res : Fin (blockLength κ M.gamma).toNat} {a : ℕ}
    (hla : l = residueScale n (blockLength κ M.gamma) res a) :
    let 𝒟 := incrementCellStructure M n r hr ϑ e' he' p hp
    ENNReal.ofReal (1 / 2) ≤ 𝒟 ⟨n + 2, le_rfl⟩ → 𝒟 ⟨n + 2, le_rfl⟩ ≤ 2 * 𝒟 ⟨l, hl⟩ →
    (∀ u : ℕ, u ≤ a → 𝒟 ⟨residueScale n (blockLength κ M.gamma) res u,
      residueScale_ge_base n _ res u⟩ ≤ 2 * 𝒟 ⟨l, hl⟩) →
    IsObservedFamily (incrementWeights d κ) M p n res a (i := i) (𝒟 ⟨l, hl⟩) fun y ↦
      incrementVector M.nu_pos n l hl i.2 y.1 y.2 ϑ r hr e' he' := by
  intro 𝒟 h1 h2 h3
  have hh : ((blockLength κ M.gamma).toNat : ℤ) = blockLength κ M.gamma :=
    Int.toNat_of_nonneg (by have := res.2; omega)
  have havg (ω : ℤ → ShellField d) := cellAvg_incrementVector_eq M hl i ϑ hr he' p ω
  refine ⟨fun y ↦ incrementVector_measurable_sigmaLE (hr := hr) (he' := he') hd M hl i.2 y.1 y.2 ϑ,
    ?_, l, hl, ϑ, r, hr, e', he', hp, hla.trans (congrArg (residueScale n · _ _) hh.symm), h1, h2,
    fun u hu hua ↦ ?_, funext fun ω ↦ by rw [havg]⟩
  · simp only [← havg]
    exact lintegral_incrementVector_average hd M hR hl i.2 ϑ hr he' hp
      (incrementCellStructure_lt_top hd M n hr ϑ he' hp ⟨l, hl⟩)
  · exact (congrArg 𝒟 (Subtype.ext (congrArg (residueScale n · _ _) hh))).trans_le (h3 u hua)

/-- A weighted moment of `S'*_V(a_l)` bounds the one for the normalized increment vectors. -/
private theorem lintegral_mul_incrementWeight_le (hd : 2 ≤ d) (M : ABKModel d) {n l : ℤ}
    (hl : n + 2 ≤ l) {z : Fin d → ℤ} (hz : ∀ k, (3 : ℤ) ^ (l - 2 - n).toNat ∣ z k)
    (ϑ : cube (0 : Vec d) 0) {r : ℝ} (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1))
    {e' : Vec d} (he' : vecNorm e' = 1) {p : ℝ} (hp : 1 ≤ p) {Cδ : ℝ} {D : ℝ≥0∞} (hD0 : D ≠ 0)
    (hD : D ≠ ⊤) {Y : (ℤ → ShellField d) → ℝ≥0∞} {B : ℝ≥0∞}
    (h : ∫⁻ ω, Y ω ^ p * obsMaximal (incrementObservable n ϑ r e' p) (sigmaBar M) Cδ
      (TwoLevel.rootWindow n l z hl hz) (coeffField M.nu l ω) ∂completedLaw M ≤ B ^ p * D) :
    ∫⁻ ω, Y ω ^ p * (D⁻¹ * ENNReal.ofReal (cellAvg (cellIndex d n (l - 2)) fun y ↦
      vecNorm (incrementVector M.nu_pos n l hl z (z + y) (by simp) ϑ r hr e' he' ω) ^ p))
        ∂completedLaw M ≤ (ENNReal.ofReal (max 1 (d * chiConstant d)) * B) ^ p := by
  have hp0 := zero_le_one.trans hp
  refine (lintegral_congr fun ω ↦ mul_left_comm _ _ _).trans_le ?_
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hD0)]
  refine (mul_le_mul_right ((lintegral_mul_incrementVector_average_le hd M
    (V := TwoLevel.rootWindow n l z hl hz) rfl rfl hl ϑ hr he' hp Cδ Y).trans
      (mul_le_mul_right h _)) _).trans ?_
  rw [← mul_assoc (_ ^ p), mul_left_comm, ENNReal.inv_mul_cancel hD0 hD, mul_one,
    ENNReal.mul_rpow_of_nonneg _ _ hp0]
  exact mul_le_mul_left (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (le_max_right _ _)) hp0) _

omit [NeZero d] in
/-- The profile at the scale of a weight of the class is positive and finite. -/
private theorem incrementWeights_profile_ne (hd : 2 ≤ d) (M : ABKModel d) {n l : ℤ}
    (hl : n + 2 ≤ l) (ϑ : cube (0 : Vec d) 0) {r : ℝ}
    (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1)) {e' : Vec d} (he' : vecNorm e' = 1)
    {p : ℝ} (hp : 2 ≤ p) (h1 : ENNReal.ofReal (1 / 2) ≤
      incrementCellStructure M n r hr ϑ e' he' p hp ⟨n + 2, le_rfl⟩)
    (h2 : incrementCellStructure M n r hr ϑ e' he' p hp ⟨n + 2, le_rfl⟩ ≤
      2 * incrementCellStructure M n r hr ϑ e' he' p hp ⟨l, hl⟩) :
    incrementCellStructure M n r hr ϑ e' he' p hp ⟨l, hl⟩ ≠ 0 ∧
      incrementCellStructure M n r hr ϑ e' he' p hp ⟨l, hl⟩ ≠ ⊤ := by
  refine ⟨fun h ↦ ?_, (incrementCellStructure_lt_top hd M n hr ϑ he' hp ⟨l, hl⟩).ne⟩
  rw [h, mul_zero] at h2
  exact (ENNReal.ofReal_pos.2 (by norm_num)).not_ge (h1.trans h2)

/-- **AZ Lemma 14.17(a), (b)** at the root, for the weights of the increment vectors. -/
theorem incrementWeights_rootMoments (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    LocalStability.RootMoments (fun _ : Unit ↦ incrementWeights d κ) cstar := by
  obtain ⟨Cδ, cb, -, hcb, H⟩ := increment_root_moments d hd hcstar hκ
  refine ⟨cb, hcb, fun cT hcT ε₀ δcnt CX hε hδ hCX Nstar aStar s₀ hNstar hs₀ ↦
    ⟨splitRareExponent d CX aStar, fun Estar N D hE hN hN' hD ↦ ?_⟩⟩
  obtain ⟨Cfr, hCfr, H⟩ := H Cδ le_rfl cT hcT ε₀ δcnt CX hε hδ hCX Nstar aStar s₀ hNstar hs₀ Estar
    N D hE hN hN' (by omega)
  refine ⟨Cfr, hCfr, fun Ct hCt ↦ ?_⟩
  obtain ⟨C, c₀, hC, hc₀, H⟩ := H Ct hCt
  refine ⟨c₀, hc₀, fun _ ↦ ⟨max 1 (d * chiConstant d) * C,
    one_le_mul_of_one_le_of_one_le (le_max_left _ _) hC, fun c hc ↦ ?_⟩⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H c hc
  refine ⟨γ₀, hγ₀, ?_⟩
  rintro γ p hr' M hM hR n res b z w ⟨l', hl', ϑ, r, hr, e', he', hp, hlb, h1, h2, h3, rfl⟩ l hldef
    hl hz h V rs T cV hTa hroot ι hι Y E hAdm
  obtain rfl : M.gamma = γ := hM.1
  have hh : ((blockLength κ M.gamma).toNat : ℤ) = blockLength κ M.gamma :=
    Int.toNat_of_nonneg (by have := res.2; omega)
  obtain rfl : l' = l := by rw [hlb, hldef, hh]
  subst hlb
  obtain ⟨hD0, hD⟩ := incrementWeights_profile_ne hd M hl ϑ hr he' hp h1 h2
  have hp0 : 0 ≤ p := zero_le_two.trans hp
  have hm := (H ⟨hr'.1, hr'.2.1, hp, hr'.2.2.2⟩ M hM hR _ hh n res res.2 ϑ hr he' h1 b hl h2 h3 V
    rfl cV T hroot hTa ι Y E fun α ↦ ⟨(hAdm α).1, (hAdm α).2.1⟩).1
  refine (lintegral_mul_incrementWeight_le hd M hl hz ϑ hr he' (one_le_two.trans hp) hD0 hD
    hm).trans (ENNReal.rpow_le_rpow ?_ hp0)
  rw [ENNReal.ofReal_mul (zero_le_one.trans (le_max_left _ _)), mul_assoc]
  refine mul_le_mul_right (mul_le_mul_right (Expansion.norm_mono E CX _
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hp0))) _) _
  linarith only [show (0 : ℝ) ≤ D from Nat.cast_nonneg D]

/-- **AZ Lemma 14.17(b)** at the children, for the weights of the increment vectors. -/
theorem incrementWeights_childMoments (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    LocalStability.ChildMoments (fun _ : Unit ↦ incrementWeights d κ) cstar := by
  obtain ⟨cb, hcb, Cδ, -, H⟩ := increment_children_moments d hd cstar κ hcstar hκ
  refine ⟨cb, hcb, fun cT hcT ε₀ δcnt CX hε hδ hCX Nstar aStar s₀ hNstar hs₀ ↦ ?_⟩
  obtain ⟨E₀, H⟩ := H Cδ le_rfl cT hcT ε₀ δcnt CX hε hδ hCX Nstar aStar s₀ hNstar hs₀
  refine ⟨E₀, fun Estar N D hE hN hN' hD ↦ ?_⟩
  obtain ⟨Cfr, hCfr, H⟩ := H Estar N D hE hN hN' hD
  refine ⟨Cfr, hCfr, fun Ct hCt ↦ ?_⟩
  obtain ⟨C, c₀, hC, hc₀, H⟩ := H Ct hCt
  refine ⟨c₀, hc₀, fun _ ↦ ⟨max 1 (d * chiConstant d) * C,
    one_le_mul_of_one_le_of_one_le (le_max_left _ _) hC, fun c hc ↦ ?_⟩⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H c hc
  refine ⟨γ₀, hγ₀, ?_⟩
  rintro γ p hr' M hM hR n res b hb z w ⟨l', hl', ϑ, r, hr, e', he', hp, hlb, h1, h2, h3, rfl⟩ l
    hldef hl hz h rs V T hT hTa Y Θ hΘ - hexp
  obtain rfl : M.gamma = γ := hM.1
  have hh : ((blockLength κ M.gamma).toNat : ℤ) = blockLength κ M.gamma :=
    Int.toNat_of_nonneg (by have := res.2; omega)
  obtain rfl : l' = l := by rw [hlb, hldef, hh]
  subst hlb
  obtain ⟨hD0, hD⟩ := incrementWeights_profile_ne hd M hl ϑ hr he' hp h1 h2
  have hN1 : (0 : ℤ) ≤ ((Nstar : ℤ) - 1) * h := mul_nonneg (by omega) (Int.natCast_nonneg _)
  have hm := H ⟨hr'.1, hr'.2.1, hp, hr'.2.2.2⟩ M hM hR _ hh n res res.2 ϑ hr he' h1 b hl hb h2 h3 V
    rfl _ le_rfl (le_add_of_nonneg_right hN1) Θ hΘ T hT
    ⟨fun a _ ha ↦ hTa a (by omega), fun _ ↦ hTa 0 (Nat.zero_le _)⟩ Y
    fun y hy ↦ (hexp y hy).exists_admissible (show 3 * N ≤ D by omega)
  refine (lintegral_mul_incrementWeight_le hd M hl hz ϑ hr he' (one_le_two.trans hp) hD0 hD
    hm).trans_eq ?_
  rw [mul_assoc, ENNReal.ofReal_mul (zero_le_one.trans (le_max_left _ _))]

end AnomalousScaling
