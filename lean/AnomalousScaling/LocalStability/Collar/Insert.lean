module

public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Interfaces.WeightedChildren
import AnomalousScaling.Weighted.Children.Insertion
import AnomalousScaling.Weighted.Children.Steps
import AnomalousScaling.Weighted.Split.CountMoment
public import AnomalousScaling.LocalStability.Collar.Expansion
public import AnomalousScaling.LocalStability.Defs.Choices
public import AnomalousScaling.TwoLevel.Defs.Config
import AnomalousScaling.SecondOrder.Slopes.Data
import AnomalousScaling.Proof.Recurrence.Observations
import Algsuperdiff.Section3.Provider.Orlicz.TwoTermCalculus

/-!
# Insertion of the weight

AZ `sections/12-local-stability.tex:398-408`, display `(e.loc.insert)`: if `Y ≥ 0` has at every
root `(v, L')`, `v` a child of the window `V = (I, z', L')` of the grandchild, an expansion with
`𝔫_{8p}(Y) ≤ Θ` whose product with the expansion of `Π_v` is admissible, then
`E[(1 + w) Y] ≤ C Θ`. As in `AnomalousScaling.Interfaces.WeightedChildrenStmt`, the last condition says that
the degrees are at most `D - 3N` and the rates at most `a_*`.

The identity `E 𝖰_V = 𝒮_p(L')`, for which the source cites Theorem `t.wt.moments`(c), is
`lintegral_locWeight` here, so that Proposition `p.wt.children` is the only premise.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Weighted
open scoped ENNReal

namespace AnomalousScaling.LocalStability

/-- Lyapunov's inequality for the probability measure `w dP`. -/
private theorem insert_lyapunov {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {w Y : Ω → ℝ≥0∞} (hw : AEMeasurable w μ) (hY : AEMeasurable Y μ) (hw1 : ∫⁻ ω, w ω ∂μ = 1)
    {p : ℝ} (hp : 1 < p) {A : ℝ≥0∞} (h : ∫⁻ ω, Y ω ^ p * w ω ∂μ ≤ A ^ p) :
    ∫⁻ ω, w ω * Y ω ∂μ ≤ A := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpq := Real.HolderConjugate.conjExponent hp
  set q := p.conjExponent with hq
  have hq0 : 0 < q := hpq.symm.pos
  have hsum : p⁻¹ + q⁻¹ = 1 := hpq.inv_add_inv_eq_one
  have hsplit : ∀ ω, w ω * Y ω = (Y ω * w ω ^ p⁻¹) * w ω ^ q⁻¹ := fun ω ↦ by
    rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (inv_nonneg.2 hp0.le) (inv_nonneg.2 hq0.le),
      hsum, ENNReal.rpow_one, mul_comm]
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq (f := fun ω ↦ Y ω * w ω ^ p⁻¹)
    (g := fun ω ↦ w ω ^ q⁻¹) (hY.mul (hw.pow_const _)) (hw.pow_const _)
  have h1 : ∫⁻ ω, (Y ω * w ω ^ p⁻¹) ^ p ∂μ = ∫⁻ ω, Y ω ^ p * w ω ∂μ :=
    lintegral_congr fun ω ↦ by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp0.ne',
        ENNReal.rpow_one]
  have h2 : ∫⁻ ω, (w ω ^ q⁻¹) ^ q ∂μ = 1 := by
    rw [← hw1]
    exact lintegral_congr fun ω ↦ by
      rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hq0.ne', ENNReal.rpow_one]
  simp only [Pi.mul_apply, h1, h2, ENNReal.one_rpow, mul_one] at hH
  rw [lintegral_congr hsplit]
  refine hH.trans ((ENNReal.rpow_le_rpow h (div_nonneg zero_le_one hp0.le)).trans_eq ?_)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

/-- The expansions of the insertion have the admissible degrees of Proposition `p.wt.children`. -/
theorem HasLocExpansion.exists_admissible {Ω : Type} {m : MeasurableSpace Ω} {μ : Measure Ω}
    {out : MeasurableSpace Ω} {cnt : Ω → ℝ≥0∞} {err : RootAtom × ℕ → Ω → ℝ≥0∞} {CX : ℝ}
    {ρ : ℕ → ℝ≥0∞} {D N aStar : ℕ} {q : ℝ≥0∞} {Y : Ω → ℝ≥0∞} {B : ℝ≥0∞}
    (h : HasLocExpansion μ out cnt err CX ρ (D - 3 * N) aStar q Y B) (hD : 3 * N ≤ D) :
    ∃ (ι : Type) (_ : Countable ι) (E : Algebra.Expansion ι μ out cnt err Y),
      (∀ α, (E.index α).Admissible D aStar ∧ (E.index α).factors.length + 3 * N ≤ D) ∧
        E.norm CX ρ q ≤ B := by
  obtain ⟨ι, hι, E, hE, hn⟩ := h
  refine ⟨ι, hι, E, fun α ↦ ?_, hn⟩
  obtain ⟨h1, h2, h3⟩ := hE α
  exact ⟨⟨by omega, h2, h3⟩, by omega⟩

/-- **`(e.loc.insert)`** (`12:405`) for a family of classes of weights of mean one with the moment
bounds at the children at one choice of the parameters, which is that of the expansions:
`E[(1 + w) Y] ≤ C Θ`, with `c₀` independent of the class. The constant `C_𝔱` must be large in terms
of the other parameters, for the mean of `Y`. -/
theorem exists_loc_insert_of_weight {d : ℕ} [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) {cT : ℝ}
    (hcT : cT ∈ Set.Ioc (0 : ℝ) 1) {ε₀ δcnt CX : ℝ} (hε : ε₀ ∈ Set.Ioc 0 (1 / 4))
    (hδ : δcnt ∈ Set.Ioc 0 1) (hCX : 1 ≤ CX) (Nstar aStar : ℕ) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32)) (Estar : ℝ) (N D : ℕ) :
    ∃ Cfr : ℝ, 1 ≤ Cfr ∧ ∀ Ct : ℝ, Cfr ≤ Ct →
    ∀ (Λ : Type*) (𝒲 : Λ → WeightClass d κ),
      ChildMomentsAt 𝒲 cstar { cT, ε₀, δcnt, CX, s₀, Estar, Ct, Nstar, aStar, N, D } →
    ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ t : Λ, ∃ C : ℝ, 1 ≤ C ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ pressureRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), 1 ≤ b →
    ∀ (z : Fin d → ℤ) (L' : ℤ), L' = residueScale n (blockLength κ M.gamma) r b →
    ∀ (hL' : n + 2 ≤ L') (hz : ∀ k, (3 : ℤ) ^ (L' - 2 - n).toNat ∣ z k),
      let h := (blockLength κ M.gamma).toNat
      let rs := rStar cT cstar M.gamma h
      let V := TwoLevel.rootWindow n L' z hL' hz
    ∀ w ∈ 𝒲 t M p n r b z,
      Measurable[sigmaLE M L' (closure (cube (latticePt n z) L'))] w →
      ∫⁻ ω, w ω ∂M.P.toMeasure = 1 →
    ∀ T : Finset ℤ, IsMarkedScales h T → (∀ a : ℕ, a ≤ b → residueScale n h r a ∈ T) →
    ∀ (Y : (ℤ → ShellField d) → ℝ≥0∞) (Θ : ℝ), 0 ≤ Θ → AEMeasurable Y M.P.toMeasure →
      (∀ y ∈ cellIndex d 0 h,
        HasLocExpansion (completedLaw M) (outsideSigma M (childWindow h V y))
          (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T (childWindow h V y) L')
          (rootError M.nu M.gamma (sigmaBar M) (childWindow h V y) L' s₀ rs) CX
          (radiusProfile Ct p M.gamma rs) (D - 3 * N) aStar (ENNReal.ofReal (8 * p)) Y
          (ENNReal.ofReal Θ)) →
      ∫⁻ ω, (1 + w ω) * Y ω ∂M.P.toMeasure ≤ ENNReal.ofReal (C * Θ) := by
  obtain ⟨Cm, γm, -, hγm, Hm⟩ := Weighted.exists_eLpNorm_pureFactor_le_profile_of_one_le d hd
    hcstar.1 hκ.1 hs₀ (ε₀ := ε₀) ⟨hε.1, hε.2.trans (by norm_num)⟩ hδ (zero_le_one.trans hCX) D aStar
  refine ⟨max 1 Cm, le_max_left _ _, fun Ct hCt Λ 𝒲 ⟨c₀, hc₀, H⟩ ↦ ?_⟩
  refine ⟨c₀, hc₀, fun t ↦ ?_⟩
  obtain ⟨C, hC, H⟩ := H t
  refine ⟨C + 1, by linarith only [hC], fun c hc ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H c hc
  refine ⟨min γ₀ γm, ⟨lt_min hγ₀.1 hγm.1, (min_le_left _ _).trans hγ₀.2⟩, ?_⟩
  intro γ p hr M hM hR n r b hb z L' hL'def hL' hz h rs V w hw hwm hw1 T hT hTa Y Θ hΘ hY
    hexp
  have hp : 1 ≤ p := hr.2.2.1
  replace hwm : AEMeasurable w M.P.toMeasure :=
    NullMeasurable.aemeasurable (hwm.mono (sigmaLE_le_completedSigma M _ _) le_rfl)
  -- the mean of `Y`, from the expansion at the child of centre `0`
  have hY1 : ∫⁻ ω, Y ω ∂M.P.toMeasure ≤ ENNReal.ofReal Θ := by
    rw [← SecondOrder.so_lintegral_completedLaw M hY]
    obtain ⟨ι, hι, E, hE, hn⟩ := hexp 0 (Proof.recurrence_zero_mem_cellIndex d 0 h)
    have hcV : (Weighted.childWindow h V 0).scale ≤ L' :=
      sub_le_self L' (Int.natCast_nonneg h)
    obtain rfl : M.gamma = γ := hM.1
    refine (Weighted.wtChildren_lintegral_le_norm_of_one_le (outsideSigma_le_completedSigma M _) E
      (fun α ↦ (measurable_pureFactor M M.nu_pos M.gamma (σbar := sigmaBar M)
        (fun l ↦ Provider.Orlicz.sigmaBar_pos M l) CX δcnt ε₀ h T _ hcV s₀ rs (E.index α)).mono
          (sigmaLE_le_completedSigma M _ _) le_rfl)
      (CX := CX) (ρ := radiusProfile Ct p M.gamma rs) hp fun α ↦ ?_).trans hn
    exact Hm (hc.2.trans hc₀.2) ⟨hr.1, hr.2.1.trans (min_le_right _ _), hr.2.2⟩ M hM hR
      hcT.1 ((le_max_right _ _).trans hCt) h T _ hcV (E.index α)
      ((hE α).1.trans (Nat.sub_le _ _)) (hE α).2.1
  have hCΘ : 0 ≤ C * Θ := mul_nonneg (zero_le_one.trans hC) hΘ
  have hYw : ∫⁻ ω, Y ω ^ p * w ω ∂M.P.toMeasure ≤ ENNReal.ofReal (C * Θ) ^ p := by
    rw [← SecondOrder.so_lintegral_completedLaw M (f := fun ω ↦ Y ω ^ p * w ω)
      ((hY.pow_const p).mul hwm)]
    exact H γ p ⟨hr.1, hr.2.1.trans (min_le_left _ _), hr.2.2⟩ M hM hR n r b hb z w hw L' hL'def
      hL' hz T hT hTa Y Θ hΘ hY hexp
  have hwY : ∫⁻ ω, w ω * Y ω ∂M.P.toMeasure ≤ ENNReal.ofReal (C * Θ) := by
    rcases hp.eq_or_lt with rfl | hp'
    · simpa only [ENNReal.rpow_one, mul_comm] using hYw
    · exact insert_lyapunov hwm hY hw1 hp' hYw
  simp only [add_mul, one_mul]
  rw [lintegral_add_left' hY]
  refine (add_le_add hY1 hwY).trans_eq ?_
  rw [← ENNReal.ofReal_add hΘ hCΘ]
  congr 1
  ring

/-- The weights of the cell vectors have the moment bounds at the children, by Proposition
`p.wt.children`. -/
theorem cellWeights_childMoments {d : ℕ} [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ChildMoments (fun _ : Unit ↦ cellWeights d κ) cstar := by
  obtain ⟨cb, hcb, H⟩ := Weighted.p_wt_children_of_one_le d hd cstar κ hcstar hκ
  refine ⟨cb, hcb, fun cT hcT ε₀ δcnt CX hε hδ hCX Nstar aStar s₀ hN hs₀ ↦ ?_⟩
  obtain ⟨E₀, H⟩ := H cT hcT ε₀ δcnt CX hε hδ hCX Nstar aStar s₀ hN hs₀
  refine ⟨E₀, fun Estar N D hE h1 h2 hD ↦ ?_⟩
  obtain ⟨Cfr, hCfr, H⟩ := H Estar N D hE h1 h2 hD
  refine ⟨Cfr, hCfr, fun Ct hCt ↦ ?_⟩
  obtain ⟨C, c₀, hC, hc₀, H⟩ := H Ct hCt
  refine ⟨c₀, hc₀, fun _ ↦ ⟨C, hC, fun c hc ↦ ?_⟩⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H c hc
  refine ⟨γ₀, hγ₀, ?_⟩
  rintro γ p hr M hM hR n r b hb z w ⟨e, e', he, he', hmono, l, hl, hldef, rfl⟩ L' hL'def hL' hz
    h rs V T hT hTa Y Θ hΘ hY hexp
  obtain rfl : l = L' := hldef.trans hL'def.symm
  have hγ : γ ∈ Set.Ioc 0 (1 / 256) := ⟨hr.1, hr.2.1.trans hγ₀.2⟩
  have hp : 1 ≤ p := hr.2.2.1
  -- the cell moment has the mean `𝒮_p(l)`, and `w = 𝒮_p(l)⁻¹ 𝖰_V`
  obtain ⟨hS0, hStop, -, -⟩ := hmono b b le_rfl le_rfl
  have hscale : n + 2 + (r : ℕ) + (b : ℤ) * blockLength κ M.gamma = l := by
    rw [hldef, residueScale]
  rw [hscale] at hS0 hStop
  set S := structureFunction M n e e' p l with hS
  set w := locWeight M n e e' p hl z with hw
  set Q : (ℤ → ShellField d) → ℝ≥0∞ :=
    fun ω ↦ ENNReal.ofReal (windowCellMatrixMoment M.nu_pos hl z e' p ω) with hQ
  have hwQ : ∀ ω, w ω = S⁻¹ * Q ω := locWeight_eq_inv_mul M n e e' p hl z
  have hQS : ∀ ω, Q ω = S * w ω := fun ω ↦ by
    rw [hwQ, ← mul_assoc, ENNReal.mul_inv_cancel hS0.ne' hStop.ne, one_mul]
  have hw1 : ∫⁻ ω, w ω ∂M.P.toMeasure = 1 :=
    lintegral_locWeight_of_one_le hcstar hγ M hM hR n he he' hp hl z hS0 hStop
  have hQint : ∫⁻ ω, Q ω ∂M.P.toMeasure = S := by
    rw [lintegral_congr hQS, lintegral_const_mul' _ _ hStop.ne, hw1, mul_one]
  -- Proposition `p.wt.children` at `c_♯ = l`
  have hTb : IsAdapted n h r (b - 1) T :=
    ⟨fun a _ ha ↦ hTa a (by omega), fun _ ↦ hTa 0 (Nat.zero_le _)⟩
  have hN1 : (0 : ℤ) ≤ ((Nstar : ℤ) - 1) * h :=
    mul_nonneg (by omega) (Int.natCast_nonneg _)
  have hchild := H γ p hr M hM hR n e e' he he' r b hb 2 ⟨one_le_two, le_rfl⟩ hmono V z hl
    hldef rfl rfl l le_rfl (le_add_of_nonneg_right hN1) Θ hΘ T hT hTb Y
    fun y hy ↦ (hexp y hy).exists_admissible (show 3 * N ≤ D by omega)
  have h1 : ∀ ω, Y ω ^ p * w ω = S⁻¹ * (Y ω ^ p * Q ω) := fun ω ↦ by
    rw [hwQ, mul_left_comm]
  rw [lintegral_congr h1, lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hS0.ne')]
  refine (mul_le_mul' le_rfl (hchild.1.trans_eq (congrArg _ hQint))).trans_eq ?_
  rw [mul_left_comm, ENNReal.inv_mul_cancel hS0.ne' hStop.ne, mul_one]

/-- **`(e.loc.insert)`** (`12:405`), from Proposition `p.wt.children`. -/
theorem exists_loc_insert_of_one_le :
    ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ cstar κ : ℝ, cstar ∈ Set.Ioc 0 (3 / 2) →
      κ ∈ Set.Ioo (2 / 3) 1 →
    ∃ cb : ℝ, cb ∈ Set.Ioc 0 1 ∧ ∀ cT ∈ Set.Ioc (0 : ℝ) cb,
    ∀ ε₀ δcnt CX : ℝ, ε₀ ∈ Set.Ioc 0 (1 / 4) → δcnt ∈ Set.Ioc 0 1 → 1 ≤ CX →
    ∀ (Nstar aStar : ℕ) (s₀ : ℝ), 1 ≤ Nstar → s₀ ∈ Set.Ioc 0 (1 / 32) →
    ∃ E₀ : ℝ, ∀ (Estar : ℝ) (N D : ℕ), E₀ ≤ Estar →
      Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
      max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
      2 ^ 12 * N ≤ D →
    ∃ Cfr : ℝ, 1 ≤ Cfr ∧ ∀ Ct : ℝ, Cfr ≤ Ct →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ pressureRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), 1 ≤ b →
      AlmostMonotone M n e e' p κ r 2 b →
    ∀ (z : Fin d → ℤ) (L' : ℤ), L' = residueScale n (blockLength κ M.gamma) r b →
    ∀ (hL' : n + 2 ≤ L') (hz : ∀ k, (3 : ℤ) ^ (L' - 2 - n).toNat ∣ z k),
      let h := (blockLength κ M.gamma).toNat
      let rs := rStar cT cstar M.gamma h
      let V := TwoLevel.rootWindow n L' z hL' hz
    ∀ T : Finset ℤ, IsMarkedScales h T → (∀ a : ℕ, a ≤ b → residueScale n h r a ∈ T) →
    ∀ (Y : (ℤ → ShellField d) → ℝ≥0∞) (Θ : ℝ), 0 ≤ Θ → AEMeasurable Y M.P.toMeasure →
      (∀ y ∈ cellIndex d 0 h,
        HasLocExpansion (completedLaw M) (outsideSigma M (childWindow h V y))
          (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T (childWindow h V y) L')
          (rootError M.nu M.gamma (sigmaBar M) (childWindow h V y) L' s₀ rs) CX
          (radiusProfile Ct p M.gamma rs) (D - 3 * N) aStar (ENNReal.ofReal (8 * p)) Y
          (ENNReal.ofReal Θ)) →
      ∫⁻ ω, (1 + locWeight M n e e' p hL' z ω) * Y ω ∂M.P.toMeasure ≤
        ENNReal.ofReal (C * Θ) := by
  intro d _ hd cstar κ hcstar hκ
  obtain ⟨cb, hcb, H⟩ := cellWeights_childMoments hd hcstar hκ
  refine ⟨cb, hcb, fun cT hcT ε₀ δcnt CX hε hδ hCX Nstar aStar s₀ hN hs₀ ↦ ?_⟩
  obtain ⟨E₀, H⟩ := H cT hcT ε₀ δcnt CX hε hδ hCX Nstar aStar s₀ hN hs₀
  refine ⟨E₀, fun Estar N D hE h1 h2 hD ↦ ?_⟩
  obtain ⟨Cfr, hCfr, H⟩ := H Estar N D hE h1 h2 hD
  obtain ⟨Cm, -, HI⟩ := exists_loc_insert_of_weight hd hcstar hκ ⟨hcT.1, hcT.2.trans hcb.2⟩ hε hδ
    hCX Nstar aStar hs₀ Estar N D
  refine ⟨max Cfr Cm, hCfr.trans (le_max_left _ _), fun Ct hCt ↦ ?_⟩
  obtain ⟨c₀, hc₀, H⟩ := HI Ct ((le_max_right _ _).trans hCt) Unit _
    (H Ct ((le_max_left _ _).trans hCt))
  obtain ⟨C, hC, H⟩ := H ()
  refine ⟨C, c₀, hC, hc₀, fun c hc ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H c hc
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ p hr M hM hR n e e' he he' r b hb hmono z L' hL'def hL' hz h rs V
  obtain ⟨hw, hwm, hw1⟩ := locWeight_spec hcstar ⟨hr.1, hr.2.1.trans hγ₀.2⟩ M hM hR he he'
    hr.2.2.1 hmono hL' hL'def z
  exact H γ p hr M hM hR n r b hb z L' hL'def hL' hz _ hw hwm hw1

/-- Insertion in the original range. -/
theorem exists_loc_insert_of_if (hwc : Interfaces.WeightedChildrenStmt) :
    ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ cstar κ : ℝ, cstar ∈ Set.Ioc 0 (3 / 2) →
      κ ∈ Set.Ioo (2 / 3) 1 →
    ∃ cb : ℝ, cb ∈ Set.Ioc 0 1 ∧ ∀ cT ∈ Set.Ioc (0 : ℝ) cb,
    ∀ ε₀ δcnt CX : ℝ, ε₀ ∈ Set.Ioc 0 (1 / 4) → δcnt ∈ Set.Ioc 0 1 → 1 ≤ CX →
    ∀ (Nstar aStar : ℕ) (s₀ : ℝ), 1 ≤ Nstar → s₀ ∈ Set.Ioc 0 (1 / 32) →
    ∃ E₀ : ℝ, ∀ (Estar : ℝ) (N D : ℕ), E₀ ≤ Estar →
      Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
      max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
      2 ^ 12 * N ≤ D →
    ∃ Cfr : ℝ, 1 ≤ Cfr ∧ ∀ Ct : ℝ, Cfr ≤ Ct →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), 1 ≤ b →
      AlmostMonotone M n e e' p κ r 2 b →
    ∀ (z : Fin d → ℤ) (L' : ℤ), L' = residueScale n (blockLength κ M.gamma) r b →
    ∀ (hL' : n + 2 ≤ L') (hz : ∀ k, (3 : ℤ) ^ (L' - 2 - n).toNat ∣ z k),
      let h := (blockLength κ M.gamma).toNat
      let rs := rStar cT cstar M.gamma h
      let V := TwoLevel.rootWindow n L' z hL' hz
    ∀ T : Finset ℤ, IsMarkedScales h T → (∀ a : ℕ, a ≤ b → residueScale n h r a ∈ T) →
    ∀ (Y : (ℤ → ShellField d) → ℝ≥0∞) (Θ : ℝ), 0 ≤ Θ → AEMeasurable Y M.P.toMeasure →
      (∀ y ∈ cellIndex d 0 h,
        HasLocExpansion (completedLaw M) (outsideSigma M (childWindow h V y))
          (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T (childWindow h V y) L')
          (rootError M.nu M.gamma (sigmaBar M) (childWindow h V y) L' s₀ rs) CX
          (radiusProfile Ct p M.gamma rs) (D - 3 * N) aStar (ENNReal.ofReal (8 * p)) Y
          (ENNReal.ofReal Θ)) →
      ∫⁻ ω, (1 + locWeight M n e e' p hL' z ω) * Y ω ∂M.P.toMeasure ≤
        ENNReal.ofReal (C * Θ) := by
  have _ := hwc
  intro d _ hd cstar κ hcstar hκ
  rcases exists_loc_insert_of_one_le d hd cstar κ hcstar hκ with ⟨cb, hcb, hlater⟩
  refine ⟨cb, hcb, ?_⟩
  intro cT hcT ε₀ δcnt CX hε hδ hCX Nstar aStar s₀ hN hs₀
  rcases hlater cT hcT ε₀ δcnt CX hε hδ hCX Nstar aStar s₀ hN hs₀ with ⟨E₀, hE₀⟩
  refine ⟨E₀, ?_⟩
  intro Estar N D hE h1 h2 hD
  rcases hE₀ Estar N D hE h1 h2 hD with ⟨Cfr, hCfr, hfr⟩
  refine ⟨Cfr, hCfr, ?_⟩
  intro Ct hCt
  rcases hfr Ct hCt with ⟨C, c₀, hC, hc₀, hsmall⟩
  refine ⟨C, c₀, hC, hc₀, ?_⟩
  intro c hc
  rcases hsmall c hc with ⟨γ₀, hγ₀, hins⟩
  exact ⟨γ₀, hγ₀, fun γ p hr ↦ hins γ p (admissibleRange_subset_pressureRange κ c γ₀ hr)⟩

end AnomalousScaling.LocalStability
