module

public import AnomalousScaling.LocalStability.Defs.Choices
import AnomalousScaling.FirstOrder.OneShell12.ReductionWeighted
import AnomalousScaling.LocalStability.Collar.Insert
import AnomalousScaling.Proof.Recurrence.Observations
import AnomalousScaling.TwoLevel.WindowAB.CubicMaximum
import AnomalousScaling.Weighted.Split.CountMoment
import Algsuperdiff.Section3.Provider.Orlicz.TwoTermCalculus

/-!
# The class of `C₁`-weights contains the weight one and the weights of the cell vectors

AZ, Definition 14.1(a) (`sections/14-increments.tex:11`). The class
`LocalStability.boundedWeights P cstar C₁` of all `C₁`-weights at the choice `P` of the parameters
of Section 8 contains, for a suitable `C₁` and in the range of the exponents, the constant `1` and
the weights of the cell vectors. This holds for all choices of the filter `choices`, so for the
common choice of Lemmas 14.8–14.12 (`AnomalousScaling.exists_common_choice`).

The bounds for the constant `1` are `E[Y^p] ≤ 𝔫_q(Y)^p` for a variable `Y` with an expansion, by the
triangle inequality in `L^p`, Hölder's inequality and the moments of the pure factors.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Weighted
open scoped ENNReal

namespace AnomalousScaling

/-- `E[Y^p] ≤ 𝔫_{4p}(Y)^p` for a variable with an expansion whose pure factors have the moment
bounds `‖Y^ι‖_{4p} ≤ 𝔱(ι)`. -/
theorem Root.Algebra.Expansion.lintegral_rpow_le_norm_rpow {Ω Atom ι : Type*}
    {m : MeasurableSpace Ω} [Countable ι] {μ : @Measure Ω m} [@IsProbabilityMeasure Ω m μ]
    {out : MeasurableSpace Ω} (hout : out ≤ m) {cnt : Ω → ℝ≥0∞} {err : Atom × ℕ → Ω → ℝ≥0∞}
    {Y : Ω → ℝ≥0∞} (E : Root.Algebra.Expansion (m := m) ι μ out cnt err Y)
    (hZ : ∀ α, Measurable[m] ((E.index α).eval cnt err)) {CX : ℝ} {ρ : ℕ → ℝ≥0∞} {p : ℝ}
    (hp : 1 ≤ p)
    (hmom : ∀ α, eLpNorm ((E.index α).eval cnt err) (ENNReal.ofReal (4 * p)) μ ≤
      (E.index α).profile CX ρ) :
    ∫⁻ ω, Y ω ^ p ∂μ ≤ E.norm CX ρ (ENNReal.ofReal (4 * p)) ^ p := by
  let : MeasurableSpace Ω := m
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hF : ∀ α, Measurable[m] (E.coeff α) := fun α ↦ (E.measurable_coeff α).mono hout le_rfl
  have hG : ∀ α, Measurable[m] fun ω ↦ E.coeff α ω * (E.index α).eval cnt err ω :=
    fun α ↦ (hF α).mul (hZ α)
  have hn : ∀ q : ℝ, 0 < q → ∀ f : Ω → ℝ≥0∞, Measurable[m] f →
      eLpNorm f (ENNReal.ofReal q) μ = (∫⁻ ω, f ω ^ q ∂μ) ^ (1 / q) := fun q hq f hf ↦ by
    simpa only [enorm_eq_self, ENNReal.toReal_ofReal hq.le] using
      eLpNorm_eq_lintegral_rpow_enorm_toReal (p := ENNReal.ofReal q)
        (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top hf.aestronglyMeasurable
  have hsum := TwoLevel.windowAB_eLpNorm_tsum_le (μ := μ) hG (q := ENNReal.ofReal p)
    (ENNReal.one_le_ofReal.2 hp) ENNReal.ofReal_ne_top
  have hterm : ∀ α, eLpNorm (fun ω ↦ E.coeff α ω * (E.index α).eval cnt err ω)
      (ENNReal.ofReal p) μ ≤
      (E.index α).profile CX ρ * eLpNorm (E.coeff α) (ENNReal.ofReal (4 * p)) μ := fun α ↦ by
    have h2 : 0 < 2 * p := by positivity
    have hmono : ∀ f : Ω → ℝ≥0∞, Measurable[m] f → eLpNorm f (ENNReal.ofReal (2 * p)) μ ≤
        eLpNorm f (ENNReal.ofReal (4 * p)) μ := fun f _ ↦
      eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (by linarith only [hp0]))
    have h := ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr (p := p) (q := 2 * p) (r := 2 * p) hp0
      (by linarith only [hp0]) (by field_simp; norm_num) μ (hF α).aemeasurable (hZ α).aemeasurable
    rw [hn p hp0 _ (hG α)]
    refine h.trans ?_
    rw [← hn _ h2 _ (hF α), ← hn _ h2 _ (hZ α), mul_comm]
    exact mul_le_mul' ((hmono _ (hZ α)).trans (hmom α)) (hmono _ (hF α))
  have hall := hsum.trans (ENNReal.tsum_le_tsum hterm)
  rw [hn p hp0 _ (Measurable.tsum hG)] at hall
  calc
    _ ≤ ∫⁻ ω, (∑' α, E.coeff α ω * (E.index α).eval cnt err ω) ^ p ∂μ :=
      lintegral_mono_ae (E.dominates.mono fun ω hω ↦ ENNReal.rpow_le_rpow hω hp0.le)
    _ = ((∫⁻ ω, (∑' α, E.coeff α ω * (E.index α).eval cnt err ω) ^ p ∂μ) ^ (1 / p)) ^ p := by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    _ ≤ _ := ENNReal.rpow_le_rpow hall hp0.le

namespace LocalStability

variable {d : ℕ} [NeZero d] {κ : ℝ}

/-- The two bounds are monotone in the constant. -/
theorem RootBound.mono {P : ExpansionParams} {cstar : ℝ} {M : ABKModel d} {p : ℝ} {n : ℤ}
    {r : Fin (blockLength κ M.gamma).toNat} {b : ℕ} {z : Fin d → ℤ}
    {w : (ℤ → ShellField d) → ℝ≥0∞} {C C' : ℝ} (h : RootBound P cstar M p n r b z w C)
    (hC : C ≤ C') (hp : 0 ≤ p) : RootBound P cstar M p n r b z w C' :=
  fun l hl' hl hz T cV hT hr ι _ Y E hE ↦ (h l hl' hl hz T cV hT hr ι Y E hE).trans
    (ENNReal.rpow_le_rpow (mul_le_mul_left (ENNReal.ofReal_le_ofReal hC) _) hp)

theorem ChildBound.mono {P : ExpansionParams} {cstar : ℝ} {M : ABKModel d} {p : ℝ} {n : ℤ}
    {r : Fin (blockLength κ M.gamma).toNat} {b : ℕ} {z : Fin d → ℤ}
    {w : (ℤ → ShellField d) → ℝ≥0∞} {C C' : ℝ} (h : ChildBound P cstar M p n r b z w C)
    (hC : C ≤ C') (hp : 0 ≤ p) : ChildBound P cstar M p n r b z w C' :=
  fun l hl' hl hz T hT hTa Y Θ hΘ hY hE ↦ (h l hl' hl hz T hT hTa Y Θ hΘ hY hE).trans
    (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC hΘ)) hp)

/-- The two bounds for the constant weight `1`, with the constant `1`. -/
private theorem eventually_one_bounds (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar)
    (hκ : 2 / 3 < κ) (Nstar : ℕ) :
    ∀ᶠ P in choices d cstar κ Nstar, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256), ∀ {c γ p : ℝ}, c ≤ 1 →
      (γ, p) ∈ pressureRange κ c γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ) (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ) (z : Fin d → ℤ),
        RootBound P cstar M p n r b z (fun _ ↦ 1) 1 ∧
          ChildBound P cstar M p n r b z (fun _ ↦ 1) 1 := by
  refine ⟨1, ⟨one_pos, le_rfl⟩, fun cT hcT ε₀ δcnt CX hε hδ hCX _ s₀ hs hs' ↦ ⟨0, 0,
    fun Estar N D _ _ _ hD ↦ ?_⟩⟩
  obtain ⟨Cfr, γ₀, hCfr, hγ₀, H⟩ := exists_eLpNorm_pureFactor_le_profile_of_one_le d hd hcstar hκ
    ⟨hs, (hs'.trans_le (min_le_left _ _)).le⟩ ⟨hε.1, hε.2.trans (by norm_num)⟩ hδ
    (zero_le_one.trans hCX) D 32
  refine ⟨Cfr, hCfr, fun Ct hCt ↦ ⟨γ₀, hγ₀, fun {c γ p} hc hr M hM hR n r b z ↦ ?_⟩⟩
  obtain rfl : M.gamma = γ := hM.1
  have hp : 1 ≤ p := hr.2.2.1
  have hmeas := fun (h : ℕ) (T : Finset ℤ) (V : Window d) {cV : ℤ} (hcV : V.scale ≤ cV)
      (i : Root.Algebra.PureIndex RootAtom) ↦
    (measurable_pureFactor M M.nu_pos M.gamma (σbar := sigmaBar M)
      (fun l ↦ Provider.Orlicz.sigmaBar_pos M l) CX δcnt ε₀ h T V hcV s₀ (rStar cT cstar M.gamma h)
      i).mono (sigmaLE_le_completedSigma M _ _) le_rfl
  have hq : (4 : ℝ) * p ≤ 16 * ((D : ℝ) + 3) * p := by
    have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    exact mul_le_mul_of_nonneg_right (by linarith only [hD0]) (zero_le_one.trans hp)
  refine ⟨fun l hl' hl hz ↦ ?_, fun l hl' hl hz ↦ ?_⟩
  · intro h V rs T cV hT hroot ι _ Y E hE
    simp only [mul_one, ENNReal.ofReal_one, one_mul]
    refine (E.lintegral_rpow_le_norm_rpow (outsideSigma_le_completedSigma M _)
      (fun α ↦ hmeas h T V hroot.1 _) hp fun α ↦
        H hc hr M hM hR hcT.1 hCt h T V hroot.1 _ (hE α).1 (hE α).2.1).trans ?_
    exact ENNReal.rpow_le_rpow (E.norm_mono _ _ (ENNReal.ofReal_le_ofReal hq))
      (zero_le_one.trans hp)
  · intro h rs V T hT hTa Y Θ hΘ hY hexp
    simp only [mul_one, one_mul]
    obtain ⟨ι, hι, E, hE, hn⟩ := hexp 0 (Proof.recurrence_zero_mem_cellIndex d 0 h)
    have hcV : (Weighted.childWindow h V 0).scale ≤ l := sub_le_self l (Int.natCast_nonneg h)
    refine (E.lintegral_rpow_le_norm_rpow (outsideSigma_le_completedSigma M _)
      (fun α ↦ hmeas h T _ hcV _) hp fun α ↦
        H hc hr M hM hR hcT.1 hCt h T _ hcV _ ((hE α).1.trans (Nat.sub_le _ _)) (hE α).2.1).trans ?_
    exact ENNReal.rpow_le_rpow ((E.norm_mono _ _
      (ENNReal.ofReal_le_ofReal (by linarith only [hp]))).trans hn) (zero_le_one.trans hp)

/-- **The class of the `C₁`-weights is not empty.** For all choices `P` of the filter `choices` there
are `C₁ ≥ 1` and `c₀`, and for `c ≤ c₀` a threshold `γ₀`, such that in the range of the exponents the
class of all `C₁`-weights at `P` contains the constant `1`, at every window, and the weights of the
cell vectors, at every window where they are defined (`cellWeights`, the steps `b` with
`𝓗_2(b)`). -/
theorem eventually_mem_boundedWeights (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hκ : 2 / 3 < κ ∧ κ < 1) {Nstar : ℕ} (hN : 1 ≤ Nstar) :
    ∀ᶠ P in choices d cstar κ Nstar, ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1,
      ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ γ p : ℝ, (γ, p) ∈ pressureRange κ c γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ) (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ) (z : Fin d → ℤ),
        (fun _ ↦ 1) ∈ boundedWeights P cstar C₁ M p n r b z ∧
          cellWeights d κ M p n r b z ⊆ boundedWeights P cstar C₁ M p n r b z := by
  filter_upwards [eventually_one_bounds hd hcstar.1 hκ.1 Nstar,
    (FirstOrder.cellWeights_rootMoments hd hcstar hκ).eventually cstar hN,
    (cellWeights_childMoments hd hcstar hκ).eventually cstar hN] with P h1 hr hch
  obtain ⟨γ₁, hγ₁, h1⟩ := h1
  obtain ⟨c₂, hc₂, hr⟩ := hr
  obtain ⟨c₃, hc₃, hch⟩ := hch
  obtain ⟨C₂, hC₂, hr⟩ := hr ()
  obtain ⟨C₃, hC₃, hch⟩ := hch ()
  refine ⟨max C₂ C₃, hC₂.trans (le_max_left _ _), min c₂ c₃,
    ⟨lt_min hc₂.1 hc₃.1, (min_le_left _ _).trans hc₂.2⟩, fun c hc ↦ ?_⟩
  obtain ⟨γ₂, hγ₂, hr⟩ := hr c ⟨hc.1, hc.2.trans (min_le_left _ _)⟩
  obtain ⟨γ₃, hγ₃, hch⟩ := hch c ⟨hc.1, hc.2.trans (min_le_right _ _)⟩
  refine ⟨min γ₁ (min γ₂ γ₃), ⟨lt_min hγ₁.1 (lt_min hγ₂.1 hγ₃.1), (min_le_left _ _).trans hγ₁.2⟩,
    fun γ p hrange M hM hR n r b z ↦ ?_⟩
  obtain ⟨hγ, hγle, hp⟩ := hrange
  simp only [le_min_iff] at hγle
  have hp0 : 0 ≤ p := zero_le_one.trans hp.1
  constructor
  · obtain ⟨ha, hb⟩ := h1 (hc.2.trans ((min_le_left _ _).trans hc₂.2)) ⟨hγ, hγle.1, hp⟩ M hM hR n r
      b z
    have hC : (1 : ℝ) ≤ max C₂ C₃ := hC₂.trans (le_max_left _ _)
    exact ⟨measurable_const, by simp, ha.mono hC hp0, fun _ ↦ hb.mono hC hp0⟩
  · intro w hw
    have hroot := hr γ p ⟨hγ, hγle.2.1, hp⟩ M hM hR n r b z w hw
    have hchild := fun hb ↦ hch γ p ⟨hγ, hγle.2.2, hp⟩ M hM hR n r b hb z w hw
    obtain ⟨e, e', he, he', hmono, l, hl, rfl, rfl⟩ := hw
    obtain ⟨-, hwm, hw1⟩ := locWeight_spec hcstar ⟨hγ, hγle.1.trans hγ₁.2⟩ M hM hR he he' hp.1
      hmono hl rfl z
    exact ⟨hwm, hw1, hroot.mono (le_max_left _ _) hp0,
      fun hb ↦ (hchild hb).mono (le_max_right _ _) hp0⟩

end LocalStability

end AnomalousScaling
