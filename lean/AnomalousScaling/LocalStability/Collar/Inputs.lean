module

import AnomalousScaling.Ext.Roots.Profile
public import AnomalousScaling.LocalStability.Collar.Expansion
public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.TwoLevel.Defs.Admissible
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import AnomalousScaling.Root.CountBC.Terminal

/-!
# The inputs of the collar bounds

Step 1 of the proof of AZ Lemma `l.loc.collar` (`sections/12-local-stability.tex:424-430`):

* variables admissible at `(v, L')` in the sense of Definition `d.two.level` have there
  expansions of degree at most `D / 16` and rate at most two, as their sixteenth powers are
  admissible and `a_* = 32`;
* by Lemma `l.root.count`(b) with the rate one, `e^{C_X 𝒳}`, `𝒳` the count of the root
  `(V, L)`, has at `(v, L')` an expansion of degree at most `N` and rate at most one.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

private theorem collar_diag_index {Ω Atom ι : Type*} {m : MeasurableSpace Ω} [Countable ι]
    {μ : @Measure Ω m} {outside : MeasurableSpace Ω} {countExp : Ω → ℝ≥0∞}
    {error : Atom × ℕ → Ω → ℝ≥0∞} {Y : Ω → ℝ≥0∞}
    (E : Expansion (m := m) ι μ outside countExp error Y) (α : ι) (n : ℕ) :
    ∃ β : Expansion.PowerIndex ι n,
      ((E.power n).index β).factors.length = (n + 1) * (E.index α).factors.length ∧
        ((E.power n).index β).rate = (n + 1) * (E.index α).rate := by
  induction n with
  | zero =>
    refine ⟨α, ?_, ?_⟩
    · change (E.index α).factors.length = (0 + 1) * (E.index α).factors.length
      omega
    · change (E.index α).rate = (0 + 1) * (E.index α).rate
      omega
  | succ n ih =>
    obtain ⟨β, h1, h2⟩ := ih
    refine ⟨(β, α), ?_, ?_⟩
    · change (((E.power n).index β).append (E.index α)).factors.length =
        (n + 1 + 1) * (E.index α).factors.length
      simp only [PureIndex.append, List.length_append, h1]
      ring
    · change (((E.power n).index β).append (E.index α)).rate = (n + 1 + 1) * (E.index α).rate
      simp only [PureIndex.append, h2]
      ring

/-- Admissibility in the sense of Definition `d.two.level` with a rate `a ≤ a_* = 32`: degree at
most `D / 16` and rate at most two. -/
theorem collar_hasLocExpansion_of_admissible [NeZero d] {M : ABKModel d} {CX δcnt ε₀ : ℝ}
    {h : ℕ} {T : Finset ℤ} {V : Window d} {cV : ℤ} {s₀ rs Ct p : ℝ} {D a : ℕ}
    {Y : (ℤ → ShellField d) → ℝ≥0∞} {B : ℝ≥0∞ → ℝ≥0∞}
    (hY : TwoLevel.IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p D a Y B) (ha : a ≤ 32)
    (q : ℝ≥0∞) :
    HasLocExpansion (completedLaw M) (outsideSigma M V)
      (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T V cV)
      (rootError M.nu M.gamma (sigmaBar M) V cV s₀ rs) CX (radiusProfile Ct p M.gamma rs)
      (D / 16) 2 q Y (B q) := by
  obtain ⟨-, ι, hι, E, hE, hE16, hn⟩ := hY
  refine ⟨ι, hι, E, fun α ↦ ?_, hn q⟩
  obtain ⟨β, hlen, hrate⟩ := collar_diag_index E α 15
  obtain ⟨h1, h2, -⟩ := hE16 β
  rw [hlen] at h1
  rw [hrate] at h2
  exact ⟨by omega, by omega, (hE α).2.2⟩

/-- `e^{C_X 𝒳_{V₀}}`, with the cutoff `c`, expanded at the root `(V₁, c_{V₀})` of a child:
degree at most `N`, rate at most one, norm at most `4 e^{C_X} (1 + 4 e^{C_X})`. -/
theorem exists_collar_count_of_one_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) {ε₀ δcnt CX : ℝ}
    (hε : ε₀ ∈ Set.Ioc 0 (1 / 4)) (hδ : δcnt ∈ Set.Ioc 0 1) (hCX : 1 ≤ CX) (Nstar : ℕ)
    (hN : 1 ≤ Nstar) {s₀ Estar : ℝ} {N D : ℕ} (hE : (Nstar : ℝ) * CX ≤ Estar)
    (h1 : Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3)
    (h2 : max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4)
    (hND : N ≤ D) {cT Ct : ℝ} (hcT : cT ∈ Set.Ioc 0 1) (hCt : 1 ≤ Ct) :
    ∃ cr ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 cr, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ γ p : ℝ, (0 < γ ∧ γ ≤ γ₀ ∧ 1 ≤ p ∧
        p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ))) →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ h : ℕ, (h : ℤ) = blockLength κ γ → ∀ T : Finset ℤ, IsMarkedScales h T →
      ∀ V₀ V₁ : Window d, V₀.rot = V₁.rot → V₀.scale ∈ T → V₁.scale ∈ T →
      V₁.centre ∈ cube V₀.centre (V₀.scale - 2) → V₁.scale = V₀.scale - h →
      ∀ cutoff : ℤ, V₀.scale ≤ cutoff → ∀ q : ℝ, 1 ≤ q → 4 * q ≤ cr / (γ * (h : ℝ) ^ 2) →
        HasLocExpansion (completedLaw M) (outsideSigma M V₁)
          (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T V₁ V₀.scale)
          (rootError M.nu γ (sigmaBar M) V₁ V₀.scale s₀ (rStar cT cstar γ h)) CX
          (radiusProfile Ct p γ (rStar cT cstar γ h)) N 1 (ENNReal.ofReal q)
          (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T V₀ cutoff)
          (ENNReal.ofReal (4 * Real.exp CX * (1 + 4 * Real.exp CX))) := by
  obtain ⟨cε, -, H⟩ := exists_count_terminal d hd hcstar
  obtain ⟨cr, hcr, H⟩ := H hκ hε hδ hCX Nstar 1 1 le_rfl (s₀ := s₀) (Estar := Estar) (N := N)
    (D := D) (by rwa [Nat.cast_one, mul_one]) h1 h2 hND cT hcT Ct hCt
  refine ⟨cr, hcr, fun c hc ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H c hc
  obtain ⟨γ₁, hγ₁, H₁⟩ := exists_orderOne_threshold hκ.1 hcstar.1 hc.1
  let γ₂ : ℝ := ((4 : ℝ) ^ N)⁻¹
  have hγ₂ : 0 < γ₂ := inv_pos.2 (by positivity)
  refine ⟨min γ₀ (min γ₁ γ₂), ⟨lt_min hγ₀.1 (lt_min hγ₁ hγ₂), (min_le_left ..).trans hγ₀.2⟩,
    fun γ p hr M hM hR h hh T hT V₀ V₁ hrot h0 h1T hcentre hscale cutoff hcut q hq hq' ↦ ?_⟩
  have hγ₀' := hr.2.1.trans (min_le_left ..)
  obtain ⟨h₂, hprofile⟩ := H₁ γ p hr.1 (hr.2.1.trans ((min_le_right ..).trans (min_le_left ..))) hr.2.2.1
  have hr' : (γ, max p 2) ∈ admissibleRange κ c γ₀ :=
    ⟨hr.1, hγ₀', le_max_right _ _, max_le hr.2.2.2 h₂⟩
  have hgap : V₀.scale - V₁.scale = h := by omega
  have hq4 : 1 ≤ 4 * q := by linarith only [hq]
  have hgN : V₀.scale - V₁.scale ≤ (Nstar : ℤ) * h := by
    rw [hgap]
    exact le_mul_of_one_le_left (Int.natCast_nonneg _) (by exact_mod_cast hN)
  obtain ⟨O, hOm, -, hOn, -, hmain⟩ := H hr' M hM hR hh hT hrot h0 h1T hcentre hgap.ge hgN hcut
    (a := 1) le_rfl hq4 hq'
  obtain ⟨hdom, ι, ι', hι, hι', E, hE, hEn, _⟩ := hmain
  have hγ1 : γ ≤ 1 := hγ₀'.trans (hγ₀.2.trans (by norm_num))
  have hA : ((1 : ℕ) : ℝ) * CX = CX := by rw [Nat.cast_one, one_mul]
  rw [hA] at hOn
  set μ := completedLaw M
  set outside := outsideSigma M V₁ with houtside
  set countExp := rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T V₁ V₀.scale
  set error := rootError M.nu γ (sigmaBar M) V₁ V₀.scale s₀ (rStar cT cstar γ h)
  set profile := radiusProfile Ct p γ (rStar cT cstar γ h)
  have hout : outside ≤ completedSigma M := outsideSigma_le_completedSigma M V₁
  set X : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp (CX * O ω)) with hX
  have hXm : Measurable[outside] X :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((hOm.mono inf_le_left le_rfl).const_mul CX))
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.2 hq
  have h2q : 2 * ENNReal.ofReal q = ENNReal.ofReal (2 * q) := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  have h4q : 2 * ENNReal.ofReal (2 * q) = ENNReal.ofReal (4 * q) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
    congr 1
    ring
  have h2q1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * q) := ENNReal.one_le_ofReal.2 (by linarith only [hq])
  have h4q0 : ENNReal.ofReal (4 * q) ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith only [hq])).ne'
  have hXn : eLpNorm X (ENNReal.ofReal (4 * q)) μ ≤ ENNReal.ofReal (2 * Real.exp CX) := by
    refine le_of_eq_of_le (eLpNorm_congr_enorm_ae
      (hXm.mono hout le_rfl).aestronglyMeasurable
      (g := fun ω ↦ Real.exp (CX * O ω)) ?_ (ae_of_all _ fun ω ↦ ?_)) hOn
    · exact (Real.measurable_exp.comp (((hOm.mono inf_le_left le_rfl).mono hout le_rfl).const_mul
        CX)).aestronglyMeasurable
    · rw [enorm_eq_self, hX, Real.enorm_of_nonneg (Real.exp_nonneg _)]
  have h24 : ENNReal.ofReal (2 * q) ≤ ENNReal.ofReal (4 * q) :=
    ENNReal.ofReal_le_ofReal (by linarith only [hq])
  have hXexp : HasLocExpansion μ outside countExp error CX profile 0 0 (ENNReal.ofReal (4 * q)) X
      (ENNReal.ofReal (2 * Real.exp CX)) := HasLocExpansion.of_outside hXm hXn
  have hcount : HasLocExpansion μ outside countExp error CX profile 0 1 (ENNReal.ofReal (4 * q))
      countExp (4 * ENNReal.ofReal (Real.exp CX)) := by
    have h := HasLocExpansion.pure (μ := μ) (outside := outside) (countExp := countExp)
      (error := error) (CX := CX) (profile := profile) (deg := 0) (rate := 1)
      (q := ENNReal.ofReal (4 * q)) ⟨1, []⟩
      ⟨le_rfl, le_rfl, fun j hj ↦ absurd hj List.not_mem_nil⟩ h4q0
    have he : (⟨1, []⟩ : PureIndex RootAtom).eval countExp error = countExp := by
      funext ω
      simp [PureIndex.eval]
    have hp : (⟨1, []⟩ : PureIndex RootAtom).profile CX profile =
        4 * ENNReal.ofReal (Real.exp CX) := by
      simp [PureIndex.profile]
    rwa [he, hp] at h
  let : Countable ι := hι
  have hnorm : E.norm CX profile (2 * ENNReal.ofReal q) ≤ 1 := by
    refine (E.norm_le_pow_mul_norm_of_profile CX (K := 4) (N := N) (by norm_num)
      (hprofile h hh cT hcT.1.le hcT.2 Ct hCt)
      (fun i ↦ ⟨Nat.eq_zero_of_le_zero (hE i).1.2.1, (hE i).1.1, (hE i).1.2.2⟩) _).trans ?_
    refine (mul_le_mul' le_rfl (hEn _ (h2q ▸ h2q1) (h2q ▸ ENNReal.ofReal_ne_top))).trans ?_
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 4),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_one.2
    have hpow : γ ^ 10 ≤ γ := by
      rw [show (10 : ℕ) = 9 + 1 by rfl, pow_succ]
      exact mul_le_of_le_one_left hr.1.le (pow_le_one₀ hr.1.le hγ1)
    have hγ₂' : γ ≤ γ₂ := hr.2.1.trans ((min_le_right ..).trans (min_le_right ..))
    exact (mul_le_mul_of_nonneg_left (hpow.trans hγ₂') (by positivity)).trans_eq
      (mul_inv_cancel₀ (by positivity))
  have hY : HasLocExpansion μ outside countExp error CX profile N 0 (2 * ENNReal.ofReal q)
      (fun ω ↦ 1 + _) (1 + 1) :=
    ((HasLocExpansion.const (1 : ℝ≥0∞) (h2q ▸ (zero_lt_one.trans_le h2q1).ne')).mono
      (ae_of_all _ fun _ ↦ le_rfl) (Nat.zero_le _) le_rfl le_rfl le_rfl).add
      ⟨ι, hι, E, fun α ↦ (hE α).1, hnorm⟩
  have hZ : HasLocExpansion μ outside countExp error CX profile 0 1 (2 * ENNReal.ofReal q)
      (fun ω ↦ X ω + X ω * countExp ω) (ENNReal.ofReal (2 * Real.exp CX) +
        ENNReal.ofReal (2 * Real.exp CX) * (4 * ENNReal.ofReal (Real.exp CX))) := by
    rw [h2q]
    refine (hXexp.mono (ae_of_all _ fun _ ↦ le_rfl) le_rfl zero_le_one h24 le_rfl).add ?_
    exact HasLocExpansion.mul hout h2q1 ENNReal.ofReal_ne_top (h4q.symm ▸ hXexp)
      (h4q.symm ▸ hcount)
  have hprod := HasLocExpansion.mul hout hq1 ENNReal.ofReal_ne_top hY hZ
  refine hprod.mono (hdom.mono fun ω hω ↦
    (pow_one _).ge.trans (hω.trans (mul_le_mul' le_rfl ?_))) (by omega) le_rfl le_rfl
    (le_of_eq ?_)
  · have hg : (0 : ℝ) ≤ ((V₀.scale - V₁.scale : ℤ) : ℝ) := by
      rw [hgap]
      exact_mod_cast Nat.zero_le h
    rw [hA, pow_one]
    exact add_le_add le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg hδ.1.le hg))
        (zero_le_one.trans hCX)))) le_rfl)
  · have he := Real.exp_nonneg CX
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one zero_le_one,
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring

/-- The order-two specialization. -/
theorem exists_collar_count (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) {ε₀ δcnt CX : ℝ}
    (hε : ε₀ ∈ Set.Ioc 0 (1 / 4)) (hδ : δcnt ∈ Set.Ioc 0 1) (hCX : 1 ≤ CX) (Nstar : ℕ)
    (hN : 1 ≤ Nstar) {s₀ Estar : ℝ} {N D : ℕ} (hE : (Nstar : ℝ) * CX ≤ Estar)
    (h1 : Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3)
    (h2 : max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4)
    (hND : N ≤ D) {cT Ct : ℝ} (hcT : cT ∈ Set.Ioc 0 1) (hCt : 1 ≤ Ct) :
    ∃ cr ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 cr, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ h : ℕ, (h : ℤ) = blockLength κ γ → ∀ T : Finset ℤ, IsMarkedScales h T →
      ∀ V₀ V₁ : Window d, V₀.rot = V₁.rot → V₀.scale ∈ T → V₁.scale ∈ T →
      V₁.centre ∈ cube V₀.centre (V₀.scale - 2) → V₁.scale = V₀.scale - h →
      ∀ cutoff : ℤ, V₀.scale ≤ cutoff → ∀ q : ℝ, 1 ≤ q → 4 * q ≤ cr / (γ * (h : ℝ) ^ 2) →
        HasLocExpansion (completedLaw M) (outsideSigma M V₁)
          (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T V₁ V₀.scale)
          (rootError M.nu γ (sigmaBar M) V₁ V₀.scale s₀ (rStar cT cstar γ h)) CX
          (radiusProfile Ct p γ (rStar cT cstar γ h)) N 1 (ENNReal.ofReal q)
          (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T V₀ cutoff)
          (ENNReal.ofReal (4 * Real.exp CX * (1 + 4 * Real.exp CX))) := by
  have H := exists_collar_count_of_one_le
    d hd hcstar hκ hε hδ hCX Nstar hN hE h1 h2 hND hcT hCt
  revert H
  gcongr
  exact fun h ↦ ⟨h.1, h.2.1, one_le_two.trans h.2.2.1, h.2.2.2⟩

end AnomalousScaling.LocalStability
