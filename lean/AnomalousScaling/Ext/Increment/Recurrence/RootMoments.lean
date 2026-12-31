module

public import AnomalousScaling.Ext.Increment.Recurrence.WindowObservable
public import AnomalousScaling.Ext.Increment.Tree.Defs
public import AnomalousScaling.Ext.Increment.PointValues
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Weighted.Split.Rare
import AnomalousScaling.Ext.Increment.Recurrence.ObservableMeans
import AnomalousScaling.Ext.Increment.Recurrence.RobustMoment
import AnomalousScaling.Ext.Increment.Recurrence.TreeInputs
import AnomalousScaling.Ext.Increment.Tree.Pair
import AnomalousScaling.Ext.Increment.Tree.Root
import AnomalousScaling.FirstOrder.Mean.RootMoment
import AnomalousScaling.Root.Algebra.Calculus
import AnomalousScaling.Weighted.Split.CountMoment

/-!
# Weighted moments of the increment vectors

AZ, Lemma 14.17 (`sections/14-increments.tex:219-250`): (a) the weighted moments of `S'*_V` for an
expansion at a root, and (c) the moments of the increments of linear families of solutions; the
pointwise bound `𝖰'_V ≤ (d C_χ)^p S'*_V(a_l)` of part (b).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra AnomalousScaling.Weighted
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ} [NeZero d] {n : ℤ} {r : ℝ} {e' : Vec d} {V : Window d}

/-- **`𝖰'_V ≤ (d C_χ)^p S'*_V(a_l)`** for an unrotated window. -/
theorem incrementVector_average_le_obsMaximal (hd : 2 ≤ d) {ν : ℝ} (hν : 0 < ν) {z : Fin d → ℤ}
    (hrot : V.rot = 1) (hz : V.centre = latticePt n z) (hl : n + 2 ≤ V.scale)
    (ϑ : cube (0 : Vec d) 0) (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1))
    (he' : vecNorm e' = 1) {p : ℝ} (hp : 1 ≤ p) (σbar : ℤ → ℝ) (Cδ : ℝ) (ω : ℤ → ShellField d) :
    ENNReal.ofReal (cellAvg (cellIndex d n (V.scale - 2)) fun y ↦
      vecNorm (incrementVector hν n V.scale hl z (z + y) (by simp) ϑ r hr e' he' ω) ^ p) ≤
      ENNReal.ofReal (d * chiConstant d) ^ p *
        obsMaximal (incrementObservable n ϑ r e' p) σbar Cδ V (coeffField ν V.scale ω) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have ha : IsUniformlyElliptic V.carrier (coeffField ν V.scale ω) :=
    coeffField_isUniformlyElliptic hν _ ω (rotCube_isDomain V.rot.2 V.centre V.scale).2.1
  have hO := isWindowObservable_increment (h := 0) hd ϑ hr he' hp
  refine (incrementVector_average_le hd hν hrot hz hl ϑ hr he' hp ω ha
    (A := obsAffine (incrementObservable n ϑ r e' p) V (coeffField ν V.scale ω))
    fun ξ hξ ↦ ?_).trans ?_
  · rw [obsAffine_eq ha]
    exact le_iSup₂_of_le ξ hξ le_rfl
  · refine (mul_le_mul_right (hO.obsAffine_le_obsMaximal hp0 hl σbar Cδ _) _).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast]

/-- The increments of solutions `u_i` of finite sizes at most `N` have order-`p` moments at most
`d^p N^p S'*_V`. -/
theorem increment_remainder_average_le (hd : 2 ≤ d) (hl : n + 2 ≤ V.scale)
    (ϑ : cube (0 : Vec d) 0) (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1))
    (he' : vecNorm e' = 1) {p : ℝ} (hp : 1 ≤ p) {σbar : ℤ → ℝ} {Cδ : ℝ} {a : CoeffField d}
    {N : ℝ≥0∞} (hN : N ≠ ⊤) (u : Fin d → H1Function V.carrier) (g : Fin d → Vec d → Vec d)
    (hu : ∀ i, IsAdmissiblePair V a (u i) (g i))
    (hsize : ∀ i, normalizedSize σbar Cδ V.scale V.carrier (u i).toFun (g i) ≤ N)
    (v : cellIndex d n (V.scale - 2) → Vec d)
    (hv : ∀ (y : cellIndex d n (V.scale - 2)) i, ballIncrement r (latticePt n y + (3 : ℝ) ^ n • ϑ.1)
      (latticePt n y + (3 : ℝ) ^ n • ϑ.1 + r • e')
      (fun x ↦ (u i).toFun (matVecMul (V.rot : Mat d) (x + V.centre))) = ENNReal.ofReal |v y i|) :
    ENNReal.ofReal (cellAvg (cellIndex d n (V.scale - 2)) fun y ↦ vecNorm (v y) ^ p) ≤
      (d : ℝ≥0∞) ^ p * (N ^ p * obsMaximal (incrementObservable n ϑ r e' p) σbar Cδ V a) := by
  have hO := isWindowObservable_increment (h := 0) hd ϑ hr he' hp
  refine average_vecNorm_rpow_le hp v fun i ↦ ?_
  refine le_trans (le_of_eq ?_)
    (hO.le_obsMaximal (zero_lt_one.trans_le hp) hl (hu i) hN (hsize i))
  unfold incrementObservable
  simp only [hv]

/-- A variable with an expansion of finite norm is almost surely finite, if the pure factors have
the moments of their profiles. -/
private theorem ae_ne_top_of_norm_ne_top (M : ABKModel d) {CX δcnt ε₀ : ℝ} {h : ℕ} {T : Finset ℤ}
    {cV : ℤ} (hc : V.scale ≤ cV) {s₀ rs : ℝ} {ι : Type} [Countable ι]
    {Y : (ℤ → ShellField d) → ℝ≥0∞}
    (E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι Y)
    {P : ℕ → ℝ≥0∞} {q : ℝ≥0∞} (hq : 4 ≤ q)
    (hpure : ∀ α, eLpNorm ((E.index α).eval (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T V cV)
      (rootError M.nu M.gamma (sigmaBar M) V cV s₀ rs)) q (completedLaw M) ≤
        (E.index α).profile CX P) (hE : E.norm CX P q ≠ ⊤) :
    ∀ᵐ ω ∂completedLaw M, Y ω ≠ ⊤ := by
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  have hm (α : ι) := (measurable_pureFactor M M.nu_pos M.gamma
    (fun l ↦ (Annealed.sigmaBar M l).2) CX δcnt ε₀ h T V hc s₀ rs (E.index α)).mono
      (sigmaLE_le_completedSigma M _ _) le_rfl
  have hle := outsideSigma_le_completedSigma M V
  let F : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι
      fun ω ↦ ∑' α, E.coeff α ω * (E.index α).eval (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T
        V cV) (rootError M.nu M.gamma (sigmaBar M) V cV s₀ rs) ω :=
    { coeff := E.coeff, measurable_coeff := E.measurable_coeff, index := E.index
      dominates := ae_of_all _ fun _ ↦ le_rfl }
  have hF := Measurable.tsum (L := .unconditional ι) fun α ↦
    ((E.measurable_coeff α).mono hle le_rfl).mul (hm α)
  have h2 := (F.eLpNorm_two_le_norm_four hle CX P hF.aemeasurable hm fun α ↦
    (eLpNorm_le_eLpNorm_of_exponent_le hq).trans (hpure α)).trans (F.norm_mono CX P hq)
  have h3 := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    hF.aestronglyMeasurable).1 (h2.trans_lt hE.lt_top)
  simp only [enorm_eq_self, ENNReal.toReal_ofNat] at h3
  filter_upwards [E.dominates, ae_lt_top (hF.pow_const _) h3.ne] with ω h1 h2 h
  exact ((ENNReal.rpow_lt_top_iff_of_pos two_pos).1 h2).ne (top_le_iff.1 (h ▸ h1))

variable (d) in
/-- **AZ Lemma 14.17 (a), (c)**: at a scale `m_b` of a residue where `𝒟` is almost monotone, the
weighted moments of `S'*_V` and of the increments of the solutions of sizes at most `Y`. In (c) the
variable `Y` is almost surely finite when its norm is, and otherwise the bound is trivial. -/
theorem increment_root_moments (hd : 2 ≤ d) {cstar κ : ℝ} (hcstar : cstar ∈ Set.Ioc 0 (3 / 2))
    (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ Cδ₀ cb : ℝ, 1 ≤ Cδ₀ ∧ cb ∈ Set.Ioc 0 1 ∧
    ∀ Cδ : ℝ, Cδ₀ ≤ Cδ → ∀ cT ∈ Set.Ioc (0 : ℝ) cb,
    ∀ ε₀ δcnt CX : ℝ, ε₀ ∈ Set.Ioc 0 (1 / 4) → δcnt ∈ Set.Ioc 0 1 → 1 ≤ CX →
    ∀ (Nstar aStar : ℕ) (s₀ : ℝ), 1 ≤ Nstar → s₀ ∈ Set.Ioc 0 (1 / 32) →
    ∀ (Estar : ℝ) (N D : ℕ), splitRareExponent d CX aStar ≤ Estar →
      Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
      max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
      2 * N ≤ D →
    ∃ Cfr : ℝ, 1 ≤ Cfr ∧ ∀ Ct : ℝ, Cfr ≤ Ct →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ} (hp : (γ, p) ∈ admissibleRange κ c γ₀),
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ h : ℕ, (h : ℤ) = blockLength κ γ → ∀ (n : ℤ) (res : ℕ), res < h →
    ∀ (ϑ : cube (0 : Vec d) 0) {r : ℝ} (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1))
      {e' : Vec d} (he' : vecNorm e' = 1),
    let 𝒟 := incrementCellStructure M n r hr ϑ e' he' p hp.2.2.1
    let rs := rStar cT cstar γ h
    ENNReal.ofReal (1 / 2) ≤ 𝒟 ⟨n + 2, le_rfl⟩ →
    ∀ (b : ℕ) (hb : n + 2 ≤ residueScale n h res b), 𝒟 ⟨n + 2, le_rfl⟩ ≤ 2 * 𝒟 ⟨_, hb⟩ →
      (∀ (a : ℕ) (ha : n + 2 ≤ residueScale n h res a), a ≤ b → 𝒟 ⟨_, ha⟩ ≤ 2 * 𝒟 ⟨_, hb⟩) →
    ∀ V : Window d, V.scale = residueScale n h res b →
    ∀ (cV : ℤ) (T : Finset ℤ), IsRoot h Nstar V cV T → IsAdapted n h res b T →
    ∀ (ι : Type) [Countable ι] (Y : (ℤ → ShellField d) → ℝ≥0∞)
      (E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι Y),
      (∀ α, (E.index α).factors.length ≤ D ∧ (E.index α).rate ≤ aStar) →
      -- (a)
      (∫⁻ ω, Y ω ^ p * obsMaximal (incrementObservable n ϑ r e' p) (sigmaBar M) Cδ V
          (coeffField M.nu V.scale ω) ∂completedLaw M ≤
        (ENNReal.ofReal C * E.norm CX (radiusProfile Ct p γ rs) (ENNReal.ofReal (2 * p))) ^ p *
          𝒟 ⟨_, hb⟩) ∧
      -- (c)
      ∀ X : (ℤ → ShellField d) → ℝ≥0∞, Measurable[sigmaGT M V.scale] X →
      ∀ v : (ℤ → ShellField d) → cellIndex d n (V.scale - 2) → Vec d,
      (∀ᵐ ω ∂completedLaw M, ∃ (u : Fin d → H1Function V.carrier) (g : Fin d → Vec d → Vec d),
        (∀ i, IsAdmissiblePair V (coeffField M.nu V.scale ω) (u i) (g i) ∧
          normalizedSize (sigmaBar M) Cδ V.scale V.carrier (u i).toFun (g i) ≤ Y ω) ∧
        ∀ (y : cellIndex d n (V.scale - 2)) i, ballIncrement r (latticePt n y + (3 : ℝ) ^ n • ϑ.1)
          (latticePt n y + (3 : ℝ) ^ n • ϑ.1 + r • e')
          (fun x ↦ (u i).toFun (matVecMul (V.rot : Mat d) (x + V.centre))) =
            ENNReal.ofReal |v ω y i|) →
      ∫⁻ ω, X ω ^ p * ENNReal.ofReal (cellAvg (cellIndex d n (V.scale - 2)) fun y ↦
          vecNorm (v ω y) ^ p) ∂completedLaw M ≤
        (ENNReal.ofReal C * eLpNorm X (ENNReal.ofReal (4 * p)) (completedLaw M) *
          E.norm CX (radiusProfile Ct p γ rs) (ENNReal.ofReal (4 * p))) ^ p * 𝒟 ⟨_, hb⟩ := by
  obtain ⟨Cb, hCb, Cr, hCr, cr, hcr, HM⟩ := exists_increment_robustMax_le d hd hcstar
  obtain ⟨Ctr, hCtr, ct, hct, Cδ₀, hCδ₀, HT⟩ := observable_root d hd hcstar
  refine ⟨Cδ₀, min cr ct, hCδ₀, ⟨lt_min hcr.1 hct.1, (min_le_left ..).trans hcr.2⟩, ?_⟩
  intro Cδ hCδ cT hcT ε₀ δcnt CX hε₀ hδcnt hCX Nstar aStar s₀ hNstar hs₀ Estar N D hE hN hN₄ hD
  obtain ⟨Cfr, hCfr, HT⟩ := HT hCb hκ hs₀ hCX hδcnt hε₀ Nstar aStar D N hNstar hD hE hN hN₄
  obtain ⟨Cpf, γ₃, -, hγ₃, HP⟩ := exists_eLpNorm_pureFactor_le_profile_of_one_le d hd hcstar.1 hκ.1
    hs₀ ⟨hε₀.1, hε₀.2.trans (by norm_num)⟩ hδcnt (zero_le_one.trans hCX) D aStar
  refine ⟨max Cfr Cpf, hCfr.trans (le_max_left ..), fun Ct hCt ↦ ?_⟩
  obtain ⟨hCt, hCt'⟩ := max_le_iff.1 hCt
  obtain ⟨c₁, hc₁, HM⟩ := HM hκ cT ⟨hcT.1, hcT.2.trans (min_le_left ..)⟩
  obtain ⟨c₂, hc₂, HT⟩ := HT hCδ ⟨hcT.1, hcT.2.trans (min_le_right ..)⟩ hCt
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  set C₁ : ℝ := Real.sqrt 8 * Ctr * Cr with hC₁
  have hsq : 1 ≤ Real.sqrt 8 * Ctr := one_le_mul_of_one_le_of_one_le
    (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num) hCtr
  have hC₁1 : 1 ≤ C₁ := one_le_mul_of_one_le_of_one_le hsq hCr
  refine ⟨d * C₁, min c₁ c₂, one_le_mul_of_one_le_of_one_le hd1 hC₁1,
    ⟨lt_min hc₁.1 hc₂.1, (min_le_left ..).trans hc₁.2⟩, fun c hc ↦ ?_⟩
  obtain ⟨γ₁, hγ₁, HM⟩ := HM c ⟨hc.1, hc.2.trans (min_le_left ..)⟩
  obtain ⟨γ₂, hγ₂, HT⟩ := HT c ⟨hc.1, hc.2.trans (min_le_right ..)⟩
  refine ⟨min γ₁ (min γ₂ γ₃), ⟨lt_min hγ₁.1 (lt_min hγ₂.1 hγ₃.1), (min_le_left ..).trans hγ₁.2⟩, ?_⟩
  intro γ p hp M hM hrot h hh n res hres ϑ r hr e' he' 𝒟 rs hhalf b hb hDb hmono V hV cV T hroot
    hT ι _ Y E hE
  have hp1 : 1 ≤ p := one_le_two.trans hp.2.2.1
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hO := isWindowObservable_increment (h := h) hd ϑ hr he' hp1
  obtain ⟨hbase, hmax⟩ := HM ⟨hp.1, hp.2.1.trans (min_le_left ..), hp.2.2⟩ M hM hrot h hh n res hres
    ϑ hr he'
  have hmax := hmax hhalf b hb hDb hmono ((b : ℤ) - 1) (by omega)
  have hl : n + 2 ≤ V.scale := hV ▸ hb
  let S (ω : ℤ → ShellField d) := obsMaximal (incrementObservable n ϑ r e' p) (sigmaBar M) Cδ V
    (coeffField M.nu V.scale ω)
  -- the bound (a) for every expansion at the root
  have key : ∀ (ι : Type) [Countable ι] (Z : (ℤ → ShellField d) → ℝ≥0∞)
      (F : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι Z),
      (∀ α, (F.index α).factors.length ≤ D ∧ (F.index α).rate ≤ aStar) →
      ∫⁻ ω, Z ω ^ p * S ω ∂completedLaw M ≤ (ENNReal.ofReal C₁ *
        F.norm CX (radiusProfile Ct p γ rs) (ENNReal.ofReal (2 * p))) ^ p * 𝒟 ⟨_, hb⟩ := by
    intro ι _ Z F hF
    have h1 := HT ⟨hp.1, hp.2.1.trans ((min_le_right ..).trans (min_le_left ..)), hp1, hp.2.2.2⟩
      M hM hrot h hh n res hres _ hO hbase b V hV cV T hroot hT Z ι F hF
    rw [← hV] at h1
    refine (h1.trans (mul_le_mul_right hmax _)).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, mul_right_comm,
      ← ENNReal.ofReal_mul (zero_le_one.trans hsq)]
  refine ⟨(key ι Y E hE).trans (mul_le_mul_left (ENNReal.rpow_le_rpow (mul_le_mul_left
    (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (zero_le_one.trans hC₁1) hd1)) _)
      hp0.le) _), ?_⟩
  intro X hX v hv
  have hXout : Measurable[outsideSigma M V] X := hX.mono le_sup_left le_rfl
  by_cases hEtop : E.norm CX (radiusProfile Ct p γ rs) (ENNReal.ofReal (4 * p)) = ⊤
  · let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
    by_cases hX0 : eLpNorm X (ENNReal.ofReal (4 * p)) (completedLaw M) = 0
    · have h0 := (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.2 (by positivity)).ne').1 hX0
      refine ((lintegral_congr_ae (h0.mono fun ω hω ↦ ?_)).trans lintegral_zero).trans_le zero_le
      simp only [hω, Pi.zero_apply, ENNReal.zero_rpow_of_pos hp0, zero_mul]
    · have hD0 : 𝒟 ⟨_, hb⟩ ≠ 0 := fun h ↦ by
        rw [h, mul_zero] at hDb
        exact (ENNReal.ofReal_pos.2 one_half_pos).not_ge (hhalf.trans hDb)
      rw [hEtop, ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne' hX0),
        ENNReal.top_rpow_of_pos hp0, ENNReal.top_mul hD0]
      exact le_top
  have hYfin : ∀ᵐ ω ∂completedLaw M, Y ω ≠ ⊤ := by
    refine ae_ne_top_of_norm_ne_top M hroot.1 E (by
      rw [← ENNReal.ofReal_ofNat]
      exact ENNReal.ofReal_le_ofReal (by linarith only [hp1])) (fun α ↦ ?_) hEtop
    exact HP (hc.2.trans ((min_le_left ..).trans hc₁.2)) ⟨hp.1, hp.2.1.trans
      ((min_le_right ..).trans (min_le_right ..)), hp1, hp.2.2.2⟩ M hM hrot hcT.1 hCt' h T V hroot.1 _ (hE α).1 (hE α).2
  have hs0 : 0 < ENNReal.ofReal (2 * p) := ENNReal.ofReal_pos.2 (by positivity)
  have hq : ENNReal.ofReal (4 * p) = 2 * ENNReal.ofReal (2 * p) := by
    rw [show (4 : ℝ) * p = 2 * (2 * p) by ring, ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_ofNat]
  have : ENNReal.HolderTriple (ENNReal.ofReal (4 * p)) (ENNReal.ofReal (4 * p))
      (ENNReal.ofReal (2 * p)) := ⟨by
    rw [hq, ENNReal.mul_inv (.inl (by norm_num)) (.inl (by norm_num)),
      ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]⟩
  have hnorm := E.norm_mulOutside_le (p := ENNReal.ofReal (4 * p)) (q := ENNReal.ofReal (4 * p))
    (r := ENNReal.ofReal (2 * p)) hXout (outsideSigma_le_completedSigma M V) CX
    (radiusProfile Ct p γ rs) hs0 ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hXY := key ι (fun ω ↦ X ω * Y ω) (E.mulOutside hXout) hE
  have hpt : ∀ᵐ ω ∂completedLaw M, X ω ^ p * ENNReal.ofReal (cellAvg (cellIndex d n (V.scale - 2))
      fun y ↦ vecNorm (v ω y) ^ p) ≤ (d : ℝ≥0∞) ^ p * ((X ω * Y ω) ^ p * S ω) := by
    filter_upwards [hYfin, hv] with ω hω ⟨u, g, hu, hinc⟩
    refine (mul_le_mul_right (increment_remainder_average_le hd hl ϑ hr he' hp1 hω u g
      (fun i ↦ (hu i).1) (fun i ↦ (hu i).2) (v ω) hinc) _).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    dsimp only [S]
    ac_rfl
  calc
    _ ≤ ∫⁻ ω, (d : ℝ≥0∞) ^ p * ((X ω * Y ω) ^ p * S ω) ∂completedLaw M := lintegral_mono_ae hpt
    _ = (d : ℝ≥0∞) ^ p * ∫⁻ ω, (X ω * Y ω) ^ p * S ω ∂completedLaw M :=
      lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le (ENNReal.natCast_ne_top d))
    _ ≤ (d : ℝ≥0∞) ^ p * ((ENNReal.ofReal C₁ *
        (eLpNorm X (ENNReal.ofReal (4 * p)) (completedLaw M) *
          E.norm CX (radiusProfile Ct p γ rs) (ENNReal.ofReal (4 * p)))) ^ p * 𝒟 ⟨_, hb⟩) := by
      refine mul_le_mul_right (hXY.trans (mul_le_mul_left (ENNReal.rpow_le_rpow
        (mul_le_mul_right hnorm _) hp0.le) _)) _
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
        ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast]
      simp only [mul_assoc]

end AnomalousScaling
