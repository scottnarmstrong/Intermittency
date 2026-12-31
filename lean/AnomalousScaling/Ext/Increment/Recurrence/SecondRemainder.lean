module

public import AnomalousScaling.Ext.Increment.PointValues
public import AnomalousScaling.Ext.Increment.Recurrence.RemainderReadout
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.pairCellAvg
public import AnomalousScaling.Frozen.Defs.residueScale
public import AnomalousScaling.Frozen.residueScale_ge_base
public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.TwoLevel.Defs.Config
import AnomalousScaling.Discharge.TwoLevel
import AnomalousScaling.Ext.Increment.Recurrence.ObservableMeans
import AnomalousScaling.Ext.Increment.Recurrence.Observations
import AnomalousScaling.Ext.Increment.Recurrence.RootMoments
import AnomalousScaling.Ext.Increment.Specification
import AnomalousScaling.FirstOrder.OneShellA.Sign
import AnomalousScaling.Fresh.Fresh.Law
import AnomalousScaling.Prelim.RegAB.Triple
import AnomalousScaling.Proof.Recurrence.BlockMeasurable
import AnomalousScaling.Root.Near.Radius
import AnomalousScaling.SecondOrder.Chain1.Average
import AnomalousScaling.SecondOrder.Slopes.Data
import AnomalousScaling.TwoLevel.A2.ReadoutScaling
import AnomalousScaling.Weighted.Moments.Bounds

/-!
# The second remainder of the increments

AZ, Proposition 14.18, Step 2 (`sections/14-increments.tex:252-275`): Theorem 3.14(b) for the
increments. Theorem 9.2(c) for `(□_m, W_z, W'_i)` bounds the size of the two-level remainder in
`W'_i`, and Lemma 14.17(c) turns it into `E ⨍ |𝐫^w|^p ≤ (Cpγ)^p 𝒟(L')`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra AnomalousScaling.TwoLevel
open AnomalousScaling.Weighted
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ} {n L' L m : ℤ} {r : ℝ} {e' : Vec d}

private theorem secondRem_transport {U W : Set (Vec d)} (h : U = W) (F : H1Function W) :
    ∃ u : H1Function U, u.toFun = F.toFun ∧ ∀ (a : CoeffField d) (g : Vec d → Vec d),
      Algsuperdiff.Section4.Support.IsDivFormWeakSolutionOn a W F g →
        Algsuperdiff.Section4.Support.IsDivFormWeakSolutionOn a U u g := by
  subst h
  exact ⟨F, rfl, fun _ _ ↦ id⟩

/-- At a configuration where the two-level remainder solves its equation with size at most
`Y`, its increments on the grandchild are the components of `𝐫^w`. -/
private theorem secondRem_window (hd : 2 ≤ d) (M : ABKModel d) {V : Window d}
    (hs : n + 2 ≤ V.scale ∧ V.scale ≤ L ∧ L ≤ m) (i : pairIndex d n V.scale L m)
    (hrot : V.rot = 1) (hc : V.centre = latticePt n i.1.2) (ϑ : cube (0 : Vec d) 0)
    (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1)) (he' : vecNorm e' = 1)
    (ω : ℤ → ShellField d) (Cδ : ℝ) (Y : ℝ≥0∞) :
    haveI := neZero_of_model M
    let W := cube (latticePt n i.1.2) V.scale
    (∀ ξ : Vec d, MemVectorL2 W (twoG' M hs i ω ξ) ∧
      ∃ F : H1Function W, F.toFun =ᵐ[volume.restrict W] twoW' M hs i ω ξ ∧
        Algsuperdiff.Section4.Support.IsDivFormWeakSolutionOn
          (coeffField M.nu V.scale ω) W F (twoG' M hs i ω ξ)) →
    (∀ ξ : Vec d, normalizedSize (sigmaBar M) Cδ V.scale W (twoW' M hs i ω ξ)
      (twoG' M hs i ω ξ) ≤ Y * ENNReal.ofReal (vecNorm ξ)) →
    ∃ (u : Fin d → H1Function V.carrier) (g : Fin d → Vec d → Vec d),
      (∀ k, IsAdmissiblePair V (coeffField M.nu V.scale ω) (u k) (g k) ∧
        normalizedSize (sigmaBar M) Cδ V.scale V.carrier (u k).toFun (g k) ≤ Y) ∧
      ∀ (y : cellIndex d n (V.scale - 2)) k,
        ballIncrement r (latticePt n y + (3 : ℝ) ^ n • ϑ.1)
          (latticePt n y + (3 : ℝ) ^ n • ϑ.1 + r • e')
          (fun x ↦ (u k).toFun (matVecMul (V.rot : Mat d) (x + V.centre))) =
            ENNReal.ofReal |incrementRemW M hs i ⟨i.1.2 + y.1, by
              change i.1.2 + y.1 - i.1.2 ∈ cellIndex d n (V.scale - 2)
              simpa only [add_sub_cancel_left] using y.2⟩ ϑ hr he' ω k| := by
  intro W hweak hsize
  have := neZero_of_model M
  have hone : ∀ w : Vec d, matVecMul (V.rot : Mat d) w = w := fun w ↦ by
    rw [hrot]
    exact Matrix.one_mulVec w
  have hW : V.carrier = W := by
    change (matVecMul (V.rot : Mat d)) '' cube V.centre V.scale = _
    rw [funext hone, Set.image_id', hc]
  have hr0 : 0 < r := (zpow_pos three_pos _).trans hr.1
  choose hG F hF hFw using hweak
  choose u hu huw using fun k : Fin d ↦ secondRem_transport hW (F (Pi.single k 1))
  have hunit (k : Fin d) : vecNorm (Pi.single k 1 : Vec d) = 1 := by
    rw [← sq_eq_sq₀ (vecNorm_nonneg _) zero_le_one, vecNorm_sq_eq_vecNormSq, vecNormSq, vecDot]
    simp [Pi.single_apply]
  refine ⟨u, fun k ↦ twoG' M hs i ω (Pi.single k 1), fun k ↦ ⟨⟨hW ▸ hG _, huw k _ _ (hFw _)⟩, ?_⟩,
    fun y k ↦ ?_⟩
  · have h := hsize (Pi.single k 1)
    rw [hunit k, ENNReal.ofReal_one, mul_one] at h
    rw [hu k, hW]
    exact (twoLevel_normalizedSize_congr _ _ _ (hF _) .rfl).trans_le h
  · obtain ⟨_, w, -, -, hwc, hwi, -, hw, hread⟩ := increment_two_level_readout (hr := hr)
      (he' := he') hd M hs i ϑ ω (Pi.single k 1)
    have hmem : i.1.2 + y.1 - i.1.2 ∈ cellIndex d n (V.scale - 2) := by
      simpa only [add_sub_cancel_left] using y.2
    have hpts := increment_endpoints_mem_cube hs.1 hmem ϑ hr0.le hr.2 he'
    have hpt : latticePt n (i.1.2 + y.1) + (3 : ℝ) ^ n • ϑ.1 =
        latticePt n y.1 + (3 : ℝ) ^ n • ϑ.1 + latticePt n i.1.2 := by
      ext a
      simp only [latticePt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add]
      ring
    have hy : vecDot (incrementRemW M hs i ⟨i.1.2 + y.1, hmem⟩ ϑ hr he' ω) (Pi.single k 1) =
        (w (latticePt n (i.1.2 + y.1) + (3 : ℝ) ^ n • ϑ.1 + r • e') -
          w (latticePt n (i.1.2 + y.1) + (3 : ℝ) ^ n • ϑ.1)) / r := (hread ⟨i.1.2 + y.1, hmem⟩).2
    dsimp only at hpts
    rw [hpt, add_right_comm _ _ (r • e')] at hpts hy
    simp only [hone, hc, hu k]
    rw [ballIncrement_eq_of_continuousOn (cube_isDomain (latticePt n i.1.2) V.scale).1 hwc hwi
      ((hF _).trans hw.symm) hr0 hpts.1 hpts.2, ← hy]
    simp [vecDot, Pi.single_apply]

/-- The increment vectors are measurable for the law of the shells. -/
theorem incrementVector_aemeasurable (hd : 2 ≤ d) (M : ABKModel d) {l : ℤ} (hl : n + 2 ≤ l)
    (z z' : Fin d → ℤ) (hz : z' - z ∈ cellIndex d n (l - 2)) (ϑ : cube (0 : Vec d) 0)
    (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1)) (he' : vecNorm e' = 1) :
    haveI := neZero_of_model M
    AEMeasurable (incrementVector M.nu_pos n l hl z z' hz ϑ r hr e' he') M.P.toMeasure := by
  have := neZero_of_model M
  have h : Measurable[completedSigma M] (incrementVector M.nu_pos n l hl z z' hz ϑ r hr e' he') :=
    (incrementVector_measurable_sigmaLE hd M hl z z' hz ϑ).mono
      (sigmaLE_le_completedSigma M _ _) le_rfl
  exact NullMeasurable.aemeasurable h

/-- `𝐫^w` is measurable. -/
theorem incrementRemW_aemeasurable (hd : 2 ≤ d) (M : ABKModel d)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m) (y : pairCells d n L' i.1)
    (ϑ : cube (0 : Vec d) 0) (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1))
    (he' : vecNorm e' = 1) :
    AEMeasurable (incrementRemW M hs i y ϑ hr he') M.P.toMeasure := by
  have := neZero_of_model M
  let : MeasurableSpace.CountablyGenerated (Mat d) :=
    inferInstanceAs (MeasurableSpace.CountablyGenerated (Fin d → Fin d → ℝ))
  have hD := subcube_subset_cube (v := i.1.1) (x := 0) (by omega : L - 2 ≤ L) hs.2.2
    (by simpa only [sub_zero] using i.2.1)
  have hT : AEMeasurable (blockFresh M hs i) M.P.toMeasure :=
    Proof.recurrence_aemeasurable_sigmaIoc (Fresh.freshMatrix_measurable_and_map_neg M _ _ _ _ hD).1
  have hS : AEMeasurable (coarseSlope M hs i) M.P.toMeasure :=
    (FirstOrder.measurable_osaG M hs i m).aemeasurable.congr (FirstOrder.osaG_top_ae M hs i)
  have hgrand : AEMeasurable (incrementGrand M hs.1 i y ϑ hr he') M.P.toMeasure :=
    incrementVector_aemeasurable hd M hs.1 i.1.2 y.1 y.2 ϑ hr he'
  have hchild : AEMeasurable (incrementChild M hs i y ϑ hr he') M.P.toMeasure :=
    incrementVector_aemeasurable hd M (hs.1.trans hs.2.1) i.1.1 y.1
      (Proof.recurrence_childOffset_mem hs i y) ϑ hr he'
  have hparent : AEMeasurable (incrementParent M hs i y ϑ hr he') M.P.toMeasure :=
    incrementVector_aemeasurable hd M (hs.1.trans (hs.2.1.trans hs.2.2)) 0 y.1
      (sub_mem_cellIndex (by omega) (Proof.recurrence_childOffset_mem hs i y)
        (by simpa only [sub_zero] using i.2.1)) ϑ hr he'
  exact (hparent.sub (Proof.recurrence_aemeasurable_transposeMul (hT.const_add 1) hchild)).sub
    (Proof.recurrence_aemeasurable_transposeMul hS hgrand)

variable (d) in
/-- **The weighted moment of `𝐫^w` on a grandchild** (AZ Proposition 14.18, Step 2 (iii)): at a
block whose lowest scale is a scale `m_b`, `b ≥ 0`, of a residue where `𝒟` is almost monotone,
and for a weight `X` from the shells above it. -/
theorem exists_increment_remW_weighted_le (hd : 2 ≤ d) {cstar κ : ℝ} (hcstar : cstar ∈ Set.Ioc 0 (3 / 2))
    (hκ : κ ∈ Set.Ioo (2 / 3) 1) (J₀ Nstar : ℕ) (hNstar : 1 ≤ Nstar) :
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ} (hp : (γ, p) ∈ admissibleRange κ c γ₀),
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (res : Fin (blockLength κ M.gamma).toNat)
      (ϑ : cube (0 : Vec d) 0) {r : ℝ} (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1))
      {e' : Vec d} (he' : vecNorm e' = 1),
    haveI := neZero_of_model M
    let 𝒟 := incrementCellStructure M n r hr ϑ e' he' p hp.2.2.1
    ENNReal.ofReal (1 / 2) ≤ 𝒟 ⟨n + 2, le_rfl⟩ →
    ∀ (L' L m : ℤ) (hs : IsTwoScales n (blockLength κ M.gamma).toNat J₀ Nstar 0 L' L m) (b : ℕ),
      L' = residueScale n (blockLength κ M.gamma) res b →
      𝒟 ⟨n + 2, le_rfl⟩ ≤ 2 * 𝒟 ⟨L', hs.order.1⟩ →
      (∀ a : ℕ, a ≤ b → 𝒟 ⟨residueScale n (blockLength κ M.gamma) res a,
        residueScale_ge_base n _ res a⟩ ≤ 2 * 𝒟 ⟨L', hs.order.1⟩) →
      ∀ (i : pairIndex d n L' L m) (X : (ℤ → ShellField d) → ℝ≥0∞), Measurable[sigmaGT M L'] X →
      ∫⁻ ω, X ω ^ p * ENNReal.ofReal (cellAvg _ fun y : pairCells d n L' i.1 ↦
        vecNorm (incrementRemW M hs.order i y ϑ hr he' ω) ^ p) ∂completedLaw M ≤
        (ENNReal.ofReal (C * p * γ) * eLpNorm X (ENNReal.ofReal (4 * p)) (completedLaw M)) ^ p *
          𝒟 ⟨L', hs.order.1⟩ := by
  have : NeZero d := ⟨by omega⟩
  let sf : ℝ := (128 * (Nstar : ℝ))⁻¹
  have hsf : 0 < sf := by
    have : (0 : ℝ) < Nstar := Nat.cast_pos.2 (by omega)
    positivity
  let s₀ : ℝ := min (1 / 32) (sf / 8) / 2
  have hmin : 0 < min (1 / 32) (sf / 8) := lt_min (by norm_num) (by linarith only [hsf])
  have hs₀ : 0 < s₀ := half_pos hmin
  have hs₀' : s₀ < min (1 / 32) (sf / 8) := half_lt_self hmin
  have hs₀₁ : s₀ ∈ Set.Ioc 0 (1 / 32) := ⟨hs₀, hs₀'.le.trans (min_le_left _ _)⟩
  obtain ⟨Cδ, cR, hCδ, hcR, HR⟩ := increment_root_moments d hd hcstar hκ
  obtain ⟨ε₀, δcnt, CX, hε, hδ, hCX, hreg⟩ := Prelim.exists_isRegularityTriple d hd hcstar.1
  have HR := HR Cδ le_rfl cR ⟨hcR.1, le_rfl⟩ ε₀ δcnt CX hε hδ hCX Nstar 32 s₀ hNstar hs₀₁
  obtain ⟨EC, HC⟩ := two_level_c d hd cstar κ hcstar hκ Cδ hCδ cR
    hcR ε₀ δcnt CX hε hδ hCX hreg
    J₀ Nstar 32 sf s₀ le_rfl hsf le_rfl hs₀ hs₀'
  let Estar := max (splitRareExponent d CX 32) EC
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlarge (t : ℝ) := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop t
  obtain ⟨N, hN₁, hN₂⟩ := ((hlarge ((Estar + max 1 (20 * Real.log 3 / κ)) / (s₀ * Real.log 3))).and
    (hlarge (max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) * 4))).exists
  rw [div_lt_iff₀ (mul_pos hs₀ hlog), ← mul_assoc] at hN₁
  rw [← lt_div_iff₀ four_pos] at hN₂
  let D := 2 ^ 12 * N
  obtain ⟨CtR, -, HR⟩ := HR Estar N D (le_max_left _ _) hN₁ hN₂ (by omega)
  obtain ⟨CtC, -, HC⟩ := HC Estar N D (le_max_right _ _) hN₁ hN₂ le_rfl
  let Ct := max CtR CtC
  obtain ⟨CR, c₁, hCR, hc₁, HR⟩ := HR Ct (le_max_left _ _)
  obtain ⟨CC, c₂, hCC, hc₂, HC⟩ := HC Ct (le_max_right _ _)
  refine ⟨CR * CC, min c₁ c₂, one_le_mul_of_one_le_of_one_le hCR hCC,
    ⟨lt_min hc₁.1 hc₂.1, (min_le_left _ _).trans hc₁.2⟩, fun c hc ↦ ?_⟩
  obtain ⟨hc0, hcle⟩ := hc
  simp only [le_min_iff] at hcle
  obtain ⟨g₁, hg₁, HR⟩ := HR c ⟨hc0, hcle.1⟩
  obtain ⟨g₂, hg₂, HC⟩ := HC c ⟨hc0, hcle.2⟩
  refine ⟨min g₁ g₂, ⟨lt_min hg₁.1 hg₂.1, (min_le_left _ _).trans hg₁.2⟩, ?_⟩
  intro γ p hp M hM hrot n res ϑ r hr e' he' 𝒟 hhalf L' L m hs b hL' hDb hmono i X hX
  obtain rfl : M.gamma = γ := hM.1
  have hγle := hp.2.1
  simp only [le_min_iff] at hγle
  have hp2 : 2 ≤ p := hp.2.2.1
  have hp0 : 0 < p := two_pos.trans_le hp2
  have hγ := hp.1
  let h := (blockLength κ M.gamma).toNat
  have hhM : (h : ℤ) = blockLength κ M.gamma := Int.toNat_of_nonneg (by have := res.2; omega)
  have hLh : L' = residueScale n h res b := by rw [hL', hhM]
  have hdvd (u : Fin d) : (3 : ℤ) ^ (L' - 2 - n).toNat ∣ i.1.2 u := by
    have h1 := (pow_dvd_pow (3 : ℤ) (show (L' - 2 - n).toNat ≤ (L - 2 - n).toNat by
      have := hs.order; omega)).trans (i.2.1.1 u)
    have h2 := dvd_add (i.2.2.1 u) h1
    rwa [Pi.sub_apply, sub_add_cancel] at h2
  let V := rootWindow n L' i.1.2 hs.order.1 hdvd
  obtain ⟨T, hT, hroot⟩ := marked_residue_root (Nstar := Nstar) (V := V) (n := n) (h := h)
    (r := res) (b := b) hLh
  have hroot : IsRoot h Nstar V L T := ⟨hs.order.2.1, by
    have h1 := hs.2.2.2.2.2.2.2.2
    have h2 := hs.order.2.2
    simp only [Nat.cast_zero, sub_zero] at h1
    change m - L' ≤ Nstar * (h : ℤ) at h1
    change L ≤ L' + Nstar * (h : ℤ)
    omega, hroot.2.2⟩
  obtain ⟨hweak, Y, hY, hsize⟩ := HC M.gamma p ⟨hγ, hγle.2, hp.2.2⟩ M hM hrot n 0 L' L m hs i
  obtain ⟨b₁, b₂, hbsum, hYad⟩ := (hY V T rfl rfl rfl hroot).1
  let q := ENNReal.ofReal (16 * ((D : ℝ) + 3) * p)
  have hq {t : ℝ} (ht : t ≤ 4 * p) : ENNReal.ofReal t ≤ q :=
    ENNReal.ofReal_le_ofReal (ht.trans (mul_le_mul_of_nonneg_right
      (by linarith only [Nat.cast_nonneg (α := ℝ) D]) hp0.le))
  obtain ⟨-, ι, _, E, hE, -, hEn⟩ := hYad
  have hEn := hEn q
  dsimp only at hEn
  rw [ite_eq_left (show q = ENNReal.ofReal (16 * ((D : ℝ) + 3) * p) from rfl)] at hEn
  have hEb := (E.norm_mono CX (radiusProfile Ct p M.gamma (rStar cR cstar M.gamma h))
    (hq (le_refl (4 * p)))).trans (hEn.trans (le_self_add.trans hbsum))
  have hoff (y : cellIndex d n (L' - 2)) : i.1.2 + y.1 - i.1.2 ∈ cellIndex d n (L' - 2) := by
    simpa only [add_sub_cancel_left] using y.2
  have H := (HR ⟨hγ, hγle.1, hp.2.2⟩ M hM hrot h hhM n res res.2 ϑ hr he' hhalf b (hLh ▸ hs.order.1)
    (hDb.trans_eq (congrArg (2 * 𝒟 ·) (Subtype.ext hLh)))
    (fun a ha hab ↦ (congrArg 𝒟 (Subtype.ext
      (congrArg (fun H ↦ residueScale n H res a) hhM))).trans_le ((hmono a hab).trans_eq
      (congrArg (2 * 𝒟 ·) (Subtype.ext hLh)))) V hLh L T hroot hT ι Y E
    fun α ↦ ⟨(hE α).1, (hE α).2.1⟩).2 X hX
    (fun ω y ↦ incrementRemW M hs.order i ⟨i.1.2 + y.1, hoff y⟩ ϑ hr he' ω) (by
      filter_upwards [SecondOrder.so_ae_completedLaw M hweak,
        SecondOrder.so_ae_completedLaw M hsize] with ω hw hz
      exact secondRem_window hd M (V := V) hs.order i rfl rfl ϑ hr he' ω Cδ (Y ω)
        (fun ξ ↦ ⟨(hw ξ).2.1, (hw ξ).2.2.2⟩) hz)
  have havg (ω : ℤ → ShellField d) : cellAvg _ (fun y : pairCells d n L' i.1 ↦
      vecNorm (incrementRemW M hs.order i y ϑ hr he' ω) ^ p) =
      cellAvg (cellIndex d n (L' - 2)) fun y ↦
        vecNorm (incrementRemW M hs.order i ⟨i.1.2 + y.1, hoff y⟩ ϑ hr he' ω) ^ p := by
    let e : cellIndex d n (L' - 2) ≃ pairCells d n L' i.1 :=
      { toFun := fun y ↦ ⟨i.1.2 + y.1, hoff y⟩
        invFun := fun y ↦ ⟨y.1 - i.1.2, y.2⟩
        left_inv := fun y ↦ Subtype.ext (add_sub_cancel_left _ _)
        right_inv := fun y ↦ Subtype.ext (add_sub_cancel _ _) }
    rw [cellAvg, cellAvg, Nat.card_congr e]
    exact congrArg (· / _) (finsum_comp_equiv e).symm
  simp only [havg]
  refine H.trans (mul_le_mul' (ENNReal.rpow_le_rpow ?_ hp0.le)
    (congrArg 𝒟 (Subtype.ext hLh.symm)).le)
  refine (mul_le_mul_right hEb _).trans_eq ?_
  rw [mul_right_comm, ← ENNReal.ofReal_mul (zero_le_one.trans hCR)]
  congr 2
  ring

variable (d) in
/-- **AZ Theorem 3.14(b) for the increments** (Proposition 14.18, Step 2): `𝐫^w` has order-`p`
moments at most `(C p γ)^p 𝒟(L')`, at a block whose lowest scale is the scale `m_b`, `b ≥ 0`,
of a residue where `𝒟` is almost monotone. -/
theorem exists_increment_remW_le (hd : 2 ≤ d) {cstar κ : ℝ} (hcstar : cstar ∈ Set.Ioc 0 (3 / 2))
    (hκ : κ ∈ Set.Ioo (2 / 3) 1) (J₀ Nstar : ℕ) (hNstar : 1 ≤ Nstar) :
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ} (hp : (γ, p) ∈ admissibleRange κ c γ₀),
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (res : Fin (blockLength κ M.gamma).toNat)
      (ϑ : cube (0 : Vec d) 0) {r : ℝ} (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1))
      {e' : Vec d} (he' : vecNorm e' = 1),
    haveI := neZero_of_model M
    let 𝒟 := incrementCellStructure M n r hr ϑ e' he' p hp.2.2.1
    ENNReal.ofReal (1 / 2) ≤ 𝒟 ⟨n + 2, le_rfl⟩ →
    ∀ (L' L m : ℤ) (hs : IsTwoScales n (blockLength κ M.gamma).toNat J₀ Nstar 0 L' L m) (b : ℕ),
      L' = residueScale n (blockLength κ M.gamma) res b →
      𝒟 ⟨n + 2, le_rfl⟩ ≤ 2 * 𝒟 ⟨L', hs.order.1⟩ →
      (∀ a : ℕ, a ≤ b → 𝒟 ⟨residueScale n (blockLength κ M.gamma) res a,
        residueScale_ge_base n _ res a⟩ ≤ 2 * 𝒟 ⟨L', hs.order.1⟩) →
      ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦
        vecNorm (incrementRemW M hs.order i y ϑ hr he' ω) ^ p) ∂M.P.toMeasure ≤
        ENNReal.ofReal (C * p * γ) ^ p * 𝒟 ⟨L', hs.order.1⟩ := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C, c₀, hC, hc₀, H⟩ := exists_increment_remW_weighted_le d hd hcstar hκ J₀ Nstar hNstar
  refine ⟨C, c₀, hC, hc₀, fun c hc ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H c hc
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ p hp M hM hrot n res ϑ r hr e' he' 𝒟 hhalf L' L m hs b hL' hDb hmono
  have hp0 : 0 < p := two_pos.trans_le hp.2.2.1
  have hmeas (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) :
      AEMeasurable (fun ω ↦ vecNorm (incrementRemW M hs.order i y ϑ hr he' ω) ^ p) M.P.toMeasure :=
    (rootNear_continuous_vecNorm.measurable.comp_aemeasurable
      (incrementRemW_aemeasurable hd M hs.order i y ϑ hr he')).pow_const p
  refine SecondOrder.so_lintegral_pair_le _ hmeas
    (fun ω i y ↦ Real.rpow_nonneg (vecNorm_nonneg _) _) fun i ↦ ?_
  have : Fintype (pairCells d n L' i.1) := @Fintype.ofFinite _ (Proof.finite_pairCells i.1)
  rw [← SecondOrder.so_lintegral_completedLaw M (by
    simp only [cellAvg, finsum_eq_sum_of_fintype, div_eq_mul_inv]
    exact ((Finset.aemeasurable_fun_sum _ fun y _ ↦ hmeas i y).mul_const _).ennreal_ofReal)]
  have h := H hp M hM hrot n res ϑ hr he' hhalf L' L m hs b hL' hDb hmono i (fun _ ↦ 1)
    measurable_const
  rw [eLpNorm_const _ (ENNReal.ofReal_pos.2 (by positivity)).ne'
    (IsProbabilityMeasure.ne_zero _)] at h
  simpa only [ENNReal.one_rpow, one_mul, enorm_eq_self, measure_univ, mul_one] using h

end AnomalousScaling
