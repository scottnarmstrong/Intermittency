module

public import SpontaneousStochasticity.Interfaces.Event
public import SpontaneousStochasticity.Viscous.Exist.Occupation
import SpontaneousStochasticity.Occupation.Ball
import SpontaneousStochasticity.Occupation.Identification
import SpontaneousStochasticity.Occupation.NewtonLoad
import SpontaneousStochasticity.Occupation.OpenLimit
import SpontaneousStochasticity.Occupation.OpenTests
import SpontaneousStochasticity.Occupation.ViscousIntegral
import SpontaneousStochasticity.Occupation.Viscosities
import SpontaneousStochasticity.Occupation.ViscousLimit
import SpontaneousStochasticity.ABKHomogenization.Size
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Killedlimit.Inviscid
import SpontaneousStochasticity.Strongrate.ResolventLoad
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Small-set occupation at a threshold uniform in the Hölder constant

The proofs from `Occupation.Holder` and `Occupation.SmallSets` are adapted
so the diffusivity threshold is chosen before the Hölder constant.
-/

public section

namespace SpontaneousStochasticity.Occupation

open Algsuperdiff.Section4.Support DivergenceFormProcess.Form Homogenization
open Filter Interfaces.Event MarkovProcess MeasureTheory Set Viscous
open scoped BoundedContinuousFunction ENNReal NNReal Topology

private theorem nullThreshold_holder_datum {d : ℕ} [NeZero d] (m : ℤ)
    (u : H1Function (openCube (0 : Vec d) ((3 : ℝ) ^ m))) (g : Vec d → Vec d)
    {s s₀ C : ℝ} (hs₀ : 0 < s₀) (hs : s₀ ≤ s) (hC : 0 < C)
    (hu : ∀ᵐ x ∂volume.restrict (openCube (0 : Vec d) ((3 : ℝ) ^ m)), |u.toFun x| ≤ 1)
    (hg : Holdercut.holdercutDataSeminorm (openCube (0 : Vec d) ((3 : ℝ) ^ m)) g ≤
      ENNReal.ofReal (C * (3 : ℝ) ^ ((m : ℝ) / 2))) :
    Holdercut.holdercutEstimateDatum m 0 s u.toFun g ≤
      1 + s₀⁻¹ * (3 : ℝ) ^ (3 * (m : ℝ) / 2) * (C * (3 : ℝ) ^ ((m : ℝ) / 2)) := by
  let Q := openCube (0 : Vec d) ((3 : ℝ) ^ m)
  have hQ := viscousCube_domain (0 : Vec d) ((3 : ℝ) ^ m)
  have hvol : volume Q = ENNReal.ofReal (((3 : ℝ) ^ m) ^ d) :=
    Classical.volume_openCube_side 0 (zpow_pos zero_lt_three m)
  have hosc := Strongrate.strongrate_oscillation_le hQ.isOpen.measurableSet
    (hvol ▸ ENNReal.ofReal_pos.mpr (by positivity : 0 < ((3 : ℝ) ^ m) ^ d))
    (hvol.trans_ne ENNReal.ofReal_ne_top) u.memL2 zero_le_one hu
  have hsem := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hg).trans_eq
    (ENNReal.toReal_ofReal (by positivity))
  rw [Holdercut.holdercutEstimateDatum]
  refine add_le_add hosc ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_right (inv_anti₀ hs₀ hs) (by positivity))
    hsem ENNReal.toReal_nonneg (by positivity)

private theorem nullThreshold_apply_holder_event {d : ℕ} [NeZero d] {gamma cstar : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
    (Creg C₁ : ℝ) (kC : ℕ) (M l : ℕ+) {E : Set (ShellSequence d)}
    (hE : isOccupationHolderEvent hg P hP Creg C₁ kC M l E)
    (j : OmegaReg d gamma) (hj : j.1 ∈ E) :
    let m : ℤ := M.val
    let r : ℝ := (3 : ℝ) ^ m
    let Q := openCube (0 : Vec d) r
    let alpha := 1 - Creg * Real.sqrt gamma
    let nu := Cellprob.cellDyadicViscosity l.val
    let X := CutoffRegularity.literalCutoffDepth hP nu C₁ alpha kC m 0
    let s := (effectiveDiffusivity P hP m nu).1
    ∀ (u : H10Function Q) (g : Vec d → Vec d) (w : C(Vec d, ℝ)),
      Holdercut.holdercutDataSeminorm Q g < ⊤ →
      IsDivFormWeakSolutionOn (fun x => nu.1 • (1 : Mat d) + anchoredStream hg j x) Q u.toH1Function g →
      (u.toH1Function.toFun =ᵐ[volume.restrict Q] fun x => w x) →
      (∀ x ∉ Q, w x = 0) →
      ∀ x ∈ closure Q, ∀ y ∈ closure Q,
        (3 : ℝ) ^ (alpha * (m : ℝ)) * |w x - w y| ≤
          Creg * (3 : ℝ) ^ ((1 - alpha) * (X j.1 : ℝ) / 2) *
            Holdercut.holdercutEstimateDatum m 0 s u.toH1Function.toFun g *
            euclideanDist x y ^ alpha := by
  intro m r Q alpha nu X s u g w hgfin hweak hwu hw₀
  obtain ⟨_, _, hreg, hbound⟩ := hE
  have hbound' := hbound ⟨j.1, hj⟩ false none (by simp)
  have hweak' : IsDivFormWeakSolutionOn
      (fun x => nu.1 • (1 : Mat d) + anchoredStream hg ⟨j.1, hreg hj⟩ x) Q u.toH1Function g := hweak
  simp only [Option.elim, Bool.false_eq_true, ite_false, one_smul] at hbound'
  obtain ⟨v, hvae, hv, hv₀, hvH⟩ := hbound' g hgfin u.toH1Function hweak'
    (closure Q) (Or.inr ⟨rfl, u, rfl⟩)
  rw [inter_eq_right.mpr subset_closure] at hvae
  have hEq : EqOn v w (closure Q) := by
    intro x hx
    by_cases hxQ : x ∈ Q
    · exact Measure.eqOn_open_of_ae_eq (hvae.trans hwu) (viscousCube_domain 0 r).isOpen
        (hv.mono subset_closure) w.continuous.continuousOn hxQ
    · exact (hv₀ rfl x ⟨hx, hxQ⟩).trans (hw₀ x hxQ).symm
  intro x hx y hy
  rw [← hEq hx, ← hEq hy]
  exact hvH x hx y hy

private theorem nullThreshold_integral_holder (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32},
      ∀ (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ gamma0.1),
      let hg' : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 := ⟨hg.1, hg.2.trans gamma0.2.2⟩
      ∀ (Creg : ℝ), 0 < Creg → ∀ (M : ℕ+), ∃ CM : ℝ, 0 < CM ∧
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
          (C₁ : ℝ) (kC : ℕ) (l : ℕ+) (E : Set (ShellSequence d)),
          isOccupationHolderEvent hg' P hP Creg C₁ kC M l E →
          ∀ (j : OmegaReg d gamma), j.1 ∈ E →
          let m : ℤ := M.val
          let r : ℝ := (3 : ℝ) ^ m
          let Q := openCube (0 : Vec d) r
          let alpha := 1 - Creg * Real.sqrt gamma
          let nu := Cellprob.cellDyadicViscosity l.val
          let X := CutoffRegularity.literalCutoffDepth hP nu C₁ alpha kC m 0
          ∀ (U : Set (Vec d)), IsOpen U → U ⊆ Q →
            ∀ (f : C(Vec d, ℝ)) (hf₀ : ∀ x, 0 ≤ f x) (hf₁ : ∀ x, |f x| ≤ 1),
              (∀ x ∉ U, f x = 0) →
              let w := viscousCubeRep hg' j nu hd 0 (zpow_pos zero_lt_three m) 1 zero_le_one
                f f.continuous.measurable hf₁
              (∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ x ∉ Q, w x = 0) ∧
                IntegrableOn w Q ∧ (∫ x in Q, w x) ≤ (volume U).toReal ∧
                ∀ x ∈ closure Q, ∀ y ∈ closure Q,
                  |w x - w y| ≤ CM * (3 : ℝ) ^ ((1 - alpha) * (X j.1 : ℝ) / 2) *
                    euclideanDist x y ^ alpha := by
  obtain ⟨g₀, hg₀, h32, hsize⟩ := ABKHomogenization.effectiveDiffusivity_size d cstar hcstar
  obtain ⟨C, hC, hnewt⟩ := occupation_viscous_newton_load d hd
  refine ⟨⟨g₀, hg₀, h32⟩, ?_⟩
  intro gamma hg hg' Creg hCreg M
  let m : ℤ := M.val
  let alpha := 1 - Creg * Real.sqrt gamma
  let s₀ := (1 / 2 : ℝ) * Real.sqrt (cstar / gamma) * (3 : ℝ) ^ (gamma * (m : ℝ))
  have hs₀ : 0 < s₀ :=
    mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos hcstar hg'.1)))
      (Real.rpow_pos_of_pos (by norm_num) _)
  let B := 1 + s₀⁻¹ * (3 : ℝ) ^ (3 * (m : ℝ) / 2) * (C * (3 : ℝ) ^ ((m : ℝ) / 2))
  have hB : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one (by positivity)
  let CM := Creg * B / (3 : ℝ) ^ (alpha * (m : ℝ))
  have hCM : 0 < CM := by dsimp only [CM]; positivity
  refine ⟨CM, hCM, ?_⟩
  intro P hP C₁ kC l E hE j hj m' r Q alpha' nu X U hU hUQ f hf₀ hf₁ hfU w
  have hr : 0 < r := zpow_pos zero_lt_three m
  have hw := occupation_viscous_integral_le hd hg' j nu 0 hr U hU hUQ f hf₀ hf₁ hfU
  obtain ⟨_, u, hwu, hweak⟩ := viscousCubeRep_spec hg' j nu hd 0 hr 1 zero_le_one
    f f.continuous.measurable hf₁
  refine ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2, ?_⟩
  have hu : ∀ᵐ x ∂volume.restrict Q,
      0 ≤ u.toH1Function.toFun x ∧ u.toH1Function.toFun x ≤ 1 :=
    hwu.mono fun x hx => hx.symm ▸ hw.1 x
  have hweak' : IsScalarForcedWeakSolution
      (fun x => nu.1 • (1 : Mat d) + anchoredStream hg' j x)
      Q (fun x => f x - u.toH1Function.toFun x) u.toH1Function := by
    rw [funext (viscousAnalyticData_a hg' j nu hd)] at hweak
    simpa only [one_mul] using hweak
  obtain ⟨g, hgWeak, hgSem⟩ := hnewt 0 m _ f u hweak'
    (ae_of_all _ fun x => ⟨hf₀ x, (le_abs_self _).trans (hf₁ x)⟩) hu
  have hfin := hgSem.trans_lt ENNReal.ofReal_lt_top
  have hs : s₀ ≤ (effectiveDiffusivity P hP m nu).1 :=
    (hsize gamma hg.1 hg.2 P hP m nu).2.2.1
  have hdatum : Holdercut.holdercutEstimateDatum m 0 (effectiveDiffusivity P hP m nu).1
      u.toH1Function.toFun g ≤ B :=
    nullThreshold_holder_datum m u.toH1Function g hs₀ hs hC
      (hu.mono fun _ hx => (abs_of_nonneg hx.1).trans_le hx.2) hgSem
  intro x hx y hy
  have hh := nullThreshold_apply_holder_event hg' P hP Creg C₁ kC M l hE j hj
    u g w hfin hgWeak hwu hw.2.1 x hx y hy
  have hh' := hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hdatum (by positivity))
    (Real.rpow_nonneg (euclideanDist_nonneg x y) _))
  have hscale : 0 < (3 : ℝ) ^ (alpha * (m : ℝ)) := by positivity
  apply (le_of_mul_le_mul_left ?_ hscale)
  change _ ≤ (3 : ℝ) ^ (alpha * (m : ℝ)) *
    (CM * (3 : ℝ) ^ ((1 - alpha) * (X j.1 : ℝ) / 2) * euclideanDist x y ^ alpha)
  have he : (3 : ℝ) ^ (alpha * (m : ℝ)) * CM = Creg * B := by
    dsimp only [CM]
    rw [mul_comm, div_mul_cancel₀ _ hscale.ne']
  rw [← mul_assoc, ← mul_assoc, he]
  exact hh'.trans_eq (by ring)


private theorem nullThreshold_test_limit_le {d : ℕ} [NeZero d] (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) {P : ProbabilityMeasure (ShellSequence d)}
    {Acc Asel : Set (ShellSequence d)} (hcc : Interfaces.Closed.isClosedCubeEvent hd hg P Acc)
    (hsub : Asel ⊆ Acc) (hSel : Asel ⊆ OmegaReg d gamma)
    (L : Asel → Vec d → PathLaw d) (hL : selectedOnEvent hd hg hSel L)
    (j : Asel) (M : ℕ+) (x : Vec d) (hx : x ∈ (triadicCube d M : Set (Vec d)))
    (f : C(Vec d, ℝ)) (hf : ∀ y ∉ (triadicCube d M : Set (Vec d)), f y = 0)
    (hD : ∀ x, |f x| ≤ 1) (nu : ℕ → Ioi (0 : ℝ))
    (hnu : Tendsto nu atTop (comap Subtype.val (𝓝[>] (0 : ℝ))))
    (B : ℝ)
    (hbound : ∀ n, viscousCubeRep hg ⟨j.1, hSel j.2⟩ (nu n) hd 0
      (pow_pos zero_lt_three M.val) 1 zero_le_one f f.continuous.measurable hD x ≤ B) :
    (∫ w, occupationIntegral (triadicCube d M : Set (Vec d)) 1 f w ∂(L j x).toMeasure) ≤ B := by
  obtain ⟨u, ⟨hu, hid⟩, _⟩ := occupationModulusIStmt_cond d hd gamma hg P Acc Asel hSel
    L hL hcc hsub j x M hx 1 zero_lt_one f hf
  have ht := occupation_viscous_tendsto_zeroKilled hd hg ⟨j.1, hSel j.2⟩ 0
    (pow_pos zero_lt_three M.val) ⟨1, zero_lt_one⟩ f f.continuous.measurable hD u hu
    (subset_closure hx)
  rw [← hid]
  exact le_of_tendsto (ht.comp hnu) (Eventually.of_forall hbound)

/-- At a threshold depending only on the dimension and shell amplitude, the killed
occupation bound holds for every admissible Hölder constant and all cube starts. -/
theorem occupation_small_sets_uniform_threshold (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32},
      ∀ (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ gamma0.1),
      let hg' : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 := ⟨hg.1, hg.2.trans gamma0.2.2⟩
      ∀ (Creg : ℝ), 0 < Creg → Creg * Real.sqrt gamma ≤ 1 / 4 →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
        (C₁ : ℝ) (kC : ℕ) (Acc Asel : Set (ShellSequence d)),
        Interfaces.Closed.isClosedCubeEvent hd hg' P Acc → Asel ⊆ Acc →
        ∀ E : ℕ+ → ℕ+ → Set (ShellSequence d),
        (∀ M l, isOccupationHolderEvent hg' P hP Creg C₁ kC M l (E M l)) →
        let alpha := 1 - Creg * Real.sqrt gamma
        let X := fun (M l : ℕ+) => CutoffRegularity.literalCutoffDepth hP
          (Cellprob.cellDyadicViscosity l.val) C₁ alpha kC (M.val : ℤ) 0
        let Aocc := omegaOcc gamma Asel X E
        ∀ (V : OmegaReg d gamma → {r : ℝ // 0 < r} → Vec d → PathLaw d),
        (∀ j nu, IsViscousPathFamily hg' j nu (V j nu)) →
        ∀ (hSel : Asel ⊆ OmegaReg d gamma) (L : Asel → Vec d → PathLaw d),
        IsInviscidLimitFamily P V Asel hSel L →
        ∀ (j : Aocc) (M : ℕ+), ∃ C : ℝ, 0 < C ∧
          let Q := (triadicCube d M : Set (Vec d))
          ∀ x ∈ Q, ∀ U : Set (Vec d), IsOpen U → U ⊆ Q →
            (∫ w, occupationIntegral Q 1 (U.indicator (fun _ => (1 : ℝ))) w
              ∂(L ⟨j.1, j.2.1⟩ x).toMeasure) ≤ C * (volume U).toReal ^ (alpha / (d + alpha)) := by
  obtain ⟨gamma0, hHolder⟩ := nullThreshold_integral_holder d hd cstar hcstar
  refine ⟨gamma0, ?_⟩
  intro gamma hg hg' Creg hCreg hβ P hP C₁ kC Acc Asel hcc hsub E hE alpha X Aocc V hV hSel L hL j M
  let m : ℤ := M.val
  let r : ℝ := (3 : ℝ) ^ m
  let jSel : Asel := ⟨j.1, j.2.1⟩
  let sample : OmegaReg d gamma := ⟨j.1, hSel jSel.2⟩
  have hr : 0 < r := zpow_pos zero_lt_three m
  have hr' : r = (3 : ℝ) ^ M.val := zpow_natCast _ _
  have hQ : (triadicCube d M : Set (Vec d)) = openCube (0 : Vec d) r :=
    congrArg (openCube (0 : Vec d)) hr'.symm
  have hAlpha : 0 < alpha := by dsimp only [alpha]; linarith only [hβ]
  have hAlpha₁ : alpha ≤ 1 := sub_le_self _ (mul_nonneg hCreg.le (Real.sqrt_nonneg _))
  obtain ⟨CM, hCM, hVis⟩ := hHolder gamma hg Creg hCreg M
  obtain ⟨Cball, hCball, hball⟩ := occupation_max_le_integral (d := d) hAlpha hAlpha₁
  obtain ⟨k, _, l, _, hdepth, hnu⟩ := occupation_viscosities_of_mem gamma j.2 M
  let nu (n : ℕ) := Cellprob.cellDyadicViscosity (l n).val
  let H := CM * (3 : ℝ) ^ ((1 - alpha) * (k : ℝ) / 2)
  have hH : 0 < H := mul_pos hCM (Real.rpow_pos_of_pos (by norm_num) _)
  let C := Cball * H ^ ((d : ℝ) / (d + alpha))
  have hC : 0 < C := mul_pos hCball (Real.rpow_pos_of_pos hH _)
  have hLsel : selectedOnEvent hd hg' hSel L := fun j' =>
    Killedlimit.killedlimit_selected_of_inviscid hd hg' P V hV hSel L hL j'
  refine ⟨C, hC, ?_⟩
  intro Q x hx U hU hUQ
  let B := C * (volume U).toReal ^ (alpha / (d + alpha))
  have hx' : x ∈ openCube (0 : Vec d) r := hQ ▸ hx
  have hUQ' : U ⊆ openCube (0 : Vec d) r := hQ ▸ hUQ
  obtain ⟨f, _, _, hsupport, hf, hflim⟩ := occupation_open_tests hr hU hUQ'
  let F (i : ℕ) : Vec d →ᵇ ℝ := BoundedContinuousFunction.mkOfBound (f i) 1 fun x y => by
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith only [(hf i x).1, (hf i y).2],
      by linarith only [(hf i x).2, (hf i y).1]⟩
  have hF (i : ℕ) : ‖F i‖ ≤ 1 :=
    (BoundedContinuousFunction.norm_le zero_le_one).2 fun y => by
      change ‖f i y‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (hf i y).1]
      exact (hf i y).2
  have hF0 (i : ℕ) (y : Vec d) (hy : y ∉ U) : f i y = 0 :=
    Function.notMem_support.mp fun hh => hy (hsupport i (subset_tsupport _ hh))
  have htest (i : ℕ) : (∫ w, occupationIntegral Q 1 (F i) w ∂(L jSel x).toMeasure) ≤ B := by
    have hf₁ (y : Vec d) : |f i y| ≤ 1 := by rw [abs_of_nonneg (hf i y).1]; exact (hf i y).2
    have hbound (n : ℕ) : viscousCubeRep hg' sample (nu n) hd 0
        (pow_pos zero_lt_three M.val) 1 zero_le_one (f i) (f i).continuous.measurable hf₁ x ≤ B := by
      let S (R : Ioi (0 : ℝ)) := viscousCubeRep hg' sample (nu n) hd 0 R.2
        1 zero_le_one (f i) (f i).continuous.measurable hf₁ x ≤ B
      let a : Ioi (0 : ℝ) := ⟨r, hr⟩
      let b : Ioi (0 : ℝ) := ⟨(3 : ℝ) ^ M.val, pow_pos zero_lt_three M.val⟩
      have hab : a = b := Subtype.ext hr'
      suffices h : S a by
        have hb : S b := (congrArg S hab).mp h
        exact hb
      let w := viscousCubeRep hg' sample (nu n) hd 0 hr
        1 zero_le_one (f i) (f i).continuous.measurable hf₁
      obtain ⟨hw, hw₀, _, hwint, hwH⟩ := hVis P hP C₁ kC (l n) (E M (l n)) (hE M (l n))
        sample (hdepth n).2 U hU hUQ' (f i) (fun y => (hf i y).1) hf₁ (hF0 i)
      change w x ≤ B
      apply hball m 0 w H (volume U).toReal hH.le ENNReal.toReal_nonneg
        w.continuous.continuousOn (fun y _ => (hw y).1) (fun y hy => hw₀ y hy.2)
        ?_ hwint x (subset_closure hx')
      intro y hy z hz
      have hh := hwH y hy z hz
      change |w y - w z| ≤ CM * (3 : ℝ) ^ ((1 - alpha) * (X M (l n) j.1 : ℝ) / 2) *
        euclideanDist y z ^ alpha at hh
      rw [(hdepth n).1] at hh
      exact hh
    exact nullThreshold_test_limit_le hd hg' hcc hsub hSel L hLsel jSel M x hx (f i)
      (fun y hy => hF0 i y (fun h => hy (hUQ h))) hf₁ nu hnu B hbound
  exact le_of_tendsto (occupation_test_tendsto_indicator (triadicCube d M).isOpen
    U (L jSel x) F hF hflim) (Eventually.of_forall htest)

end SpontaneousStochasticity.Occupation
