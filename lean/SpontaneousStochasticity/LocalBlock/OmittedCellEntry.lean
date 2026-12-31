module

public import SpontaneousStochasticity.LocalBlock.CellMatrix
public import SpontaneousStochasticity.LocalBlock.OmittedMean
import SpontaneousStochasticity.LocalBlock.FinePartition
import SpontaneousStochasticity.LocalBlock.NeighborCounts
import all SpontaneousStochasticity.LocalBlock.CrudeLocalization
import all SpontaneousStochasticity.PairingScaling.Normalize
import SpontaneousStochasticity.Dirmean.LocalPairing
import SpontaneousStochasticity.Dirmean.UniformHolder
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli

/-! # The omitted lower-shell contribution to each cell matrix entry -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support
open Interfaces.Dirmean Interfaces.Common Pairing PairingScaling
open scoped ENNReal

/-- The expected omitted matrix entry gains the (3/8) power of the
exceptional probability. This uses the order-16/3 pair norms only on the
fine cubes meeting the actual support region of the child bump. -/
theorem localBlock_omittedCellEntry_le (d : ℕ) (hd : 2 ≤ d) (cstar Creg : ℝ)
    (hcs : 0 < cstar) :
    letI : NeZero d := ⟨by omega⟩
    isCutoffPairingRegularityConstant d cstar Creg →
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < C ∧
    ∀ {γ : ℝ} (_hγ : 0 < γ), γ ≤ γ₀ →
    ∀ {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
      (ν : {v : ℝ // 0 < v}) (m k : ℤ) (_hk : dirichletCellMinScale d ≤ k),
      ∀ (Cψ : ℝ) (ψ : Vec d → ℝ) (hψ : isDirichletCellBump (m + k) Cψ ψ) (i j : Fin d),
      let σ := effectiveDiffusivity P hP m ν
      let F := fun ω => localBlock_cellMatrix m k ν σ Cψ ψ hψ ω i j
      Integrable F P.toMeasure →
      ∀ G : Set (ShellSequence d), MeasurableSet G →
      ENNReal.ofReal |∫ ω, G.indicator F ω ∂P.toMeasure| ≤
        ENNReal.ofReal (C * max Cψ 0) * localPairingFourthMoment hP Creg m ν *
          (P.toMeasure G) ^ (3 / 8 : ℝ) := by
  classical
  let : NeZero d := ⟨by omega⟩
  intro hreg
  obtain ⟨K, γ₀, hK, hγ₀, hγ₁, hβ₁, HH⟩ := Dirmean.dirichletHolderUniformStmt_holds d cstar hd hcs Creg hreg
  obtain ⟨Cχ, hCχ, Hχ⟩ := localBlock_finePartition d hd
  refine ⟨γ₀, (7 : ℝ) ^ d * Cχ * K ^ 2, hγ₀, hγ₁, by positivity, ?_⟩
  intro γ hγ hsmall P hP ν m k hk Cψ ψ hψ i j σ F hF G hG
  have hk₂ : 2 ≤ k := by
    refine le_trans ?_ hk
    have hs : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
      exact Real.le_sqrt_of_sq_le (by exact_mod_cast (show 1 ≤ d by omega))
    have hlog := Real.log_nonneg hs
    have h := (Int.le_ceil (Real.log (Real.sqrt (d : ℝ)) / Real.log 3)).trans'
      (div_nonneg hlog (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)))
    change 2 ≤ ⌈Real.log (Real.sqrt (d : ℝ)) / Real.log 3⌉ + 2
    exact le_add_of_nonneg_left (by exact_mod_cast h)
  have hCreg : 0 ≤ Creg := by
    obtain ⟨_, _, _, _, _, h, _⟩ := hreg
    exact zero_le_one.trans h
  let β := Creg * Real.sqrt γ
  have hβ : 0 ≤ β := mul_nonneg hCreg (Real.sqrt_nonneg _)
  have hβ' : β < 1 / 2 :=
    ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsmall) hCreg).trans hβ₁).trans_lt (by norm_num)
  let W := openCube (0 : Vec d) ((3 : ℝ) ^ (m + k + 2))
  let Q := openCube (0 : Vec d) ((3 : ℝ) ^ (m + k))
  let Q₀ := openCube (0 : Vec d) ((2 / 3) * (3 : ℝ) ^ (m + k))
  let a := (3 : ℝ) ^ m
  let q := (volume (openCube (0 : Vec d) a)).toReal
  let R := q / (volume Q).toReal
  let y (l : Fin d → ℤ) : Vec d := (3 : ℝ) ^ (m - 1) • fun a => (l a : ℝ)
  let V (l : Fin d → ℤ) := openCube (y l) ((3 : ℝ) ^ (m + 1))
  let A (ω : ShellSequence d) := fun x => ν.1 • (1 : Mat d) + Blocks.retainedShellSum m ∅ ∅ ω x
  let S := (localBlock_fineNeighbors m k (0 : Vec d)).filter fun l => (openCube (y l) a ∩ Q₀).Nonempty
  have hq : 0 < q := by
    dsimp only [q, a]
    rw [Classical.volume_openCube_side _ (by positivity), ENNReal.toReal_ofReal (by positivity)]
    positivity
  have hQ : 0 < (volume Q).toReal := by
    dsimp only [Q]
    rw [Classical.volume_openCube_side _ (by positivity), ENNReal.toReal_ofReal (by positivity)]
    positivity
  have h₀Q : Q₀ ⊆ Q := by
    dsimp only [Q₀, Q]
    rw [Classical.openCube_eq_supBall _ (by positivity), Classical.openCube_eq_supBall _ (by positivity)]
    apply Metric.ball_subset_ball
    have hp : 0 < (3 : ℝ) ^ (m + k) := by positivity
    linarith only [hp]
  have h₀m : MeasurableSet Q₀ := by
    dsimp only [Q₀]
    rw [Classical.openCube_eq_supBall _ (by positivity)]
    exact measurableSet_ball
  have hS (l : Fin d → ℤ) : l ∈ S ↔ (openCube (y l) a ∩ Q₀).Nonempty := by
    rw [Finset.mem_filter]
    exact ⟨And.right, fun hh => ⟨(localBlock_mem_fineNeighbors _ _ _ _).2
      (hh.mono (Set.inter_subset_inter_right _ h₀Q)), hh⟩⟩
  have hV (l : Fin d → ℤ) (hl : l ∈ S) :
      openCube (y l) ((3 : ℝ) ^ (m + 2)) ⊆ W :=
    localBlock_fineNeighbor_window_subset m k hk₂ 0 (y l)
      ((localBlock_mem_fineNeighbors _ _ _ _).1 (Finset.mem_of_mem_filter l hl))
  have hfull : ∀ᵐ ω ∂P.toMeasure, ω ∈ OmegaReg d γ :=
    (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet γ)).2 (Model.omegaReg_measure_eq_one P hP)
  choose u v hu hv hM using fun ω : OmegaReg d γ =>
    localBlock_cellMatrix_agree hγ m k ν σ Cψ ψ hψ ω
  let w (ω : ShellSequence d) : H1Function W :=
    if hω : ω ∈ OmegaReg d γ then u ⟨ω, hω⟩ i else 0
  let wt (ω : ShellSequence d) : H1Function W :=
    if hω : ω ∈ OmegaReg d γ then v ⟨ω, hω⟩ j else 0
  have hW : ∀ᵐ ω ∂P.toMeasure, isDirichletCellPotential W (A ω) (basisVec i) (w ω) ∧
      isDirichletCellPotential W (fun x => (A ω x).transpose) (basisVec j) (wt ω) := by
    filter_upwards [hfull] with ω hω
    dsimp only [w, wt]
    rw [dite_eq_left hω, dite_eq_left hω]
    exact ⟨hu ⟨ω, hω⟩ i, hv ⟨ω, hω⟩ j⟩
  choose p hp hpm hpn using fun (l : S) => HH γ hγ hsmall P hP ν m k hk i false w
    (hW.mono fun _ hw => hw.1) l.1 ((hS l.1).1 l.2)
  choose r hr hrm hrn using fun (l : S) => HH γ hγ hsmall P hP ν m k hk j true wt
    (hW.mono fun _ hw => hw.2) l.1 ((hS l.1).1 l.2)
  let P₀ (l : Fin d → ℤ) := localPairingRandomScore hP Creg m ν (y l)
  let N (l : Fin d → ℤ) (ω : ShellSequence d) : ℝ≥0∞ :=
    if hl : l ∈ S then holderPairNorm m β σ.1 (V l) (p ⟨l, hl⟩ ω) 0 else 0
  let Nt (l : Fin d → ℤ) (ω : ShellSequence d) : ℝ≥0∞ :=
    if hl : l ∈ S then holderPairNorm m β σ.1 (V l) (r ⟨l, hl⟩ ω) 0 else 0
  have hPm (l : Fin d → ℤ) : AEMeasurable (P₀ l) P.toMeasure :=
    ((measurable_localPairingRandomScore hP Creg hβ hβ' m ν (y l)).mono
      (Shell.restrictionSigma_le_ambient _ _) le_rfl).aemeasurable
  have hN (l : Fin d → ℤ) (hl : l ∈ S) : AEMeasurable (N l) P.toMeasure := by
    simpa only [N, dite_eq_left hl] using hpm ⟨l, hl⟩
  have hNt (l : Fin d → ℤ) (hl : l ∈ S) : AEMeasurable (Nt l) P.toMeasure := by
    simpa only [Nt, dite_eq_left hl] using hrm ⟨l, hl⟩
  have hN16 (l : Fin d → ℤ) (hl : l ∈ S) :
      (∫⁻ ω, (N l ω) ^ (16 / 3 : ℝ) ∂P.toMeasure) ^ (3 / 16 : ℝ) ≤ ENNReal.ofReal K := by
    simpa only [N, dite_eq_left hl] using hpn ⟨l, hl⟩
  have hNt16 (l : Fin d → ℤ) (hl : l ∈ S) :
      (∫⁻ ω, (Nt l ω) ^ (16 / 3 : ℝ) ∂P.toMeasure) ^ (3 / 16 : ℝ) ≤ ENNReal.ofReal K := by
    simpa only [Nt, dite_eq_left hl] using hrn ⟨l, hl⟩
  have hFinite (N₀ : ShellSequence d → ℝ≥0∞)
      (hNm : AEMeasurable N₀ P.toMeasure)
      (hNmom : (∫⁻ ω, (N₀ ω) ^ (16 / 3 : ℝ) ∂P.toMeasure) ^ (3 / 16 : ℝ) ≤ ENNReal.ofReal K) :
      ∀ᵐ ω ∂P.toMeasure, N₀ ω < ⊤ := by
    have hh := hNmom.trans_lt ENNReal.ofReal_lt_top
    have hi : (∫⁻ ω, (N₀ ω) ^ (16 / 3 : ℝ) ∂P.toMeasure) < ⊤ := by
      by_contra! contra
      rw [top_unique contra, ENNReal.top_rpow_of_pos (by norm_num)] at hh
      exact lt_irrefl _ hh
    filter_upwards [ae_lt_top' (hNm.pow_const (16 / 3 : ℝ)) hi.ne] with ω hw
    by_contra! hn
    rw [top_unique hn, ENNReal.top_rpow_of_pos (by norm_num)] at hw
    exact lt_irrefl _ hw
  obtain ⟨χ, hχ, _⟩ := Hχ m
  let J := ENNReal.ofReal (R * Cχ * max Cψ 0)
  have hpoint : ∀ᵐ ω ∂P.toMeasure,
      ENNReal.ofReal |F ω| ≤ J * ∑ l ∈ S, P₀ l ω * N l ω * Nt l ω := by
    filter_upwards [hfull, hW, ae_all_iff.2 hp, ae_all_iff.2 hr,
      ae_all_iff.2 (fun (l : S) => hFinite _ (hN l.1 l.2) (hN16 l.1 l.2)),
      ae_all_iff.2 (fun (l : S) => hFinite _ (hNt l.1 l.2) (hNt16 l.1 l.2))]
      with ω hω hw hpω hrω hpfin hrfin
    have hMω := hM ⟨ω, hω⟩ i j
    have hEq : F ω = (ν.1 / σ.1) * volumeAverage Q
        (fun x => ψ x * vecDot ((w ω).grad x) ((wt ω).grad x)) := by
      change localBlock_cellMatrix m k ν σ Cψ ψ hψ ω i j = _
      rw [hMω]
      simp only [w, wt, Q, dite_eq_left hω]
    let f (x : Vec d) := ψ x * vecDot ((w ω).grad x) ((wt ω).grad x)
    have hF0 (x : Vec d) (hx : x ∉ Q₀) : f x = 0 := by
      have hh : ψ x = 0 := by
        by_contra hn
        exact hx (hψ.2.2.1 (subset_tsupport _ hn))
      simp only [f, hh, zero_mul]
    have hEq₀ : Q₀.indicator f = f := by
      funext x
      by_cases hx : x ∈ Q₀
      · exact Set.indicator_of_mem hx f
      · rw [Set.indicator_of_notMem hx, hF0 x hx]
    have hQW := Dirmean.dirichlet_openCube_mono (0 : Vec d) (show m + k ≤ m + k + 2 by omega)
    have hf : IntegrableOn f Q₀ := by
      obtain ⟨L, hL⟩ := hψ.2.1.exists_bound_of_continuous hψ.1.continuous
      exact ((integrableOn_vecDot_of_memVectorL2 (w ω).grad_memVectorL2 (wt ω).grad_memVectorL2).mono_set
        (h₀Q.trans hQW)).bdd_mul hψ.1.continuous.aestronglyMeasurable (Filter.Eventually.of_forall hL)
    obtain ⟨T, hT, hsum⟩ := localBlock_partitionIntegral m Cχ χ hχ 0 (by positivity) f hf
    have hTS : T = S := Finset.ext fun l => (hT l).trans (hS l).symm
    subst T
    rw [hEq₀] at hsum
    let χl (l : Fin d → ℤ) (x : Vec d) := χ (x - y l)
    let L (l : Fin d → ℤ) := ν.1 * q⁻¹ *
      ∫ x in openCube (y l) a, (χl l x * ψ x) * vecDot ((w ω).grad x) ((wt ω).grad x)
    have hL : F ω = (R / σ.1) * ∑ l ∈ S, L l := by
      rw [hEq]
      have he : (∫ x in Q, f x) = ∫ x in Q₀, f x := by
        rw [← Set.inter_eq_left.mpr h₀Q, Set.inter_comm Q₀ Q, ← setIntegral_indicator h₀m, hEq₀]
      change (ν.1 / σ.1) * ((volume Q).toReal⁻¹ * ∫ x in Q, f x) = _
      rw [he, hsum]
      simp only [L, ← Finset.mul_sum]
      have hh (l : Fin d → ℤ) : (∫ x in openCube (y l) a, (χl l x * ψ x) *
          vecDot ((w ω).grad x) ((wt ω).grad x)) = ∫ x in openCube (y l) a, χ (x - y l) * f x := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by dsimp only [χl, f]; ring
      simp_rw [hh]
      dsimp only [R]
      field_simp
      rfl
    have hs : 0 < σ.1 := σ.2
    have hR : 0 ≤ R := by dsimp only [R]; positivity
    have hpiece (l : Fin d → ℤ) (hl : l ∈ S) :
        ENNReal.ofReal |L l| ≤
          ENNReal.ofReal (Cχ * max Cψ 0 * σ.1) * (P₀ l ω * N l ω * Nt l ω) := by
      let hDom := Resolvent.killed_openCube_domain (y l) ((3 : ℝ) ^ (m + 2))
      let u' := (w ω).restrict hDom.isOpen (hV l hl)
      let v' := (wt ω).restrict hDom.isOpen (hV l hl)
      let t := χl l * ψ
      have hχd : ContDiff ℝ 1 (χl l) :=
        (hχ.1.of_le (by simp)).comp (contDiff_id.sub contDiff_const)
      have htd : ContDiff ℝ 1 t := hχd.mul (hψ.1.of_le (by simp))
      have htc : HasCompactSupport t := HasCompactSupport.mul_left hψ.2.1
      have hsupp : tsupport t ⊆ openCube (y l) a :=
        (tsupport_mul_subset_left (f := χl l) (g := ψ)).trans (localBlock_translateBump_support m Cχ χ hχ (y l))
      have hUV := (Dirmean.dirichlet_openCube_mono (y l) (show m + 1 ≤ m + 2 by omega)).trans (hV l hl)
      have hp' := ae_mono (Measure.restrict_mono hUV le_rfl) (hpω ⟨l, hl⟩)
      have hr' := ae_mono (Measure.restrict_mono hUV le_rfl) (hrω ⟨l, hl⟩)
      have hPU := Algsuperdiff.Section4.Provider.ExcessDecay.isDivFormWeakSolutionOn_restrict
        hDom.isOpen (hV l hl) hw.1.2
      have hRU := Algsuperdiff.Section4.Provider.ExcessDecay.isDivFormWeakSolutionOn_restrict
        hDom.isOpen (hV l hl) hw.2.2
      have hPfin := hpfin ⟨l, hl⟩
      have hRfin := hrfin ⟨l, hl⟩
      simp only [N, Nt, dite_eq_left hl] at hPfin hRfin
      have hpair := Dirmean.dirichlet_abs_local_pairing_le hP Creg hβ hβ' ν m (y l) ⟨ω, hω⟩
        u' v' hPU hRU t (p ⟨l, hl⟩ ω) (r ⟨l, hl⟩ ω) htd htc hsupp
        (pairingTestSize_lt_top m htd htc) hp' hr' hPfin hRfin
      have hvol : (volume (openCube (y l) a)).toReal = q := by
        dsimp only [q]
        rw [Classical.volume_openCube_side _ (by positivity), Classical.volume_openCube_side _ (by positivity)]
      rw [hvol] at hpair
      have hχs : pairingTestSize m (χl l) ≤ ENNReal.ofReal Cχ := by
        rw [show χl l = (fun x => χ (x - y l)) from rfl, localBlock_pairingTestSize_translate m χ
          (hχ.1.of_le (by simp))]
        simpa only [pairingTestSize, euclideanNorm_eq_norm_ofVec] using hχ.2.2.2.2.2
      have hψs : pairingTestSize m ψ ≤ ENNReal.ofReal Cψ := by
        refine le_trans ?_ (show pairingTestSize (m + k) ψ ≤ _ from ?_)
        · unfold pairingTestSize
          exact add_le_add_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal
            (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega : m ≤ m + k))) _) _
        · simpa only [pairingTestSize, euclideanNorm_eq_norm_ofVec] using hψ.2.2.2.2.2
      have hts : pairingTestSize m t ≤ ENNReal.ofReal Cχ * ENNReal.ofReal (max Cψ 0) := (localBlock_pairingTestSize_mul m _ _ hχd (hψ.1.of_le (by simp))).trans
        (mul_le_mul' hχs (hψs.trans (ENNReal.ofReal_le_ofReal (le_max_left Cψ 0))))
      have hs' := mul_le_mul_left (mul_le_mul_left (mul_le_mul_left
        (mul_le_mul_left hts (ENNReal.ofReal σ.1)) (N l ω)) (Nt l ω)) (P₀ l ω)
      simp only [N, Nt, P₀, dite_eq_left hl] at hs'
      refine hpair.trans (hs'.trans_eq ?_)
      rw [← ENNReal.ofReal_mul hCχ.le, ← ENNReal.ofReal_mul (by positivity)]
      simp only [N, Nt, P₀, dite_eq_left hl]
      ac_rfl
    rw [hL, abs_mul, abs_of_nonneg (div_nonneg hR hs.le), ENNReal.ofReal_mul (div_nonneg hR hs.le)]
    refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)) _).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
    refine (mul_le_mul_right (Finset.sum_le_sum hpiece) _).trans_eq ?_
    rw [← Finset.mul_sum, ← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hR hs.le)]
    congr 2
    field_simp
  have h := localBlock_omittedMean_le S G hG F hF P₀ N Nt J (ENNReal.ofReal K)
    (localPairingFourthMoment hP Creg m ν) (fun l _ => hPm l) hN hNt (fun l _ => by
      simpa only [P₀, ← ENNReal.rpow_natCast, Nat.cast_ofNat] using
        (localPairingRandomScore_fourthMoment_eq hP Creg m ν (y l)).le)
    hN16 hNt16 hpoint
  refine h.trans ?_
  have hcard := localBlock_volume_card_fineNeighbors (d := d) m k (by omega)
  have hSc : (S.card : ℝ) ≤ (localBlock_fineNeighbors m k (0 : Vec d)).card := by
    exact_mod_cast Finset.card_filter_le _ _
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  change R * _ ≤ _ at hcard
  have hRS := (mul_le_mul_of_nonneg_left hSc hR).trans hcard
  have hJ : J * (S.card : ℝ≥0∞) = ENNReal.ofReal (R * Cχ * max Cψ 0 * (S.card : ℝ)) := by
    change ENNReal.ofReal (R * Cχ * max Cψ 0) * (S.card : ℝ≥0∞) = _
    rw [← ENNReal.ofReal_natCast]
    exact (ENNReal.ofReal_mul (show 0 ≤ R * Cχ * max Cψ 0 by positivity)).symm
  have hKsq : ENNReal.ofReal K ^ 2 = ENNReal.ofReal (K * K) := by
    rw [pow_two]
    exact (ENNReal.ofReal_mul hK.le).symm
  rw [hJ, hKsq]
  calc
    _ = ENNReal.ofReal ((R * (S.card : ℝ)) * (Cχ * max Cψ 0 * (K * K))) *
        localPairingFourthMoment hP Creg m ν * (P.toMeasure G) ^ (3 / 8 : ℝ) := by
      have he : (R * Cχ * max Cψ 0 * (S.card : ℝ)) * (K * K) =
          R * (S.card : ℝ) * (Cχ * max Cψ 0 * (K * K)) := by ring
      rw [← he, show ENNReal.ofReal ((R * Cχ * max Cψ 0 * (S.card : ℝ)) * (K * K)) =
          ENNReal.ofReal (R * Cχ * max Cψ 0 * (S.card : ℝ)) * ENNReal.ofReal (K * K) from
        ENNReal.ofReal_mul (by positivity)]
      ac_rfl
    _ ≤ _ := by
      apply mul_le_mul_left
      apply mul_le_mul_left
      apply ENNReal.ofReal_le_ofReal
      convert mul_le_mul_of_nonneg_right hRS (show 0 ≤ Cχ * max Cψ 0 * (K * K) by positivity) using 1
      ring

end SpontaneousStochasticity.LocalBlock
