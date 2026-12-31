module

public import QuenchedIntermittency.Lower.Bad.Path
public import QuenchedIntermittency.Lower.Cells.Good
public import AnomalousScaling.Frozen.Defs.PointRangeDependence
public import AnomalousScaling.Frozen.Defs.molecularRatio
import QuenchedIntermittency.Lower.Bad.BottomCount
import QuenchedIntermittency.Lower.Bad.BottomLocality
import QuenchedIntermittency.Lower.Bad.BottomMoment
import QuenchedIntermittency.Lower.Bad.BottomOne
import QuenchedIntermittency.Lower.Bad.CountLocality
import QuenchedIntermittency.Lower.Bad.Depth
import QuenchedIntermittency.Lower.Bad.ErrorLocality
import QuenchedIntermittency.Lower.Bad.ExteriorTransfer
import QuenchedIntermittency.Lower.Bad.PathCopies
import QuenchedIntermittency.Lower.Bad.PathProbability
import QuenchedIntermittency.Lower.Bad.TestErrors
import QuenchedIntermittency.Lower.Bad.TopErrors
import QuenchedIntermittency.Lower.Bad.TopSkew
import QuenchedIntermittency.Lower.Bad.Volume
import QuenchedIntermittency.Window.Lower.Net.Points
import AnomalousScaling.Exports.ShellPolish
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Exponents.Replacement.Cover.Index

/-! # The per-cell bound of Theorem 3.1, Step 3 (`05-lower.tex:26–34`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Prelim IntermittentField
open QuenchedIntermittency.Moments SpontaneousStochasticity.CutoffRegularity
open scoped Classical ENNReal

namespace QuenchedIntermittency

/-- The probability and volume conclusions of Step 3 from the two
window-moment failure bounds at the scales `l` with `l + 2 ≤ m`. The top errors, count, resampling, and
annular comparison are supplied by the finite-top construction. -/
theorem qilowB_bad_cell_of_window_tests_below (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar ε₀ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hε₀ : ε₀ ∈ Set.Ioc 0 (1 / 2)) :
    ∃ C₃ D Ccnt : ℝ, ∃ J : ℕ, 1 ≤ C₃ ∧ 0 < D ∧ 1 ≤ Ccnt ∧
      ∀ ε₂ : ℝ, ε₂ ∈ Set.Ioc 0 (1 / 2) → ∃ Ctop ≥ (1 : ℝ), ∃ γ₀ > (0 : ℝ),
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      PointRangeDependence M → γ ≤ γ₀ →
      ∀ (p : ℝ), 1 ≤ p → ∀ (n : ℤ) (e' : Vec d) (cw Cδ K2 : ℝ), 0 < cw → 0 ≤ K2 →
      ∀ (δcnt CX : ℝ), δcnt ∈ Set.Icc (Ccnt * γ) 1 → 0 < CX →
      (243 : ℝ) ^ d * Ccnt * (3 : ℝ) ^ d *
        Real.exp (-(|Real.log γ| / (8 * CX)) / (Ccnt * γ)) ≤ 1 / 1000 →
      ∀ (b Δ jd T : ℕ), b + 10 ≤ Δ → jd + 20 ≤ Δ → jd + 2 + J ≤ Δ →
      1 + Real.sqrt d ≤ (3 : ℝ) ^ (jd : ℤ) / 2 → Ctop * γ ≤ 1 / (20 * Δ) →
      Real.sqrt d * K2 * (D * C₃ ^ 4 * (3 : ℝ) ^ (-(7 / 8 : ℝ) * ((Δ - jd - 2 : ℕ) : ℝ))) ≤ cw / 4 →
      ∀ (h kin : ℤ), 5 ≤ kin →
      ∀ (L m : ℤ),
      (∀ l : ℤ, n + kin ≤ l → l + 2 ≤ m → ∀ hnl : n ≤ l, ∀ zQ uJ,
        M.P.toMeasure {ω | ¬ LowBottomOne M ω e' p n cw l hnl zQ uJ} ≤ 1 / 500) →
      (∀ l : ℤ, ∀ hnl : n + 5 ≤ l, l + 2 ≤ m → ∀ zQ uJ,
        M.P.toMeasure {ω | ¬ LowBottomTwo M ω e' p n Cδ K2 l (by omega) zQ uJ} ≤ 1 / 1000) →
      n + kin ≤ L + Δ → lowScale L 0 Δ T + 2 ≤ m →
      let good (l : ℤ) (z : Fin d → ℤ) :=
        {ω | ∃ hnl : n ≤ l, LowGoodCell M ω e' p n cw Cδ K2 ε₂ ε₀ δcnt h CX b m l hnl z}
      (∀ z, M.P.toMeasure (lowBadCellEvent L Δ T good z) ≤ 3 * (1 / 9) ^ T) ∧
      ∀ {Ω₀ U : Set (Vec d)}, {z : Fin d → ℤ | latticePt L z ∈ Ω₀}.Finite →
        (∀ z, latticePt L z ∈ Ω₀ → cube (latticePt L z) L ⊆ U) →
        volume U ≠ 0 → volume U ≠ ⊤ →
        M.P.toMeasure {ω | (1 / 3) ^ T * volume U <
          volume (lowBadRegion L Ω₀ (lowBadCellEvent L Δ T good) ω)} ≤ 3 * (1 / 3) ^ T := by
  obtain ⟨Ccnt, g₃, hCcnt, hg₃, H3⟩ := qilowB_bottom_count hd hcstar.1 hε₀
  obtain ⟨g₅, hg₅, H5⟩ := qilowB_top_skew (d := d)
  obtain ⟨C₃, g₆, hC₃, hg₆, H6⟩ := qilowB_test_errors d hd hcstar.1 (exjN d)
  obtain ⟨kC, C1, Creg, Cα, g₇, D, _, _, hreg, hCα, hg₇, hg₇₁, hα, hD, H7⟩ :=
    qilowB_bottomOne_exterior_of_one_le hd hcstar.1
  obtain ⟨J, HJ⟩ := qilowB_test_depth (show 0 ≤ Creg by linarith)
  obtain ⟨_, _, H8⟩ := effectiveDiffusivity_comparisons d
  obtain ⟨g₈, hg₈, H8⟩ := H8 cstar hcstar.1
  refine ⟨C₃, D, Ccnt, J, hC₃, hD, hCcnt, fun ε₂ hε₂ ↦ ?_⟩
  obtain ⟨Ctop, g₄, hCtop, hg₄, H4⟩ := qilowB_top_errors hd hcstar.1 hε₂
  refine ⟨Ctop, hCtop, min g₃ (min g₄ (min g₅ (min g₆ (min g₇ g₈)))),
    lt_min hg₃ (lt_min hg₄ (lt_min hg₅ (lt_min hg₆ (lt_min hg₇ hg₈.1)))), ?_⟩
  intro γ M hM hR hr hg p hp n e' cw Cδ K2 hcw hK2 δcnt CX hδ hCX hcnt b Δ jd T
    hb hΔ hJ hj htop hsmall h kin hkin L m H1 H2 hL hm good
  simp only [le_min_iff] at hg
  obtain ⟨h₃, h₄, h₅, h₆, h₇, h₈⟩ := hg
  have hcell (z : Fin d → ℤ) : M.P.toMeasure (lowBadCellEvent L Δ T good z) ≤ 3 * (1 / 9) ^ T := by
    let l (t : Fin T) := lowScale L 0 Δ (t.val + 1)
    let a (t : Fin T) := lowScale L 0 Δ t.val
    let zQ (t : Fin T) := cellOf (l t) (latticePt L z)
    let uJ (t : Fin T) := cellOf (l t - 5) (latticePt L z)
    let x (t : Fin T) := latticePt (l t) (zQ t)
    let y (t : Fin T) := latticePt (a t + 2) (cellOf (a t + 2) (latticePt (a t) (cellOf (a t) (latticePt L z))))
    let i (t : Fin T) := a t + 2 + (jd : ℤ)
    have hl (t : Fin T) : l t = a t + Δ := by simp [l, a, lowScale, add_mul, add_assoc]
    have hstep {r s : ℕ} (hrs : r ≤ s) : lowScale L 0 Δ r ≤ lowScale L 0 Δ s := by
      unfold lowScale
      exact add_le_add_right
        (mul_le_mul_of_nonneg_right (Int.ofNat_le.2 hrs) (Nat.cast_nonneg Δ)) _
    have htm (t : Fin T) : l t + 2 ≤ m := (add_le_add_left (hstep (Nat.succ_le_of_lt t.isLt)) 2).trans hm
    have hn (t : Fin T) : n + 5 ≤ l t := by
      have H := hL.trans (show L + Δ ≤ l t by simpa [l, lowScale] using hstep (show 1 ≤ t.val + 1 by omega))
      omega
    have hins (t : Fin T) : n + kin ≤ l t := hL.trans (by simpa [l, lowScale] using hstep (show 1 ≤ t.val + 1 by omega))
    have hgeom (t : Fin T) := qilowB_replacement_geometry (latticePt L z) (a t) (l t) jd hj
      (by rw [hl]; omega)
    obtain ⟨μ, hμ, hfst, hind, hsnd, hag⟩ := qilowB_path_cutoff_resampling (T := T) M hr L Δ jd z hj hΔ
    let : IsProbabilityMeasure μ := hμ
    let X (t : Fin T) := literalCutoffDepth (ivbridge_shellLaw M hM hcstar.1) ⟨M.nu, M.nu_pos⟩ C1 (7 / 8) kC (l t + 2) (x t)
    have hα' : (7 / 8 : ℝ) ≤ 1 - Cα * Real.sqrt γ := by
      linarith only [hα, mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h₇) (show 0 ≤ Cα by linarith)]
    have hext (t : Fin T) := H7 γ h₇ M hM (7 / 8) le_rfl hα' (l t) (zQ t)
    let Z (t : Fin T) := qiresampleZ M (i t - 2) (l t + 2)
      (fun j : Fin (exjN d + 1) ↦ exreplCentre (y t) (i t) (exjIdx j))
    let Zf (t : Fin T) (u : Fin d → ℤ) := qiresampleZ M (l t - 3) (l t + 2) (N := 0)
      (fun _ ↦ latticePt (l t - 5) u)
    let Zw (t : Fin T) := qiresampleZ M (l t + 2) (l t + 2) (N := 0) (fun _ ↦ x t)
    let E (t : Fin T) : Fin 7 → Set (ℤ → ShellField d) := ![
      {ω | ¬ LowBottomOne M ω e' p n cw (l t) (by have := hn t; omega) (zQ t) (uJ t)},
      {ω | ¬ LowBottomTwo M ω e' p n Cδ K2 (l t) (by have := hn t; omega) (zQ t) (uJ t)},
      {ω | ¬ LowBottomThree M ω ε₀ δcnt h CX (l t) (zQ t) (uJ t)},
      {ω | ∃ u ∈ lowFarIndex (l t) (zQ t) (uJ t), C₃ < Zf t u ω},
      {ω | C₃ < Z t ω}, {ω | C₃ < Zw t ω}, {ω | Δ - jd - 2 < X t ω}]
    let : Nonempty (ℤ → ShellField d) := M.P.nonempty
    refine le_trans (le_of_eq (congrArg M.P.toMeasure ?_))
      (qilowB_bad_marginal_of_tests M.P.toMeasure μ hfst hind hsnd
        (fun t ↦ {ω | ¬ LowTopErrors M ω ε₂ b (l t) (zQ t)})
        (fun t ↦ {ω | ¬ LowTopSkew M ω m (l t) (zQ t)}) (fun t ↦ ⋃ j, E t j)
        (fun t ↦ good (l t) (zQ t)) ?_ ?_ ?_ ?_)
    · ext ω
      simp only [lowBadCellEvent, Set.mem_ofPred_eq, l, zQ]
    · simpa [l, zQ, lowScale, add_mul] using H4 γ M hM hR h₄ b Δ T hb htop L (latticePt L z)
    · have hinj : Function.Injective l := by
        intro s t H
        have hΔ' : (0 : ℤ) < Δ := by omega
        change L - 0 + ((s.val + 1 : ℕ) : ℤ) * Δ = L - 0 + ((t.val + 1 : ℕ) : ℤ) * Δ at H
        exact Fin.ext (by have := mul_right_cancel₀ hΔ'.ne' (add_left_cancel H); omega)
      have hanc (t : Fin T) : latticePt L z ∈ cube (x t) (l t) := by
        have hLt : L ≤ l t := by simp [l, lowScale]
        exact qilowB_lattice_mem_ancestor hLt z
      simpa only [Set.mem_ofPred_eq] using H5 M (hM.1.trans_le h₅) l zQ (latticePt L z) m hinj htm hanc
    · intro t
      let F := lowFarIndex (l t) (zQ t) (uJ t)
      let e := (qiwinlowA_far_finite (l t) (zQ t) (uJ t)).equivFin
      have hcard : F.ncard ≤ 243 ^ d := by
        refine (Set.ncard_le_ncard (t := lowCellsOf (l t - 5) (l t) (zQ t))
          (fun _ hu ↦ hu.1) (lowCellsOf_finite (by omega) _)).trans_eq ?_
        rw [lowCellsOf_ncard (by omega), TwoLevel.ncard_cellIndex_eq_pow (by omega),
          show (l t - (l t - 5)).toNat = 5 by omega, mul_comm, pow_mul]
        rfl
      have hU := isOpenBoundedConvexDomain_rotCube (one_mem (Matrix.orthogonalGroup (Fin d) ℝ)) (y t) (i t + 2)
      rw [compare_rotCube_one] at hU
      obtain ⟨hfar, hann, hwin⟩ := H6 γ M hM hR h₆ (l t + 2) (x t) F.ncard hcard
        (fun j ↦ latticePt (l t - 5) (e.symm j).1) (i t - 2) (by dsimp only [i]; rw [hl]; omega)
        _ hU.1 hU.2.2 (fun v hv w hw ↦ (vecNorm_sub_le_of_mem_cube _ _ hv hw).trans_eq (by
          rw [show i t + 2 = i t - 2 + 4 by omega, zpow_add₀ three_ne_zero]; norm_num; ring))
        _ (fun j ↦ (exreplCube_subset_annulus _ _ (exjIdx_mem j)).trans (exreplAnnulus_subset _ _))
      apply qilowB_test_failure M.P.toMeasure (E t)
      · exact H1 (l t) (hins t) (htm t) (by have := hn t; omega) (zQ t) (uJ t)
      · intro j
        fin_cases j
        · exact H2 (l t) (hn t) (htm t) (zQ t) (uJ t)
        · exact (H3 γ M hM hR h₃ δcnt hδ h CX hCX (l t) (zQ t) (uJ t)).trans
            ((ENNReal.ofReal_le_ofReal hcnt).trans_eq (by norm_num [ENNReal.ofReal_div_of_pos]))
        · refine (measure_mono (fun ω hω ↦ ?_)).trans hfar
          change ∃ u ∈ F, C₃ < Zf t u ω at hω
          obtain ⟨u, hu, hZ⟩ := hω
          exact ⟨e ⟨u, hu⟩, by simpa only [Equiv.symm_apply_apply, Zf, show l t + 2 - 5 = l t - 3 by omega] using hZ⟩
        · exact hann
        · exact hwin
        · exact HJ M.P.toMeasure (X t) (hext t).2.1 Δ jd hJ
    · have H : ∀ᵐ q ∂μ, ∀ t, _ := ae_all_iff.2 fun t ↦ by
        have hq := ((measurable_pi_apply t).comp measurable_snd).quasiMeasurePreserving μ
        change Measure.QuasiMeasurePreserving (fun q ↦ q.2 t) μ (μ.map (fun q ↦ q.2 t)) at hq
        rw [hsnd t] at hq
        exact hq.ae (hext t).2.2
      filter_upwards [hag, H] with q hq hη t ha hb' ht
      obtain ⟨-, hcenter, hinner, hJmem, hFar⟩ := hgeom t
      have test (j : Fin 7) : q.2 t ∉ E t j := fun h ↦ ht (Set.mem_iUnion.2 ⟨j, h⟩)
      have hcut : i t ≤ i t + 2 := by omega
      have hagree u (hu : u ∈ lowFarIndex (l t) (zQ t) (uJ t)) k (hk : k ≤ l t + 2) :
          Set.EqOn (coeffField M.nu k q.1) (coeffField M.nu k (q.2 t))
            (closure (cube (latticePt (l t - 5) u) (l t - 1))) :=
        (hq t k hk).mono (show _ ⊆ closure (cube (x t) (l t + 2)) \ cube (y t) (i t) from
          fun v hv ↦ ⟨subset_closure (hFar u hu hv).1, fun h ↦ (hFar u hu hv).2
            (subset_closure (TwoLevel.chainA_cube_subset _ hcut h))⟩)
      have hwindow (u : Fin d → ℤ) : closure (rotCube 1 (latticePt (l t - 5) u) (l t - 3)) ⊆
          closure (cube (latticePt (l t - 5) u) (l t - 1)) := by
        rw [compare_rotCube_one]
        exact closure_mono (TwoLevel.chainA_cube_subset _ (by omega))
      have hfarZ u (hu : u ∈ lowFarIndex (l t) (zQ t) (uJ t)) : Zf t u q.1 ≤ C₃ := by
        dsimp only [Zf]
        rw [qilowB_resampleZ_eq M _ _ _ (fun _ ↦ hwindow u)
          (hagree u hu _ le_rfl) (hagree u hu _ (by omega))]
        exact le_of_not_gt fun h ↦ test 3 ⟨u, hu, h⟩
      have hann k (hk : k ≤ l t + 2) :
          Set.EqOn (coeffField M.nu k q.1) (coeffField M.nu k (q.2 t))
            (closure (exreplAnnulus (y t) (i t))) := by
        apply Set.EqOn.closure _ (continuous_coeffField _ _ _) (continuous_coeffField _ _ _)
        intro v hv
        apply hq t k hk
        refine ⟨subset_closure (hinner (subset_closure (exreplAnnulus_subset _ _ hv))), ?_⟩
        rw [mem_cube_iff_norm_sub_lt]
        exact not_lt.2 ((show (3 : ℝ) ^ i t / 2 ≤ 9 / 10 * 3 ^ i t by linarith only [zpow_pos (three_pos : (0 : ℝ) < 3) (i t)]).trans hv.1.le)
      have hzann : Z t q.1 ≤ C₃ := by
        dsimp only [Z]
        rw [qilowB_resampleZ_eq M _ _ _
          (fun j ↦ by rw [compare_rotCube_one]; exact closure_mono (exreplCube_subset_annulus _ _ (exjIdx_mem j)))
          (hann _ le_rfl) (hann _ (by dsimp only [i]; rw [hl]; omega))]
        exact le_of_not_gt (test 4)
      have hB2 := (qilowB_bottomTwo_iff M e' p n Cδ K2 (l t) (by have := hn t; omega) (zQ t) (uJ t)
        hagree).2 (not_not.1 (test 1))
      have hj' : ((Δ - jd - 2 : ℕ) : ℤ) = l t - i t := by dsimp only [i]; rw [hl]; omega
      have hσ : sigmaBar M (l t + 2) ≤ 3 * sigmaBar M (l t - 3) := by
        refine ((H8 γ M hM).2 h₈ (l t - 3) (l t + 2) (by omega)).2.1.trans ?_
        apply mul_le_mul_of_nonneg_right _ (Annealed.sigmaBar M (l t - 3)).2.le
        have hh' : (3 : ℝ) ^ (1 / 4 : ℝ) ≤ 3 / 2 := by
          rw [one_div]
          exact (Real.rpow_inv_le_iff_of_pos (x := 3) (y := 3 / 2) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 4)).2
            (by norm_num [Real.rpow_natCast])
        have hγ' := h₇.trans hg₇₁
        have hp' := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
          (show γ * ((l t + 2 : ℤ) - (l t - 3 : ℤ) : ℝ) ≤ 1 / 4 by push_cast; nlinarith only [hγ'])
        linarith only [hp', hh']
      refine ⟨by have := hn t; omega, not_not.1 ha, not_not.1 hb', uJ t, hJmem, ?_, hB2, ?_⟩
      · refine hη t q.1 (y t) (i t) (uJ t) C₃ hcenter (subset_closure.trans hinner)
          (by rw [← hj']; exact_mod_cast not_lt.1 (test 6)) ?_ ?_ ?_
          (by linarith) (le_of_not_gt (test 5)) hzann hfarZ hσ e' hp (hn t) cw Cδ K2 hcw hK2
          (by have hcast : ((Δ - jd - 2 : ℕ) : ℝ) = ((l t - i t : ℤ) : ℝ) := by exact_mod_cast hj'
              rwa [← hcast]) (not_not.1 (test 0)) hB2
        · intro u hu v hv
          have h := hFar u hu (hwindow u (subset_closure hv))
          exact ⟨h.1, fun hv' ↦ h.2 (subset_closure hv')⟩
        · exact (hq t _ le_rfl).mono (show cube (x t) (l t + 2) \ cube (y t) (i t) ⊆
              closure (cube (x t) (l t + 2)) \ cube (y t) (i t) from
              fun _ hv ↦ ⟨subset_closure hv.1, hv.2⟩)
        · exact fun u hu ↦ (hagree u hu _ le_rfl).mono (subset_closure.trans (hwindow u))
      · intro u hu
        rw [qilowB_lowCount_eq M ε₀ δcnt h _ u (hagree u hu)]
        exact (not_not.1 (test 2) : LowBottomThree M (q.2 t) ε₀ δcnt h CX _ _ _) u hu
  exact ⟨hcell, fun hfin hU hU₀ hUtop ↦
    qilowB_bad_cell_volume_outer M.P.toMeasure volume L Δ T hfin hU hU₀ hUtop (fun z _ ↦ hcell z)⟩

/-- The probability and volume conclusions of Step 3 from the two
window-moment failure bounds. The top errors, count, resampling, and
annular comparison are supplied by the finite-top construction. -/
theorem qilowB_bad_cell_of_window_tests (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar ε₀ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hε₀ : ε₀ ∈ Set.Ioc 0 (1 / 2)) :
    ∃ C₃ D Ccnt : ℝ, ∃ J : ℕ, 1 ≤ C₃ ∧ 0 < D ∧ 1 ≤ Ccnt ∧
      ∀ ε₂ : ℝ, ε₂ ∈ Set.Ioc 0 (1 / 2) → ∃ Ctop ≥ (1 : ℝ), ∃ γ₀ > (0 : ℝ),
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      PointRangeDependence M → γ ≤ γ₀ →
      ∀ (p : ℝ), 1 ≤ p → ∀ (n : ℤ) (e' : Vec d) (cw Cδ K2 : ℝ), 0 < cw → 0 ≤ K2 →
      ∀ (δcnt CX : ℝ), δcnt ∈ Set.Icc (Ccnt * γ) 1 → 0 < CX →
      (243 : ℝ) ^ d * Ccnt * (3 : ℝ) ^ d *
        Real.exp (-(|Real.log γ| / (8 * CX)) / (Ccnt * γ)) ≤ 1 / 1000 →
      ∀ (b Δ jd T : ℕ), b + 10 ≤ Δ → jd + 20 ≤ Δ → jd + 2 + J ≤ Δ →
      1 + Real.sqrt d ≤ (3 : ℝ) ^ (jd : ℤ) / 2 → Ctop * γ ≤ 1 / (20 * Δ) →
      Real.sqrt d * K2 * (D * C₃ ^ 4 * (3 : ℝ) ^ (-(7 / 8 : ℝ) * ((Δ - jd - 2 : ℕ) : ℝ))) ≤ cw / 4 →
      ∀ (h kin : ℤ), 5 ≤ kin →
      (∀ l : ℤ, n + kin ≤ l → ∀ hnl : n ≤ l, ∀ zQ uJ,
        M.P.toMeasure {ω | ¬ LowBottomOne M ω e' p n cw l hnl zQ uJ} ≤ 1 / 500) →
      (∀ l : ℤ, ∀ hnl : n + 5 ≤ l, ∀ zQ uJ,
        M.P.toMeasure {ω | ¬ LowBottomTwo M ω e' p n Cδ K2 l (by omega) zQ uJ} ≤ 1 / 1000) →
      ∀ (L m : ℤ), n + kin ≤ L + Δ → lowScale L 0 Δ T + 2 ≤ m →
      let good (l : ℤ) (z : Fin d → ℤ) :=
        {ω | ∃ hnl : n ≤ l, LowGoodCell M ω e' p n cw Cδ K2 ε₂ ε₀ δcnt h CX b m l hnl z}
      (∀ z, M.P.toMeasure (lowBadCellEvent L Δ T good z) ≤ 3 * (1 / 9) ^ T) ∧
      ∀ {Ω₀ U : Set (Vec d)}, {z : Fin d → ℤ | latticePt L z ∈ Ω₀}.Finite →
        (∀ z, latticePt L z ∈ Ω₀ → cube (latticePt L z) L ⊆ U) →
        volume U ≠ 0 → volume U ≠ ⊤ →
        M.P.toMeasure {ω | (1 / 3) ^ T * volume U <
          volume (lowBadRegion L Ω₀ (lowBadCellEvent L Δ T good) ω)} ≤ 3 * (1 / 3) ^ T := by
  obtain ⟨C₃, D, Ccnt, J, hC₃, hD, hcnt, H⟩ :=
    qilowB_bad_cell_of_window_tests_below d hd hcstar hε₀
  refine ⟨C₃, D, Ccnt, J, hC₃, hD, hcnt, fun ε₂ hε₂ ↦ ?_⟩
  obtain ⟨Ctop, hCtop, γ₀, hγ₀, H⟩ := H ε₂ hε₂
  refine ⟨Ctop, hCtop, γ₀, hγ₀, ?_⟩
  intro γ M hM hR hr hg p hp n e' cw Cδ K2 hcw hK2 δcnt CX hδ hCX hcnt' b Δ jd T
    hb hΔ hJ hj htop hsmall h kin hkin H1 H2 L m
  exact H γ M hM hR hr hg p hp n e' cw Cδ K2 hcw hK2 δcnt CX hδ hCX hcnt' b Δ jd T
    hb hΔ hJ hj htop hsmall h kin hkin L m (fun l hl _ ↦ H1 l hl) (fun l hl _ ↦ H2 l hl)

/-- On the path of a base cell the probability of fewer than `T/10` good
ancestors is at most `3 · 3⁻²ᵀ`. The bad-volume tail at fraction `3⁻ᵀ` is
at most `3 · 3⁻ᵀ`. The two scalar count constraints and the
replacement-depth constraints are the ones imposed in Steps 1 and 3. -/
theorem qilowB_bad_cell (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ ε₀ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    (hε₀ : ε₀ ∈ Set.Ioc 0 (1 / 2)) :
    ∃ C₆ cw cflat Cδ K2 C₃ D Ccnt : ℝ, ∃ J : ℕ,
      10 ≤ C₆ ∧ 0 < cw ∧ cw ≤ 1 ∧ 0 < cflat ∧ cflat ≤ 1 ∧ 1 ≤ Cδ ∧ 1 ≤ K2 ∧
      1 ≤ C₃ ∧ 0 < D ∧ 1 ≤ Ccnt ∧
      ∀ ε₂ : ℝ, ε₂ ∈ Set.Ioc 0 (1 / 2) → ∃ Ctop ≥ (1 : ℝ),
      ∀ Cmol : ℝ, 0 ≤ Cmol → ∃ γ₀ > (0 : ℝ),
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      PointRangeDependence M → 0 < γ → γ ≤ γ₀ →
      ∀ (p : ℝ), 2 ≤ p → p ≤ cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ (n : ℤ), molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
      ∀ (e' : Vec d), vecNorm e' = 1 → ∀ (δcnt CX : ℝ),
      δcnt ∈ Set.Icc (Ccnt * γ) 1 → 0 < CX →
      (243 : ℝ) ^ d * Ccnt * (3 : ℝ) ^ d *
        Real.exp (-(|Real.log γ| / (8 * CX)) / (Ccnt * γ)) ≤ 1 / 1000 →
      ∀ (b Δ jd T : ℕ), b + 10 ≤ Δ → jd + 20 ≤ Δ → jd + 2 + J ≤ Δ →
      1 + Real.sqrt d ≤ (3 : ℝ) ^ (jd : ℤ) / 2 → Ctop * γ ≤ 1 / (20 * Δ) →
      Real.sqrt d * K2 * (D * C₃ ^ 4 * (3 : ℝ) ^ (-(7 / 8 : ℝ) * ((Δ - jd - 2 : ℕ) : ℝ))) ≤ cw / 4 →
      let h := blockLength κ γ
      let kin : ℤ := max 2 ⌈C₆ * p / (h : ℝ)⌉ * h + 2
      5 ≤ h → ∀ (L m : ℤ), n + kin ≤ L + Δ → lowScale L 0 Δ T + 2 ≤ m →
      let good (l : ℤ) (z : Fin d → ℤ) :=
        {ω | ∃ hnl : n ≤ l, LowGoodCell M ω e' p n cw Cδ K2 ε₂ ε₀ δcnt h CX b m l hnl z}
      (∀ z, M.P.toMeasure (lowBadCellEvent L Δ T good z) ≤ 3 * (1 / 9) ^ T) ∧
      ∀ {Ω₀ U : Set (Vec d)}, {z : Fin d → ℤ | latticePt L z ∈ Ω₀}.Finite →
        (∀ z, latticePt L z ∈ Ω₀ → cube (latticePt L z) L ⊆ U) →
        volume U ≠ 0 → volume U ≠ ⊤ →
        M.P.toMeasure {ω | (1 / 3) ^ T * volume U <
          volume (lowBadRegion L Ω₀ (lowBadCellEvent L Δ T good) ω)} ≤ 3 * (1 / 3) ^ T := by
  obtain ⟨C₆, cw, c₁, hC₆, hcw, hcw₁, hc₁, hc₁₁, H1⟩ :=
    qilowB_bottom_one d hd cstar hcstar κ hκ
  obtain ⟨Cδ, c₂, K2, hCδ, hc₂, _, hK2, H2⟩ := qilowB_bottom_moment d hd hcstar hκ
  obtain ⟨C₃, D, Ccnt, J, hC₃, hD, hCcnt, H⟩ := qilowB_bad_cell_of_window_tests d hd hcstar hε₀
  refine ⟨C₆, cw, min c₁ c₂, Cδ, K2, C₃, D, Ccnt, J, hC₆, hcw, hcw₁, lt_min hc₁ hc₂,
    (min_le_left ..).trans hc₁₁, hCδ, hK2, hC₃, hD, hCcnt, ?_⟩
  intro ε₂ hε₂
  obtain ⟨Ctop, hCtop, g, hg, H⟩ := H ε₂ hε₂
  refine ⟨Ctop, hCtop, ?_⟩
  intro Cmol hmol
  obtain ⟨g₁, hg₁, _, H1⟩ := H1 Cmol hmol
  obtain ⟨g₂, hg₂, H2⟩ := H2 Cmol hmol
  refine ⟨min g₁ (min g₂ g), lt_min hg₁ (lt_min hg₂ hg), ?_⟩
  intro γ M hM hR hr hγ hg p hp hpmax n hρ e' he δcnt CX hδ hCX hcnt b Δ jd T
    hb hΔ hJ hj htop hsmall h kin hh L m hL hm
  simp only [le_min_iff] at hg
  have hkin : 5 ≤ kin := by
    dsimp only [kin]
    nlinarith only [hh, le_max_left 2 ⌈C₆ * p / (h : ℝ)⌉]
  refine H γ M hM hR hr hg.2.2 p (by linarith only [hp]) n e' cw Cδ K2 hcw
    (zero_le_one.trans hK2) δcnt CX hδ hCX hcnt b Δ jd T hb hΔ hJ hj htop hsmall h kin hkin ?_ ?_ L m hL hm
  · intro l hl hnl zQ uJ
    exact (H1 γ hγ hg.1 M hM hR p hp (hpmax.trans (by gcongr; exact min_le_left ..)) n hρ
      e' he l hl hnl zQ uJ).trans_eq (by norm_num [ENNReal.ofReal_div_of_pos])
  · intro l hl zQ uJ
    exact H2 hγ hg.2.1 hp (hpmax.trans (by gcongr; exact min_le_right ..)) hh M hM hR hr n hρ e' he
      l hl zQ uJ

end QuenchedIntermittency
