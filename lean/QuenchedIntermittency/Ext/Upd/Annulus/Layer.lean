module

public import AnomalousScaling.Ext.Readout.Homogenization
public import AnomalousScaling.Frozen.Defs.latticePt
import QuenchedIntermittency.Ext.Upd.Annulus.ColourChernoff
import QuenchedIntermittency.Ext.Upd.Annulus.ColourLocality
import QuenchedIntermittency.Ext.Upd.Annulus.Diagonal
import AnomalousScaling.Ext.Readout.Locality
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid

/-! # The estimates on a layer of descendants

The truncated squares in `sections/10-bounded.tex:63–65` concentrate with the total number of cells.
The rare-event moments enter through linearity of the average and do not require independence.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency

/-- The probability of a truncated-layer deviation and the rare-event moment. -/
theorem descendant_layer_estimates (d : ℕ) [NeZero d] {cstar : ℝ} (hc : 0 < cstar) :
    ∃ B a b t₀ g : ℝ, 1 ≤ B ∧ 0 < a ∧ 0 < b ∧ 0 ≤ t₀ ∧ 0 < g ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ g → ∀ M : ABKModel d, IsShellModel M γ cstar →
        IsRotationInvariant M → ∀ (Q : TriadicCube d) (j : ℕ),
          let S := descendantsAtDepth Q j
          let E (P : TriadicCube d) (ω : ℤ → ShellField d) := homogErrorS (1 / 32) 1
            (latticePt P.scale P.index) P.scale (coeffField M.nu P.scale ω).toFun (sigmaBar M P.scale)
          let Y P ω := if E P ω ≤ 1 then E P ω ^ 2 / γ else 0
          let R ω := ((S.card : ℝ≥0∞))⁻¹ * ∑ P ∈ S,
            if 1 < E P ω then ENNReal.ofReal (E P ω) ^ 6 else 0
          (∀ t : ℝ, t₀ ≤ t →
            M.P.toMeasure {ω | t < descendantsAverage Q j (fun P ↦ Y P ω)} ≤
              ENNReal.ofReal (((d + 3 : ℕ) ^ d : ℝ) *
                Real.exp (-(b * t * (3 : ℝ) ^ (d * j))))) ∧
          (Measurable R ∧ ∫⁻ ω, R ω ∂M.P.toMeasure ≤ ENNReal.ofReal (B * Real.exp (-(a / γ)))) := by
  obtain ⟨B, a, slope, g, hB, ha, hslope, hg, hm⟩ := matchedCutoff_moments d hc
  let K : ℝ := ((d + 3 : ℕ) ^ d : ℕ)
  let t₀ := 2 * K * Real.log B / slope
  let b := slope / (2 * K)
  have hK : 0 < K := by dsimp only [K]; positivity
  have hB₀ := zero_lt_one.trans_le hB
  have hlog := Real.log_nonneg hB
  refine ⟨B, a, b, t₀, g, hB, ha, by dsimp only [b]; positivity, by dsimp only [t₀]; positivity, hg, ?_⟩
  intro γ hγ hγg M hM hrot Q j S E Y R
  classical
  have hcell (P : TriadicCube d) := hm γ hγ hγg M hM hrot P.scale (latticePt P.scale P.index)
  have hE (P : TriadicCube d) : Measurable (E P) := (hcell P).1
  have hY (P : TriadicCube d) : Measurable (Y P) :=
    Measurable.ite (measurableSet_le (hE P) measurable_const)
      (((hE P).pow_const (2 : ℕ)).div_const _) measurable_const
  have hS : S.Nonempty := descendantsAtDepth_nonempty Q j
  have hN : S.card ≠ 0 := Finset.card_ne_zero.mpr hS
  have hcolor : Fintype.card (Fin d → Fin (d + 3)) = (d + 3) ^ d := by simp
  have hind (q : Fin d → Fin (d + 3)) : iIndepFun
      (fun (i : ↥(S.filter (fun P ↦ cellColour P.index = q))) ↦ Y i) M.P.toMeasure := by
    let T := S.filter fun P ↦ cellColour P.index = q
    let k : ℤ := Q.scale - j
    have hs (P : T) : P.val.scale = k :=
      scale_eq_sub_of_mem_descendantsAtDepth (Finset.mem_filter.1 P.property).1
    have hinj : Function.Injective (fun P : T ↦ P.val.index) := by
      intro P P' he
      apply Subtype.ext
      have hscale := (hs P).trans (hs P').symm
      rcases P with ⟨⟨l, z⟩, h⟩
      rcases P' with ⟨⟨l', z'⟩, h'⟩
      exact congrArg₂ TriadicCube.mk hscale he
    refine iIndepFun_of_cellColour M k (fun P : T ↦ P.val.index) hinj q
      (fun P ↦ (Finset.mem_filter.1 P.property).2) (fun P ↦ Y P.val) ?_
    intro P
    let z := latticePt k P.val.index
    have h₁ : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
    have hσ : 0 < sigmaBar M k := (Annealed.sigmaBar M k).2
    have hU : closure (rotCube 1 z k) ⊆ closure (cube z k) := by rw [compare_rotCube_one]
    have hloc := Readout.measurable_cutoff_centered_error M h₁ h₁ z z k k (m := k) (k := k) (L := k) le_rfl le_rfl
      hU hU (by norm_num : (0 : ℝ) < 1 / 32) hσ
    have havg : volumeAverageMat (rotCube 1 z k) (fun _ ↦ (0 : Mat d)) = 0 := by
      ext i b
      simp [volumeAverageMat, volumeAverage]
    have hm : Measurable[sigmaLE M k (closure (cube z k))] (E P.val) := by
      dsimp only [E]
      rw [hs P]
      simpa only [sub_self, havg, sub_zero] using hloc
    let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M k (closure (cube z k))
    exact Measurable.ite (measurableSet_le hm measurable_const)
      ((hm.pow_const (2 : ℕ)).div_const _) measurable_const
  have hR (P : TriadicCube d) : Measurable (fun ω ↦ if 1 < E P ω then ENNReal.ofReal (E P ω) ^ 6 else 0) :=
    Measurable.ite (measurableSet_lt measurable_const (hE P))
      ((hE P).ennreal_ofReal.pow_const _) measurable_const
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · have hmgf (P : TriadicCube d) (_ : P ∈ S) : mgf (Y P) M.P.toMeasure slope ≤ Real.exp (Real.log B) := by
      rw [Real.exp_log hB₀]
      exact (hcell P).2.1.2
    have hChernoff := coloured_average_tail M.P.toMeasure S hS
      (fun P ↦ cellColour P.index) Y hY hind hslope hlog
      (fun P _ ↦ (hcell P).2.1.1) hmgf (t := t) (by simpa only [hcolor, t₀, K] using ht)
    have hcast : ((S.card : ℕ) : ℝ) = (3 : ℝ) ^ (d * j) := by
      have hcard := descendantsAtDepth_card Q j
      rw [← pow_mul] at hcard
      change (((descendantsAtDepth Q j).card : ℕ) : ℝ) = _
      exact_mod_cast hcard
    have hexp : slope * t * (S.card : ℝ) / (2 * K) = b * t * (3 : ℝ) ^ (d * j) := by
      rw [hcast]
      dsimp only [b]
      ring
    have hKcast : ((↑((d + 3) ^ d) : ℝ)) = K := rfl
    simp only [hcolor, hKcast, hexp] at hChernoff
    simpa only [descendantsAverage, S, K, Nat.cast_pow] using hChernoff
  · let f (P : TriadicCube d) (ω : ℤ → ShellField d) :=
      if 1 < E P ω then ENNReal.ofReal (E P ω) ^ 6 else 0
    have hsum : Measurable fun ω ↦ ∑ P ∈ S, f P ω := Finset.measurable_fun_sum _ (fun P _ ↦ hR P)
    refine ⟨measurable_const.mul hsum, ?_⟩
    change (∫⁻ ω, (S.card : ℝ≥0∞)⁻¹ * ∑ P ∈ S, f P ω ∂M.P.toMeasure) ≤ _
    rw [lintegral_const_mul _ hsum, lintegral_finsetSum _ (fun P _ ↦ hR P)]
    refine (mul_le_mul_right (Finset.sum_le_sum (fun P _ ↦ (hcell P).2.2)) _).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by simpa using hN) (by simp), one_mul]

end QuenchedIntermittency
