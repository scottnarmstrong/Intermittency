module

public import QuenchedIntermittency.Moments.Window.Spatial.Conditional
public import AnomalousScaling.Frozen.Defs.AlmostMonotone
public import IntermittentField.Frozen.Defs.structureFn
public import AnomalousScaling.Frozen.Defs.molecularRatio
import QuenchedIntermittency.Moments.Window.Spatial.ErrorMeasurable
import AnomalousScaling.Common.Range.Arithmetic
import QuenchedIntermittency.Ext.Window.Robust
import AnomalousScaling.Prelim.Pullback.Haar
import QuenchedIntermittency.Ext.Window.DirectionMoment
import AnomalousScaling.Weighted.Children.TreeChild
import IntermittentField.Frozen.structureFn_almost_monotone
import IntermittentField.Exponents.Second.Step

import QuenchedIntermittency.Ext.Window.OrderRestriction

/-!
# The conditional window factor in terms of the structure function

In Step 3 of Proposition 5.4(b), the same tree threshold is used for the
conditional root bound and for the robust maximum comparison.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Weighted AnomalousScaling.Root IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency.Moments

/-- The conditional bound on the window factor from the bounds in the coordinate directions. The error has the
order `t` and the maximal observables the order `p`; the constant absorbs the change of direction and the
number of directions. -/
theorem qiwin_condLExp_coordinate_sum {d : ℕ} [NeZero d] (M : ABKModel d) (Cδ : ℝ) {n m : ℤ} {t p : ℝ}
    (hp : 1 ≤ p) {w : Window d} (hn : n + 2 ≤ w.scale) {CT CR : ℝ} (hCT : 1 ≤ CT) (hCR : 1 ≤ CR) (S : ℝ≥0∞)
    (G : (ℤ → ShellField d) → ℝ≥0∞) (g : MeasurableSpace (ℤ → ShellField d))
    (h : ∀ j : Fin d, ∀ᵐ ω ∂completedLaw M, condLExp g (completedLaw M)
      (fun η ↦ ENNReal.ofReal (qiresampleZ M w.scale m (fun _ : Fin 1 ↦ w.centre) η) ^ t *
        flatObservable (sigmaBar M) Cδ M.nu n (Pi.single j 1) p m w η) ω ≤
      ENNReal.ofReal CT ^ p * (ENNReal.ofReal (CR ^ p) * (ENNReal.ofReal ((d : ℝ) ^ p) * S)) * G ω) :
    ∀ᵐ ω ∂completedLaw M, condLExp g (completedLaw M)
      (fun η ↦ ENNReal.ofReal (qiresampleZ M w.scale m (fun _ : Fin 1 ↦ w.centre) η) ^ t *
        ∑ j : Fin d, flatObservable (sigmaBar M) Cδ M.nu n (Pi.single j 1) p m w η) ω ≤
      ENNReal.ofReal ((d : ℝ) ^ 2 * (CT * CR)) ^ p * S * G ω := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  let X (j : Fin d) (ω : ℤ → ShellField d) :=
    ENNReal.ofReal (qiresampleZ M w.scale m (fun _ : Fin 1 ↦ w.centre) ω) ^ t *
      flatObservable (sigmaBar M) Cδ M.nu n (Pi.single j 1) p m w ω
  have hX (j : Fin d) : Measurable[MeasurableSpace.pi] (X j) :=
    ((qiwinB5_borel_error M _ m (fun _ : Fin 1 ↦ w.centre)).ennreal_ofReal.pow_const t).mul
      (wtChildren_measurable_flatObservable M Cδ (Pi.single j 1) m hn hp0)
  have hsum := condLExp_finsetSum (P := completedLaw M) g Finset.univ
    (fun j ↦ ((hX j).mono (pi_le_completedSigma M) le_rfl).aemeasurable)
  have hroot := ae_all_iff.2 h
  have heq : (fun η ↦ ENNReal.ofReal (qiresampleZ M w.scale m (fun _ : Fin 1 ↦ w.centre) η) ^ t *
      ∑ j : Fin d, flatObservable (sigmaBar M) Cδ M.nu n (Pi.single j 1) p m w η) =
      ∑ j : Fin d, X j := by ext η; simp only [X, Finset.sum_apply, Finset.mul_sum]
  rw [heq]
  filter_upwards [hsum, hroot] with ω hsω hrω
  rw [hsω, Finset.sum_apply]
  refine (Finset.sum_le_sum fun j _ ↦ hrω j).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hdp : (d : ℝ) * (d : ℝ) ^ p ≤ ((d : ℝ) ^ 2) ^ p := by
    rw [← Real.rpow_two, ← Real.rpow_mul (Nat.cast_nonneg d), show (2 : ℝ) * p = p + p by ring,
      Real.rpow_add (zero_lt_one.trans_le hd1)]
    exact mul_le_mul_of_nonneg_right ((Real.rpow_one (d : ℝ)).ge.trans
      (Real.rpow_le_rpow_of_exponent_le hd1 hp)) (Real.rpow_nonneg (Nat.cast_nonneg d) _)
  rw [show (d : ℝ≥0∞) = ENNReal.ofReal (d : ℝ) by simp,
    ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans hCT) hp0]
  have hcoef := ENNReal.ofReal_le_ofReal hdp
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg d)] at hcoef
  calc _ = (ENNReal.ofReal (d : ℝ) * ENNReal.ofReal ((d : ℝ) ^ p)) *
        (ENNReal.ofReal (CT ^ p) * ENNReal.ofReal (CR ^ p)) * S * G ω := by ac_rfl
    _ ≤ ENNReal.ofReal (((d : ℝ) ^ 2) ^ p) *
        (ENNReal.ofReal (CT ^ p) * ENNReal.ofReal (CR ^ p)) * S * G ω := by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ CT ^ p),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ ((d : ℝ) ^ 2) ^ p),
        ← Real.mul_rpow (by positivity : 0 ≤ CT) (by positivity : 0 ≤ CR),
        ← Real.mul_rpow (by positivity : 0 ≤ (d : ℝ) ^ 2) (by positivity : 0 ≤ CT * CR),
        ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0]

/-- The conditional coordinate-window estimate in the pressure range. Below two,
use the same-residue growth condition for each coordinate. -/
theorem qiwinB6_root_structure_of_growth (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ Cδ₀ ≥ (1 : ℝ), ∀ Cδ : ℝ, Cδ₀ ≤ Cδ → ∃ C ≥ (1 : ℝ),
    ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∀ Cmol ≥ (0 : ℝ),
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ → p * γ ≤ 1 →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
    (p < 2 → ∀ (j : Fin d) (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ),
      AlmostMonotone M n (Pi.single j 1) (Pi.single j 1) p κ r 2 b) →
    ∀ e : Vec d, vecNorm e = 1 →
    ∀ (w : Window d) (hn : n + 2 ≤ w.scale), w.rot = 1 →
    ∀ m : ℤ, w.scale ≤ m →
      ∃ G : (ℤ → ShellField d) → ℝ≥0∞,
        Measurable[sigmaGT M w.scale] G ∧
        (∫⁻ ω, G ω ^ (20 : ℕ) ∂completedLaw M) ≤ (3 : ℝ≥0∞) ^ (20 : ℕ) ∧
        ∀ g : MeasurableSpace (ℤ → ShellField d),
        sigmaGT M w.scale ≤ g → g ≤ outsideSigma M w →
        @Indep _ (localSigma M w w.scale) g (completedSigma M) (completedLaw M) →
        ∀ᵐ ω ∂completedLaw M,
          condLExp g (completedLaw M)
            (fun η ↦ ENNReal.ofReal (qiresampleZ M w.scale m (fun _ : Fin 1 ↦ w.centre) η) ^ p *
              ∑ j : Fin d, flatObservable (sigmaBar M) Cδ M.nu n (Pi.single j 1) p m w η) ω ≤
          ENNReal.ofReal C ^ p * structureFn M e p w.scale n hn * G ω := by
  obtain ⟨cbT, hcbT, Cδ₀, hCδ₀, HT⟩ := qiwinB5_root_conditional_of_one_le d hd hcstar hκ
  obtain ⟨CR, hCR, cbR, hcbR, HR⟩ := qwindow_robust_max_of_growth d hd hcstar hκ
  obtain ⟨cA, γA, _, HA, hcA, hcA1, hγA, -, -, hHA, Hmono⟩ :=
    structureFn_almost_monotone d hd cstar hcstar κ hκ
  let cT := min cbT cbR
  have hcT : 0 < cT := lt_min hcbT.1 hcbR.1
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨Cδ₀, hCδ₀, fun Cδ hCδ ↦ ?_⟩
  obtain ⟨CT, hCT, c₁, hc₁, HT⟩ := HT Cδ hCδ cT ⟨hcT, min_le_left ..⟩
  obtain ⟨c₂, hc₂, HR⟩ := HR cT ⟨hcT, min_le_right ..⟩
  let C := (d : ℝ) ^ 2 * (CT * CR)
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd1)
    (one_le_mul_of_one_le_of_one_le hCT hCR)
  refine ⟨C, hC, min cA (min c₁ c₂), ⟨lt_min hcA (lt_min hc₁.1 hc₂.1), (min_le_left ..).trans hcA1⟩,
    fun c hc Cmol hCmol ↦ ?_⟩
  obtain ⟨γT, hγT, HT⟩ := HT c ⟨hc.1, hc.2.trans ((min_le_right ..).trans (min_le_left ..))⟩
  obtain ⟨γR, hγR, HR⟩ := HR c ⟨hc.1, hc.2.trans ((min_le_right ..).trans (min_le_right ..))⟩
  obtain ⟨γB, hγB, hγB1, HB⟩ := Range.exists_block_length_threshold hκ.1 (HA * (1 + Cmol))
    (a := 1) one_pos 0 one_pos
  refine ⟨min (min γT γR) (min γA γB),
    ⟨lt_min (lt_min hγT.1 hγR.1) (lt_min hγA hγB), ((min_le_right ..).trans (min_le_right ..)).trans hγB1⟩, ?_⟩
  intro γ p hr hpγ M hM hrot n hmol hGrowth e he w hn hw m hm
  obtain rfl : M.gamma = γ := hM.1
  have hγT' := hr.2.1.trans ((min_le_left ..).trans (min_le_left ..))
  have hγR' := hr.2.1.trans ((min_le_left ..).trans (min_le_right ..))
  have hγA' := hr.2.1.trans ((min_le_right ..).trans (min_le_left ..))
  have hγB' := hr.2.1.trans ((min_le_right ..).trans (min_le_right ..))
  have hnonneg : 0 ≤ blockLength κ M.gamma :=
    Int.ceil_nonneg (mul_nonneg (by linarith [hκ.1]) (abs_nonneg _))
  let h := (blockLength κ M.gamma).toNat
  have hh : (h : ℤ) = blockLength κ M.gamma := Int.toNat_of_nonneg hnonneg
  have hhR : (blockLength κ M.gamma : ℝ) = h := by exact_mod_cast hh.symm
  have hblock := (HB M.gamma hr.1 hγB' h hh).1
  have hh1 : 1 ≤ (h : ℝ) := (one_le_mul_of_one_le_of_one_le hHA (by linarith)).trans hblock
  have hhpos : 0 < h := by exact_mod_cast hh1
  have hp := hr.2.2.1
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  let t := (w.scale - (n + 2)).toNat
  let r : Fin h := ⟨t % h, Nat.mod_lt _ hhpos⟩
  let b := t / h
  have hres : w.scale = residueScale n h r b := by
    have ht : (t : ℤ) = w.scale - (n + 2) := Int.toNat_of_nonneg (by omega)
    have hdiv : ((r : ℕ) : ℤ) + (h : ℤ) * (b : ℤ) = t := by exact_mod_cast Nat.mod_add_div t h
    unfold residueScale
    linarith [mul_comm (h : ℤ) (b : ℤ)]
  obtain ⟨G, hG, hG20, H⟩ := HT ⟨hr.1, hγT', hr.2.2⟩ hpγ M hM hrot h hh n r r.isLt b w hres hw m hm
  refine ⟨G, hG, hG20, fun g hgt hgo hi ↦ ?_⟩
  let S := structureFn M e p w.scale n hn
  have hdir (j : Fin d) :
      robustMax M M.nu M.gamma (thetaOne cT cstar M.gamma h) n h r (Pi.single j 1) p ((b : ℤ) - 1) ≤
        ENNReal.ofReal (CR ^ p) * (ENNReal.ofReal ((d : ℝ) ^ p) * S) := by
    let u : Vec d := Pi.single j 1
    have hu : vecNorm u = 1 := extwo_vecNorm_single j
    have hAM : AlmostMonotone M n u u p κ r 2 b := by
      by_cases hp₂ : p < 2
      · exact hGrowth hp₂ j r b
      have hp₂ := le_of_not_gt hp₂
      have hmol' := hmol.trans (div_le_self hCmol (hhR ▸ hh1))
      have hpc : p ≤ cA * (M.gamma * blockLength κ M.gamma) ^ (-(1 / 2 : ℝ)) :=
        hr.2.2.2.trans (mul_le_mul_of_nonneg_right (hc.2.trans (min_le_left ..))
          (Real.rpow_nonneg (mul_nonneg hr.1.le (Int.cast_nonneg hnonneg)) _))
      obtain ⟨hpos, hmono, hKA⟩ :=
        Hmono Cmol hCmol M.gamma hr.1 hγA' (hhR.symm ▸ hblock) M hM hrot n hmol' p hp₂ hpc u hu
      have hs (a : ℕ) : n + 2 ≤ residueScale n (blockLength κ M.gamma) r a := by
        unfold residueScale
        rw [← hh]
        have hnonneg' : (0 : ℤ) ≤ (r : ℕ) + (a : ℤ) * h := by positivity
        omega
      have hfn (s : ℤ) (hs : n + 2 ≤ s) :
          structureFn M u p s n hs = structureFunction M n u u p s :=
        (structureFunction_eq_cellAvg_of_pos M hrot hs hu hu (zero_lt_one.trans_le hp)).symm
      intro a a' haa' _
      have hle : residueScale n (blockLength κ M.gamma) r a ≤
          residueScale n (blockLength κ M.gamma) r a' := by
        unfold residueScale
        gcongr
      change 0 < structureFunction M n u u p (residueScale n (blockLength κ M.gamma) r a) ∧
        structureFunction M n u u p (residueScale n (blockLength κ M.gamma) r a) < ⊤ ∧
        structureFunction M n u u p (residueScale n (blockLength κ M.gamma) r a) ≤ _ *
          structureFunction M n u u p (residueScale n (blockLength κ M.gamma) r a') ∧
        structureFunction M n u u p (n + 2) ≤ _ *
          structureFunction M n u u p (residueScale n (blockLength κ M.gamma) r a')
      rw [← hfn _ (hs a), ← hfn _ (hs a'), ← hfn _ le_rfl]
      exact ⟨(hpos _ (hs a)).1, (hpos _ (hs a)).2,
        (hmono _ _ (hs a) hle (Or.inl ⟨(a' : ℤ) - a, by unfold residueScale; ring⟩)).trans
          (mul_le_mul' (ENNReal.ofReal_le_ofReal hKA.le) le_rfl),
        (hmono _ _ le_rfl (hs a') (Or.inr rfl)).trans
          (mul_le_mul' (ENNReal.ofReal_le_ofReal hKA.le) le_rfl)⟩
    have hR := HR ⟨hr.1, hγR', hr.2.2⟩ M hM hrot n u hu r b hAM
    have hscale : w.scale = residueScale n (blockLength κ M.gamma) r b := by rw [← hh]; exact hres
    rw [← hscale, structureFunction_eq_cellAvg_of_pos M hrot hn hu hu
      (zero_lt_one.trans_le hp)] at hR
    exact hR.trans (mul_le_mul' le_rfl
      (qwindow_structureFn_direction_le_of_one_le hd hcstar M hM hrot hp hn he hu))
  exact qiwin_condLExp_coordinate_sum M Cδ hp hn hCT hCR S G g fun j ↦
    (H _ (extwo_vecNorm_single j) g hgt hgo hi).mono fun ω hω ↦
      hω.trans (mul_le_mul' (mul_le_mul_right (hdir j) _) le_rfl)

/-- The conditional bound on the sum of the coordinate window factors in Step 3. -/
theorem qiwinB6_root_structure (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ Cδ₀ ≥ (1 : ℝ), ∀ Cδ : ℝ, Cδ₀ ≤ Cδ → ∃ C ≥ (1 : ℝ),
    ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∀ Cmol ≥ (0 : ℝ),
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ → p * γ ≤ 1 →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
    ∀ e : Vec d, vecNorm e = 1 →
    ∀ (w : Window d) (hn : n + 2 ≤ w.scale), w.rot = 1 →
    ∀ m : ℤ, w.scale ≤ m →
      ∃ G : (ℤ → ShellField d) → ℝ≥0∞,
        Measurable[sigmaGT M w.scale] G ∧
        (∫⁻ ω, G ω ^ (20 : ℕ) ∂completedLaw M) ≤ (3 : ℝ≥0∞) ^ (20 : ℕ) ∧
        ∀ g : MeasurableSpace (ℤ → ShellField d),
        sigmaGT M w.scale ≤ g → g ≤ outsideSigma M w →
        @Indep _ (localSigma M w w.scale) g (completedSigma M) (completedLaw M) →
        ∀ᵐ ω ∂completedLaw M,
          condLExp g (completedLaw M)
            (fun η ↦ ENNReal.ofReal (qiresampleZ M w.scale m (fun _ : Fin 1 ↦ w.centre) η) ^ p *
              ∑ j : Fin d, flatObservable (sigmaBar M) Cδ M.nu n (Pi.single j 1) p m w η) ω ≤
          ENNReal.ofReal C ^ p * structureFn M e p w.scale n hn * G ω := by
  refine qwindow_restrict_order_with_coefficient (qiwinB6_root_structure_of_growth d hd hcstar hκ) ?_
  intro _ _ _ _ _ hp G hpγ M hM hrot n hmol
  exact G hpγ M hM hrot n hmol (fun h ↦ (not_lt_of_ge hp h).elim)

end QuenchedIntermittency.Moments
